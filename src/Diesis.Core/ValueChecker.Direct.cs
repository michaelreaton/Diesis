// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis;

internal sealed partial class ValueChecker
{
    private bool _checkDeclaredLevels = true;
    private bool _lastWasDirect;
    private int _lastEnvCount = -1;
    private int _lastLocalCount = -1;
    private long _lastLocalGeneration = -1;

    // Every constant that this session of questions can have found has an earlier place than this.
    private int _seenBelow;

    // Session-scoped maps from ValueStore NeuLocal.A (unique monotonic localId) back to
    // external FVar ids and loose input BVar indices, plus the active readback binder map.
    private readonly Dictionary<uint, uint> _externalFVarByLocalId = new();
    private readonly Dictionary<uint, uint> _looseBVarByLocalId = new();
    private readonly Dictionary<uint, uint> _readbackLocalDepth = new();

    private void ClearDirectLocalMaps()
    {
        if (_externalFVarByLocalId.Count > 0) _externalFVarByLocalId.Clear();
        if (_looseBVarByLocalId.Count > 0) _looseBVarByLocalId.Clear();
    }

    private void PrepareDirectSession(
        int visibleBelow,
        uint builtinsMask,
        byte[]? checkState,
        byte readableState,
        CheckCancellation? cancellation,
        IResourceBudget? resourceBudget,
        NatOps? nat,
        StringOps? str,
        NameId natName,
        NameId stringName,
        long currentFuel)
    {
#if DIESIS_V5
        ClaimStack();
        SyncShapeLoaded();
        _lastRevAppMark = _revAppMark + RevAppsOfDeclaration;
        _store.ReleaseRetired();
        _retired.Release();
#endif
        long withdrawals = _env.Withdrawals;
        if (withdrawals != _lastWithdrawals)
        {
            BumpEnvCacheEpoch();
            _sessionDirty = true;
            _lastWithdrawals = withdrawals;
        }

        int envCount = _env.Count;
        int localCount = _owner.LocalCount;
        long localGeneration = _owner.LocalContextGeneration;
        bool canContinue = SessionValueBudget > 0
            && !_sessionDirty
            && _lastWasDirect
            // A question has no second attempt. So it starts from nothing when a comparison has
            // failed for one before, since what followed from that may be stored.
            && !_comparisonFailed
            && _a.Epoch == _lastArenaEpoch
            // An answer does not say what it has read, so a question that sees less starts from nothing.
            && visibleBelow >= _seenBelow
            && envCount == _lastEnvCount
            && localCount == _lastLocalCount
            && localGeneration == _lastLocalGeneration
            && builtinsMask == _lastBuiltinsMask
            && _store.ValueCount < SessionValueBudget
            && _store.EvalOpenExactCount < SessionValueBudget
            && _store.InferCheckOpenExactCount < SessionValueBudget;

        if (!canContinue)
        {
            _levelsStand = false;
            ResetSessionStore();
            _seenBelow = 0;
            _sessionDirty = false;
            _lastWasDirect = true;
            _lastOrder = -1;
            _lastEnvCount = envCount;
            _lastLocalCount = localCount;
            _lastLocalGeneration = localGeneration;
            _lastBuiltinsMask = builtinsMask;
            _lastArenaEpoch = _a.Epoch;
        }
        else
        {
            _store.NextDeclaration();
        }

        // The end of the environment and not the bound itself, which is no place when all is visible.
        _seenBelow = Math.Max(_seenBelow, Math.Min(visibleBelow, _env.NextOrder));
        _visibleBelow = visibleBelow;
        _lookupsFrom++;
        _checkState = checkState;
        _readableState = readableState;
        _cancellation = cancellation;
        _resourceBudget = resourceBudget;
        // The ceiling comes first, as the fuel refreshes the limit from both.
        _maxTraverseSteps = _owner.MaxTraverseStepsPerDeclaration;
        _traverseSteps = 0;
#if DIESIS_V5
        _burnsCounted = _fuelBurned;
        _nextPoll = _cancellation is null ? long.MaxValue : _fuelBurned;
#endif
        _fuel = currentFuel;
        _earlyStepsSpent = _owner.EarlyStepsSpent;
        _earlyDeadline = long.MaxValue;
        _eagerReduce = false;
        _depth = 0;
#if DIESIS_V5
        _chainTop = 0;
#endif
        _absentRead = _absentMet = false;
        _subtreeMaxOrder = -1;
        _currentLevelParams = [];
        _currentUParamSetId = 0;
        _checkDeclaredLevels = false;

        _nat = nat;
        _str = str;
        _natName = natName;
        _stringName = stringName;
    }

    private uint BuildLooseEnv(uint looseCount)
    {
        if (looseCount == 0) return ValueStore.EmptyEnv;
        int n = checked((int)looseCount);
        uint[]? rented = n <= 64 ? null : ArrayPool<uint>.Shared.Rent(n);
        Unsafe.SkipInit(out Inline64<uint> slotsFrame);
        Span<uint> slots = rented is null ? slotsFrame[..n] : rented.AsSpan(0, n);
        try
        {
            for (int i = 0; i < n; i++)
            {
                uint loc = _store.GetOrCreateLooseBVar((uint)i);
                _looseBVarByLocalId[_store.Nodes[loc].A] = (uint)i;
                slots[i] = loc;
            }
            return _store.EnvFrame(slots);
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }

    /// <summary>
    /// The traits of a term that names a free variable or a metavariable. A function or a
    /// function type made from such a term is an open value (see <see cref="ValueStore.MkLam"/>).
    /// </summary>
    private const ExprTraits NamesVariable = ExprTraits.HasFVar | ExprTraits.HasMVar;

    private uint EvalExternalFVar(uint fvarId)
    {
        // Only a closed value is reduced in a scratch store, and a closed value has no term
        // that names a free variable in it. A local made here would be numbered by the scratch
        // store and recorded among the session store's.
        if (_scratchDepth > 0)
            throw new InvalidOperationException(
                $"Free variable {fvarId} was evaluated inside a scratch store, which holds closed values only.");

        uint tyVal = _owner.TryLocalType(fvarId, out ExprId tyExpr)
            ? Eval(tyExpr, ValueStore.EmptyEnv, ValueStore.EmptySub)
            : ValueStore.DummyVal;
        uint loc = _store.GetOrCreateExternalFVar(fvarId, tyVal);
        _externalFVarByLocalId[_store.Nodes[loc].A] = fvarId;
        return loc;
    }

    private uint InferExternalFVar(uint fvarId)
    {
        if (!_owner.TryLocalType(fvarId, out ExprId tyExpr))
            throw new TypeCheckException($"Free variable {fvarId} is not in the local context.");
        return Eval(tyExpr, ValueStore.EmptyEnv, ValueStore.EmptySub);
    }

    public ExprId DirectWhnf(
        ExprId expr,
        int visibleBelow,
        uint builtinsMask,
        byte[]? checkState,
        byte readableState,
        CheckCancellation? cancellation,
        IResourceBudget? resourceBudget,
        NatOps? nat,
        StringOps? str,
        NameId natName,
        NameId stringName,
        ref long fuel)
    {
        PrepareDirectSession(
            visibleBelow, builtinsMask, checkState, readableState,
            cancellation, resourceBudget, nat, str, natName, stringName, fuel);

        bool outerMask = _proofArgumentsMasked;
        _proofArgumentsMasked = false;
        bool ok = false;
        try
        {
            uint envId = BuildLooseEnv(_a.LooseBVars(expr));
            uint val = Eval(expr, envId, ValueStore.EmptySub);
            uint whnfVal = Whnf(val);
            _readbackLocalDepth.Clear();
            ExprId result = ReadbackVal(whnfVal, readbackDepth: 0);
            CompareTraverseCeiling();
            ok = true;
            return result;
        }
        finally
        {
            fuel = _fuel;
            _owner.EarlyStepsSpent = _earlyStepsSpent;
            _proofArgumentsMasked = outerMask;
            _checkDeclaredLevels = true;
            _eagerReduce = false;
            _earlyDeadline = long.MaxValue;
            _depth = 0;
            _readbackLocalDepth.Clear();
            FinalizeDirectSession(ok);
        }
    }

    public ExprId DirectInfer(
        ExprId expr,
        int visibleBelow,
        uint builtinsMask,
        byte[]? checkState,
        byte readableState,
        CheckCancellation? cancellation,
        IResourceBudget? resourceBudget,
        NatOps? nat,
        StringOps? str,
        NameId natName,
        NameId stringName,
        ref long fuel)
    {
        PrepareDirectSession(
            visibleBelow, builtinsMask, checkState, readableState,
            cancellation, resourceBudget, nat, str, natName, stringName, fuel);

        bool outerMask = _proofArgumentsMasked;
        _proofArgumentsMasked = false;
        bool ok = false;
        try
        {
            if (_a.Kind(expr) is ExprKind.BVar or ExprKind.Sort or ExprKind.Lit or ExprKind.FVar)
                Burn();
            uint tyVal = Infer(expr, ValueStore.EmptyEnv, ValueStore.EmptySub, checkMode: true);
            _readbackLocalDepth.Clear();
            ExprId result = ReadbackVal(tyVal, readbackDepth: 0);
            CompareTraverseCeiling();
            ok = true;
            return result;
        }
        finally
        {
            fuel = _fuel;
            _owner.EarlyStepsSpent = _earlyStepsSpent;
            _proofArgumentsMasked = outerMask;
            _checkDeclaredLevels = true;
            _eagerReduce = false;
            _earlyDeadline = long.MaxValue;
            _depth = 0;
            _readbackLocalDepth.Clear();
            FinalizeDirectSession(ok);
        }
    }

    public bool DirectIsDefEq(
        ExprId x,
        ExprId y,
        int visibleBelow,
        uint builtinsMask,
        byte[]? checkState,
        byte readableState,
        CheckCancellation? cancellation,
        IResourceBudget? resourceBudget,
        NatOps? nat,
        StringOps? str,
        NameId natName,
        NameId stringName,
        ref long fuel)
    {
        if (x == y) return true;

        PrepareDirectSession(
            visibleBelow, builtinsMask, checkState, readableState,
            cancellation, resourceBudget, nat, str, natName, stringName, fuel);

        bool outerMask = _proofArgumentsMasked;
        _proofArgumentsMasked = false;
        bool ok = false;
        try
        {
            uint loose = Math.Max(_a.LooseBVars(x), _a.LooseBVars(y));
            uint envId = BuildLooseEnv(loose);
            uint vx = Eval(x, envId, ValueStore.EmptySub);
            uint vy = Eval(y, envId, ValueStore.EmptySub);
            bool eq = IsDefEq(vx, vy);
            CompareTraverseCeiling();
            ok = true;
            return eq;
        }
        finally
        {
            fuel = _fuel;
            _owner.EarlyStepsSpent = _earlyStepsSpent;
            _proofArgumentsMasked = outerMask;
            _checkDeclaredLevels = true;
            _eagerReduce = false;
            _earlyDeadline = long.MaxValue;
            _depth = 0;
            FinalizeDirectSession(ok);
        }
    }

    private void FinalizeDirectSession(bool ok)
    {
        bool overBudget = _store.ValueCount >= SessionValueBudget
            || _store.EvalOpenExactCount >= SessionValueBudget
            || _store.InferCheckOpenExactCount >= SessionValueBudget;
        if (!ok || _absentRead || overBudget)
        {
            _sessionDirty = true;
            if (overBudget || _store.ExceedsRetention(SessionValueBudget))
                ResetSessionStore();
        }
        else
        {
            _lastArenaEpoch = _a.Epoch;
            _lastEnvCount = _env.Count;
            _lastLocalCount = _owner.LocalCount;
            _lastLocalGeneration = _owner.LocalContextGeneration;
        }
    }

    // ---- readback from ValueStore values to ExprArena terms --------------

    private ExprId ReadbackVal(uint valId, uint readbackDepth)
    {
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            throw new BudgetExceededException(
                "The type checker ran out of stack space: the recursion is too deep for this thread.");

        ValNode n = _store.Nodes[valId];
        switch (n.Kind)
        {
            case ValKind.Sort:
                return _a.Sort(new LevelId((int)n.A));

            case ValKind.LitNatSmall:
                return _a.NatLit(((ulong)n.B << 32) | n.A);

            case ValKind.LitRef:
            {
                LiteralValue lit = _store.RefLiterals[(int)n.A];
                return lit.Kind == LiteralKind.Str
                    ? _a.StrLit(lit.Str!)
                    : _a.NatLit(lit.AsBigInteger());
            }

            case ValKind.NeuMVar:
                return _a.MVar(n.A);

            case ValKind.NeuLocal:
                // The two maps are keyed by the local ids of the session's own store. A
                // scratch store numbers its locals from zero again, and no local of one
                // stands for a caller's variable (EvalExternalFVar refuses to make one
                // there), so a local met there is a binder this readback entered, whatever
                // the maps say of its number.
                if (_scratchDepth == 0)
                {
                    if (_externalFVarByLocalId.TryGetValue(n.A, out uint fvarId))
                        return _a.FVar(fvarId);
                    if (_looseBVarByLocalId.TryGetValue(n.A, out uint looseIdx))
                        return _a.BVar(looseIdx + readbackDepth);
                }

                if (_readbackLocalDepth.TryGetValue(n.A, out uint boundDepth) && boundDepth < readbackDepth)
                    return _a.BVar(readbackDepth - 1 - boundDepth);
                throw new InvalidOperationException($"Unbound canonical local id {n.A} at readback depth {readbackDepth}.");

            case ValKind.NeuConst:
                return _a.Const(
                    new NameId((int)n.A),
                    _store.LevelPool.AsSpan(_store.LevelListStart[n.B], _store.LevelListLen[n.B]));

            case ValKind.NeuProj:
                return _a.Proj(new NameId((int)n.A), n.B, ReadbackVal(n.C, readbackDepth));

            case ValKind.NeuApp:
            {
                ExprId acc = ReadbackVal(n.A, readbackDepth);
                int start = (int)n.B;
                int len = (int)n.C;
                for (int i = 0; i < len; i++)
                    acc = _a.App(acc, ReadbackVal(_store.SpinePool[start + i], readbackDepth));
                return acc;
            }

            case ValKind.Lam:
            {
                ExprId lamExpr = new ExprId(n.A);
                uint domVal = ForceLamDomain(valId);
                ExprId domExpr = ReadbackVal(domVal, readbackDepth);
                uint loc = PushReadbackLocal(readbackDepth, domVal, out uint localId, out bool hadPrev, out uint prevDepth);
                ExprId bodyOut;
                try
                {
                    ExprId bodySyntax = _a.BindingBody(lamExpr);
                    bodyOut = ReadbackExpr(bodySyntax, _store.EnvPush(n.B, loc), n.C, readbackDepth + 1);
                }
                finally
                {
                    PopReadbackLocal(localId, hadPrev, prevDepth);
                }
                return _a.Lam(_a.BinderName(lamExpr), domExpr, bodyOut, _a.Binder(lamExpr));
            }

            case ValKind.Forall:
            {
                ExprId bodySyntax = new ExprId(n.A);
                uint domVal = _store.BinderWord(valId);
                ExprId domExpr = ReadbackVal(domVal, readbackDepth);
                uint loc = PushReadbackLocal(readbackDepth, domVal, out uint localId, out bool hadPrev, out uint prevDepth);
                ExprId bodyOut;
                try
                {
                    bodyOut = ReadbackExpr(bodySyntax, _store.EnvPush(n.B, loc), n.C, readbackDepth + 1);
                }
                finally
                {
                    PopReadbackLocal(localId, hadPrev, prevDepth);
                }
                return _a.Forall(NameId.Anonymous, domExpr, bodyOut, BinderInfo.Default);
            }

            case ValKind.ForallConst:
            {
                ExprId domExpr = ReadbackVal(n.A, readbackDepth);
                ExprId codExpr = ReadbackVal(n.B, readbackDepth + 1);
                return _a.Forall(NameId.Anonymous, domExpr, codExpr, BinderInfo.Default);
            }

            case ValKind.ForallLam:
            {
                uint domVal = _store.BinderWord(valId);
                ExprId domExpr = ReadbackVal(domVal, readbackDepth);
                uint loc = PushReadbackLocal(readbackDepth, domVal, out uint localId, out bool hadPrev, out uint prevDepth);
                uint savedDepth = _depth;
                _depth = readbackDepth + 1;
                ExprId codExpr;
                try
                {
                    uint bodyTyVal = Infer(new ExprId(n.A), _store.EnvPush(n.B, loc), n.C, checkMode: false);
                    codExpr = ReadbackVal(bodyTyVal, readbackDepth + 1);
                }
                finally
                {
                    _depth = savedDepth;
                    PopReadbackLocal(localId, hadPrev, prevDepth);
                }
                return _a.Forall(NameId.Anonymous, domExpr, codExpr, BinderInfo.Default);
            }

            default:
#if DIESIS_V5
                ThrowReadbackValue(n.Kind);
                return default;
#else
                throw new InvalidOperationException($"Cannot read back value kind {n.Kind}.");
#endif
        }
    }

    private ExprId ReadbackExpr(ExprId expr, uint envId, uint subId, uint readbackDepth)
    {
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            throw new BudgetExceededException(
                "The type checker ran out of stack space: the recursion is too deep for this thread.");

        Node node = _a[expr];
        if (node.LooseBVars == 0 && (subId == ValueStore.EmptySub || (node.Flags & ExprTraits.HasLevelParam) == 0))
            return expr;

        switch (node.Tag)
        {
            case ExprKind.BVar:
                return ReadbackVal(_store.EnvLookup(envId, node.A), readbackDepth);

            case ExprKind.FVar:
            case ExprKind.MVar:
            case ExprKind.Lit:
                return expr;

            case ExprKind.Sort:
                return _a.Sort(EvalLevel(new LevelId((int)node.A), subId));

            case ExprKind.Const:
            {
                if (node.B == 0) return expr;
                uint listId = EvalConstLevelList(expr, subId);
                return _a.Const(
                    new NameId((int)node.A),
                    _store.LevelPool.AsSpan(_store.LevelListStart[listId], _store.LevelListLen[listId]));
            }

            case ExprKind.App:
                return _a.App(
                    ReadbackExpr(new ExprId(node.A), envId, subId, readbackDepth),
                    ReadbackExpr(new ExprId(node.B), envId, subId, readbackDepth));

            case ExprKind.Proj:
                return _a.Proj(
                    new NameId((int)node.A),
                    node.B,
                    ReadbackExpr(new ExprId(node.C), envId, subId, readbackDepth));

            case ExprKind.Lam:
            {
                ExprId dom = ReadbackExpr(new ExprId(node.A), envId, subId, readbackDepth);
                uint loc = PushReadbackLocal(readbackDepth, ValueStore.DummyVal, out uint localId, out bool hadPrev, out uint prevDepth);
                ExprId body;
                try { body = ReadbackExpr(new ExprId(node.B), _store.EnvPush(envId, loc), subId, readbackDepth + 1); }
                finally { PopReadbackLocal(localId, hadPrev, prevDepth); }
                return _a.Lam(_a.BinderName(expr), dom, body, _a.Binder(expr));
            }

            case ExprKind.ForallE:
            {
                ExprId dom = ReadbackExpr(new ExprId(node.A), envId, subId, readbackDepth);
                uint loc = PushReadbackLocal(readbackDepth, ValueStore.DummyVal, out uint localId, out bool hadPrev, out uint prevDepth);
                ExprId body;
                try { body = ReadbackExpr(new ExprId(node.B), _store.EnvPush(envId, loc), subId, readbackDepth + 1); }
                finally { PopReadbackLocal(localId, hadPrev, prevDepth); }
                return _a.Forall(_a.BinderName(expr), dom, body, _a.Binder(expr));
            }

            case ExprKind.LetE:
            {
                ExprId ty = ReadbackExpr(new ExprId(node.A), envId, subId, readbackDepth);
                ExprId val = ReadbackExpr(new ExprId(node.B), envId, subId, readbackDepth);
                uint loc = PushReadbackLocal(readbackDepth, ValueStore.DummyVal, out uint localId, out bool hadPrev, out uint prevDepth);
                ExprId body;
                try { body = ReadbackExpr(new ExprId(node.C), _store.EnvPush(envId, loc), subId, readbackDepth + 1); }
                finally { PopReadbackLocal(localId, hadPrev, prevDepth); }
                return _a.Let(_a.BinderName(expr), ty, val, body);
            }

            default:
#if DIESIS_V5
                ThrowReadbackExpr(node.Tag);
                return default;
#else
                throw new InvalidOperationException($"Cannot read back expression kind {node.Tag}.");
#endif
        }
    }

    private uint PushReadbackLocal(uint readbackDepth, uint typeVal, out uint localId, out bool hadPrev, out uint prevDepth)
    {
        uint loc = _store.GetOrCreateCanonicalLocal(readbackDepth, typeVal);
        localId = _store.Nodes[loc].A;
        hadPrev = _readbackLocalDepth.TryGetValue(localId, out prevDepth);
        _readbackLocalDepth[localId] = readbackDepth;
        return loc;
    }

    private void PopReadbackLocal(uint localId, bool hadPrev, uint prevDepth)
    {
        if (hadPrev) _readbackLocalDepth[localId] = prevDepth;
        else _readbackLocalDepth.Remove(localId);
    }
}
