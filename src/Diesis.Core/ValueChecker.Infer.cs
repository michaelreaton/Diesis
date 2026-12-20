using System;
using System.Buffers;
using System.Runtime.CompilerServices;

namespace Diesis;

internal sealed partial class ValueChecker
{
#if DIESIS_V5
    private readonly struct VerifyMode { }
    private readonly struct TypeOnlyMode { }
#endif

    // ---- syntax-directed type checking & inference -----------------------

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint Infer(ExprId expr, uint envId, uint subId, bool checkMode)
        => checkMode
            ? InferSpecialized<VerifyMode>(expr, envId, subId)
            : InferSpecialized<TypeOnlyMode>(expr, envId, subId);

    private uint InferSpecialized<TMode>(ExprId expr, uint envId, uint subId) where TMode : struct
#else
    private uint Infer(ExprId expr, uint envId, uint subId, bool checkMode)
#endif
    {
#if DIESIS_V5
        bool checkMode = typeof(TMode) != typeof(TypeOnlyMode);
#endif
        ref readonly Node node = ref _a[expr];
        ExprKind tag = node.Tag;
        if (tag is ExprKind.BVar or ExprKind.Sort or ExprKind.Lit or ExprKind.FVar)
            return InferCore(expr, envId, subId, checkMode);

        Burn();
        if (node.LooseBVars == 0 && subId == ValueStore.EmptySub)
        {
            if (checkMode)
            {
                if (_store.TryGetCheckedExpr(expr, out ValueStore.CheckedExprSlot cached)
                    && cached.MaxConstOrder < _visibleBelow
                    && UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId))
                {
                    if (cached.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = cached.MaxConstOrder;
                    return cached.TypeVal;
                }

                int outerMax = _subtreeMaxOrder;
                _subtreeMaxOrder = -1;
                bool outerAbsent = _absentRead;
                _absentRead = false;
                uint savedDepthClosed = _depth;
                // A nested closed term starts with no live locals. Keep the
                // suspended scope intact until we restore its depth below.
                int outerScope = _binderBase;
                _binderBase += (int)Math.Min(savedDepthClosed, OrdinalDepth);
                _depth = 0;
                uint result;
                try
                {
                    result = InferCore(expr, ValueStore.EmptyEnv, subId, checkMode: true);
                }
                finally
                {
                    _depth = savedDepthClosed;
                    _binderBase = outerScope;
                    if (_absentRead) outerAbsent = true;
                }

                int myMax = _subtreeMaxOrder;
                _subtreeMaxOrder = Math.Max(outerMax, myMax);
                bool hadAbsent = _absentRead;
                _absentRead = outerAbsent;

                if (!hadAbsent)
                {
                    uint upSet = (_a.Flags(expr) & ExprTraits.HasLevelParam) != 0 ? _currentUParamSetId : 0u;
                    _store.PutCheckedExpr(expr, result, myMax, upSet);
                }
                return result;
            }
            else
            {
                if (_store.TryGetCheckedExpr(expr, out ValueStore.CheckedExprSlot checkedHit)
                    && checkedHit.MaxConstOrder < _visibleBelow)
                {
                    if (checkedHit.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = checkedHit.MaxConstOrder;
                    return checkedHit.TypeVal;
                }
                if (_store.TryGetInferOnly(expr, _visibleBelow, out uint cached))
                    return cached;

                int outerMax = _subtreeMaxOrder;
                _subtreeMaxOrder = -1;
                bool outerAbsent = _absentRead;
                _absentRead = false;
                uint result;
                try
                {
                    result = InferCore(expr, envId, subId, checkMode: false);
                }
                finally
                {
                    if (_absentRead) outerAbsent = true;
                }

                int myMax = _subtreeMaxOrder;
                _subtreeMaxOrder = Math.Max(outerMax, myMax);
                bool hadAbsent = _absentRead;
                _absentRead = outerAbsent;

                if (!hadAbsent)
                    _store.PutInferOnly(expr, result, myMax);
                return result;
            }
        }

        // Open-expression or non-empty-sub DAG memo (session-scoped, visibility & uparam-checked).
        if (tag is ExprKind.App or ExprKind.Lam or ExprKind.ForallE or ExprKind.LetE or ExprKind.Proj)
        {
            uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            if (checkMode)
            {
                return VerifyClosure(expr, in node, envId, subId, out _);
            }
            else
            {
                if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot checkedHit)
                    && checkedHit.MaxConstOrder < _visibleBelow)
                {
                    if (checkedHit.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = checkedHit.MaxConstOrder;
                    return checkedHit.TypeVal;
                }
                if (TryInferOnlyOpen(expr, envId, effSub, out uint cachedOpen))
                    return cachedOpen;

                int outerMax = _subtreeMaxOrder;
                _subtreeMaxOrder = -1;
                bool outerAbsent = _absentRead;
                _absentRead = false;
                uint res;
                try
                {
                    res = InferCore(expr, envId, subId, checkMode: false);
                }
                finally
                {
                    if (_absentRead) outerAbsent = true;
                }

                int myMax = _subtreeMaxOrder;
                _subtreeMaxOrder = Math.Max(outerMax, myMax);
                bool hadAbsent = _absentRead;
                _absentRead = outerAbsent;

                if (!hadAbsent)
                    _store.PutInferOnlyOpen(expr, envId, effSub, res, myMax);
                return res;
            }
        }

        return InferCore(expr, envId, subId, checkMode);
    }

#if DIESIS_V2
    private uint VerifyClosure(ExprId expr, in Node node, uint envId, uint subId, out int closure, bool demand = false)
#else
    private uint VerifyClosure(ExprId expr, in Node node, uint envId, uint subId, out int closure)
#endif
    {
        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
#if DIESIS_GRAPH
#if DIESIS_V5
        closure = DemandNode(expr, in node, envId, effSub, create: true);
#else
        closure = OpenClosure(expr, envId, effSub, create: true);
#endif
        ref readonly ValueStore.Closure entry = ref _store.Graph[closure];
#if DIESIS_V5
        if (entry.CheckedType == 0 && (entry.Env & ValueStore.CaptureTag) != 0
            && node.Tag == ExprKind.App && subId == ValueStore.EmptySub && _scratchDepth == 0)
            ReuseRenamedApplication(expr, in node, closure, in entry);
#endif
        if (entry.CheckedType != 0 && entry.MaxOrder < _visibleBelow
            && UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
        {
            if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
            return entry.CheckedType;
        }
#else
        closure = 0;
        if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot hit)
            && hit.MaxConstOrder < _visibleBelow
            && UParamSetIsSubset(hit.UParamSetId, _currentUParamSetId))
        {
            if (hit.MaxConstOrder > _subtreeMaxOrder) _subtreeMaxOrder = hit.MaxConstOrder;
            return hit.TypeVal;
        }
#endif
        int outerMax = _subtreeMaxOrder;
        _subtreeMaxOrder = -1;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        uint res;
        try
        {
#if DIESIS_V5
            res = node.Tag == ExprKind.App
                ? InferApp(expr, in node, envId, subId, checkMode: true,
                    demand: demand && entry.ValuePlusOne == 0 ? closure : 0)
                : InferCore(expr, envId, subId, checkMode: true);
#elif DIESIS_V2
            res = demand && node.Tag == ExprKind.App && entry.ValuePlusOne == 0
                ? InferApp(expr, envId, subId, checkMode: true, demand: closure)
                : InferCore(expr, envId, subId, checkMode: true);
#else
            res = InferCore(expr, envId, subId, checkMode: true);
#endif
        }
        finally
        {
            if (_absentRead) outerAbsent = true;
        }

        int myMax = _subtreeMaxOrder;
        _subtreeMaxOrder = Math.Max(outerMax, myMax);
        bool hadAbsent = _absentRead;
        _absentRead = outerAbsent;

        if (!hadAbsent)
        {
            uint upSet = (node.Flags & ExprTraits.HasLevelParam) != 0 && subId == ValueStore.EmptySub
                ? _currentUParamSetId
                : 0u;
#if DIESIS_GRAPH
            // Recursive verification can move the node array. Resolve the id again.
            _store.CheckClosure(closure, res, myMax, upSet);
#else
            _store.PutInferCheckOpen(expr, envId, effSub, res, myMax, upSet);
#endif
        }
        return res;
    }

#if DIESIS_V5
    // A shift of de Bruijn indices changes the source id even when every
    // leaf still denotes exactly the same value. Use the head and the two
    // capture ids only as a hint. Keep each original graph entry, since
    // future consumers can still request either the judgment or its value.
    private readonly int[] _shifted = new int[8192];

    private void ReuseRenamedApplication(ExprId expr, in Node node, int closure, in ValueStore.Closure entry)
    {
        uint hash = unchecked(node.C + entry.Env * 31 + entry.Sub * 109);
        ref int slot = ref _shifted[hash & (uint)(_shifted.Length - 1)];
        int prior = slot;
        slot = closure;
        if (prior == 0) return;
        ref readonly ValueStore.Closure old = ref _store.Graph[prior];
        if (old.CheckedType == 0 || old.Env != entry.Env || old.Sub != entry.Sub
            || old.MaxOrder >= _visibleBelow || !UParamSetIsSubset(old.Parameters, _currentUParamSetId)) return;
        ExprId other = new(old.Expr);
        ref readonly Node prev = ref _a[other];
        if (prev.C != node.C || !SameApplication(expr, other, node.LooseBVars, prev.LooseBVars)) return;

        _store.CheckClosure(closure, old.CheckedType, old.MaxOrder, old.Parameters);
        if (entry.ValuePlusOne == 0 && old.ValuePlusOne != 0)
            _store.ForceClosure(closure, old.ValuePlusOne - 1);
    }

    // Both roots have one or two captured variables and the same ordered
    // pair of values. A lone variable occupies both positions. Compare only
    // applications, bound variables and identical closed subexpressions.
    private bool SameApplication(ExprId left, ExprId right, uint high, uint oldHigh)
    {
        // Bound speculative work even on a shared DAG. On exhaustion the
        // ordinary memoized checker handles the entire term.
        Span<(ExprId, ExprId)> pending = stackalloc (ExprId, ExprId)[16];
        pending[0] = (left, right);
        int count = 1;
        int remaining = pending.Length;
        while (count != 0)
        {
            if (remaining-- == 0) return false;
            CountTraverse();
            (left, right) = pending[--count];
            ref readonly Node a = ref _a[left];
            if (a.LooseBVars == 0)
            {
                if (left != right) return false;
                continue;
            }
            ref readonly Node b = ref _a[right];
            if (b.Tag != a.Tag || b.LooseBVars == 0) return false;
            if (a.Tag == ExprKind.BVar)
            {
                if ((a.LooseBVars == high) != (b.LooseBVars == oldHigh)) return false;
                continue;
            }
            if (a.Tag != ExprKind.App || count + 2 > pending.Length) return false;
            pending[count++] = (new(a.A), new(b.A));
            pending[count++] = (new(a.B), new(b.B));
        }
        return true;
    }
#endif

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InferCore(ExprId expr, uint envId, uint subId, bool checkMode)
        => checkMode
            ? InferCoreSpecialized<VerifyMode>(expr, envId, subId)
            : InferCoreSpecialized<TypeOnlyMode>(expr, envId, subId);

    private uint InferCoreSpecialized<TMode>(ExprId expr, uint envId, uint subId) where TMode : struct
#else
    private uint InferCore(ExprId expr, uint envId, uint subId, bool checkMode)
#endif
    {
#if DIESIS_V5
        bool checkMode = typeof(TMode) != typeof(TypeOnlyMode);
#endif
        ref readonly Node node = ref _a[expr];
        switch (node.Tag)
        {
            case ExprKind.BVar:
                return TypeOf(_store.EnvLookup(envId, node.A));

            case ExprKind.Sort:
            {
                LevelId l = new LevelId((int)node.A);
                if (checkMode && subId == ValueStore.EmptySub) CheckLevelDeclared(l);
                return _store.MkSort(_lv.Succ(EvalLevel(l, subId)));
            }

            case ExprKind.FVar:
                return InferExternalFVar(node.A);

            case ExprKind.MVar:
                throw new TypeCheckException("A metavariable reached the kernel.");

            case ExprKind.Const:
            {
                ReadOnlySpan<LevelId> us = _a.ConstLevels(expr);
                if (checkMode && subId == ValueStore.EmptySub)
                {
                    for (int i = 0; i < us.Length; i++) CheckLevelDeclared(us[i]);
                }

                ConstantInfo info = RequireConstant(new NameId((int)node.A));
                if (us.Length != info.LevelParams.Length)
#if DIESIS_V5
                    ThrowUniverseArity(info, us.Length);
#else
                    throw new TypeCheckException(
                        $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {us.Length}.");
#endif

                uint listId = EvalConstLevelList(expr, subId);
                return GetConstType(info, listId);
            }

            case ExprKind.Lit:
            {
                LiteralValue lit = _a.Literal(expr);
                if (lit.Kind == LiteralKind.Nat)
                {
                    if (_natName.IsAnonymous || FindConstant(_natName) is null)
                        throw new TypeCheckException("A numeral has a type only once Nat has been admitted as the built-in.");
                    return NatConstVal();
                }

                if (_stringName.IsAnonymous || FindConstant(_stringName) is null)
                    throw new TypeCheckException(
                        "A string literal has a type only once Nat, Char.ofNat and String.ofList have been admitted as the built-ins.");
                return StringConstVal();
            }

            case ExprKind.App:
#if DIESIS_V5
                return InferApp(expr, in node, envId, subId, checkMode);
#else
                return InferApp(expr, envId, subId, checkMode);
#endif

            case ExprKind.Lam:
                return InferLam(expr, envId, subId, checkMode);

            case ExprKind.ForallE:
                return InferForall(expr, envId, subId, checkMode);

            case ExprKind.LetE:
                return InferLet(expr, envId, subId, checkMode);

            case ExprKind.Proj:
                return InferProj(new NameId((int)node.A), node.B, new ExprId(node.C), envId, subId, checkMode);

            default:
#if DIESIS_V5
                ThrowCannotInfer(node.Tag);
                return 0;
#else
                throw new TypeCheckException($"Cannot infer the type of kind {node.Tag}.");
#endif
        }
    }

#if DIESIS_V5
    // Messages are formatted in helpers the JIT knows never return. Inline,
    // each interpolation's handler is a local with references that every
    // call zeroes in its prolog, on the success path too.
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowUniverseArity(ConstantInfo info, int given)
        => throw new TypeCheckException(
            $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {given}.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowCannotInfer(ExprKind tag)
        => throw new TypeCheckException($"Cannot infer the type of kind {tag}.");

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InferApp(ExprId expr, in Node rootNode, uint envId, uint subId, bool checkMode, int demand = 0)
        => checkMode
            ? InferAppSpecialized<VerifyMode>(expr, in rootNode, envId, subId, demand)
            : InferAppSpecialized<TypeOnlyMode>(expr, in rootNode, envId, subId, demand);

    private uint InferAppSpecialized<TMode>(ExprId expr, in Node rootNode, uint envId, uint subId, int demand = 0) where TMode : struct
#elif DIESIS_V2
    private uint InferApp(ExprId expr, uint envId, uint subId, bool checkMode, int demand = 0)
#else
    private uint InferApp(ExprId expr, uint envId, uint subId, bool checkMode)
#endif
    {
#if DIESIS_V5
        bool checkMode = typeof(TMode) != typeof(TypeOnlyMode);
#else
        ref readonly Node rootNode = ref _a[expr];
#endif
        bool rootClosed = rootNode.LooseBVars == 0 && subId == ValueStore.EmptySub;
        // Collect the suffix as we search for a checked prefix. A prefix
        // that supplies the function type contributes no arguments here.
        Span<ExprId> suffix = stackalloc ExprId[32];
        suffix[^1] = new ExprId(rootNode.B);
        int count = 1;
        ExprId cur = new ExprId(rootNode.A);
        uint prefixType = 0;
        bool hasPrefixType = false;
#if DIESIS_V3
        int checkedPrefix = 0;
#endif
#if DIESIS_V5
        // Keep the stopping node for linking. A successful closed
        // prefix replay advances cur to a different head below.
        ref readonly Node cn = ref _a[cur];
        while (cn.Tag == ExprKind.App)
        {
#else
        while (true)
        {
            ref readonly Node cn = ref _a[cur];
            if (cn.Tag != ExprKind.App) break;
#endif
            if (!rootClosed)
            {
                if (cn.LooseBVars == 0 && subId == ValueStore.EmptySub)
                {
#if DIESIS_V3
                    // Check the closed prefix as a unit so shared proofs keep their
                    // cached judgment. When the entire spine fits, replay its values
                    // in the binder program and check only the remaining arguments.
                    ExprId head = new ExprId(cn.C);
                    if (checkMode && count < suffix.Length && _a.Kind(head) == ExprKind.Const)
                    {
                        ExprId walk = cur;
                        int total = count;
                        while (walk != head && total < suffix.Length)
                        {
                            ref readonly Node app = ref _a[walk];
                            total++;
                            suffix[^total] = new ExprId(app.B);
                            walk = new ExprId(app.A);
                        }
                        if (walk == head)
                        {
                            Infer(cur, envId, subId, checkMode: true);
                            checkedPrefix = total - count;
                            count = total;
                            cur = head;
#if DIESIS_V5
                            cn = ref _a[cur];
#endif
                        }
                    }
#endif
                    break;
                }
                if ((!checkMode || _store.MayHaveCheckedOpen(cur))
                    && TryLookupCachedInfer(cur, envId, subId, checkMode, out prefixType))
                {
                    hasPrefixType = true;
                    break;
                }
            }
            if (count < suffix.Length)
                suffix[suffix.Length - 1 - count] = new ExprId(cn.B);
            count++;
            cur = new ExprId(cn.A);
#if DIESIS_V5
            cn = ref _a[cur];
#endif
        }

        if (count > suffix.Length)
            return InferAppLarge(expr, cur, count, prefixType, hasPrefixType, envId, subId, checkMode);

        Span<ExprId> args = suffix[^count..];

        uint fnType;
        int i = 0;

        // Fast path: Const head -> peel leading ForallE binders directly on a stack array
        // without calling GetConstType, Whnf, MkForall, EnvPush, or EnvFrame.
#if DIESIS_V5
        if (!hasPrefixType && cn.Tag == ExprKind.Const)
        {
            ref readonly Node cNode = ref cn;
#else
        if (!hasPrefixType && _a.Kind(cur) == ExprKind.Const)
        {
            ref readonly Node cNode = ref _a[cur];
#endif
#if DIESIS_V2
            if (TryLink(cur, in cNode, subId, checkMode, out ExprId piExpr, out uint piSub, out fnType))
            {
#else
            ReadOnlySpan<LevelId> us = _a.ConstLevels(cur);
            if (checkMode && subId == ValueStore.EmptySub)
            {
                for (int u = 0; u < us.Length; u++) CheckLevelDeclared(us[u]);
            }

            ConstantInfo info = RequireConstant(new NameId((int)cNode.A));
            if (us.Length != info.LevelParams.Length)
                throw new TypeCheckException(
                    $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {us.Length}.");

            uint listId = EvalConstLevelList(cur, subId);
            ExprId piExpr = info.Type;
            ref readonly Node piRoot = ref _a[piExpr];

            if (piRoot.Tag == ExprKind.ForallE)
            {
                uint piSub = (piRoot.Flags & ExprTraits.HasLevelParam) != 0
                    ? _store.InternSubForConst(info.Name, info.LevelParams, listId)
                    : ValueStore.EmptySub;
#endif
                uint revEpoch = NextRevEpoch();
#if DIESIS_V5
                // Each register replaces one consumed expression id.
                // If the telescope ends early, args[i..] is still untouched.
                Span<uint> revEnv = System.Runtime.InteropServices.MemoryMarshal.Cast<ExprId, uint>(args);
#else
                Span<uint> revEnv = stackalloc uint[count];
#endif
                while (i < count)
                {
#if DIESIS_V2
                    BinderCode instruction = Binder(piExpr);
                    if (instruction.Key == 0) break;
                    ExprId domExpr = instruction.Domain;
                    ExprId bodyExpr = instruction.Body;
                    bool needsValue = instruction.NeedsValue;
#if DIESIS_V5
                    // A demanded neutral spine includes even the arguments that
                    // disappear from its type. Compute them during verification.
                    needsValue |= demand != 0;
#endif
#else
                    ref readonly Node pn = ref _a[piExpr];
                    if (pn.Tag != ExprKind.ForallE) break;

                    ExprId domExpr = new ExprId(pn.A);
                    ExprId bodyExpr = new ExprId(pn.B);
#endif
                    uint argValue = ValueStore.DummyVal;
#if DIESIS_GRAPH
                    int child = 0;
#endif
#if DIESIS_V3
                    if (checkMode && i >= checkedPrefix)
#else
                    if (checkMode)
#endif
                    {
                        ExprId argExpr = args[i];
                        ref readonly Node argNode = ref _a[argExpr];
#if DIESIS_V5
                        // A closed lambda may occur under many unrelated binders.
                        // Keep its reusable inferred type independent of the caller.
                        if (argNode.Tag == ExprKind.Lam && argNode.LooseBVars != 0)
                        {
                            uint expected = instruction.Register < (uint)i
                                ? revEnv[i - 1 - (int)instruction.Register]
                                : EvalRev(domExpr, revEnv[..i], piSub, revEpoch);
                            CheckTerm(argExpr, envId, subId, expected, null, argIndex: i);
                        }
                        else
#endif
                        {
                            uint actualVal;
                            if (argNode.Tag == ExprKind.BVar)
                            {
                                argValue = _store.EnvLookup(envId, argNode.A);
                                actualVal = TypeOf(argValue);
                            }
#if DIESIS_GRAPH
                            else if (argNode.Tag == ExprKind.App && argNode.LooseBVars != 0)
                            {
                                Burn();
#if DIESIS_V2
                                actualVal = VerifyClosure(argExpr, in argNode, envId, subId, out child, needsValue);
#else
                                actualVal = VerifyClosure(argExpr, in argNode, envId, subId, out child);
#endif
                            }
#endif
                            else actualVal = Infer(argExpr, envId, subId, checkMode: true);
#if DIESIS_V5
                            // The binder already identifies a register domain. Keep
                            // that operand for conversion even when identity fails.
                            if (instruction.Register < (uint)i)
                            {
                                uint expected = revEnv[i - 1 - (int)instruction.Register];
                                if (actualVal != expected)
                                {
                                    CountTraverse();
                                    ConvertArgument(actualVal, expected, argExpr, i);
                                }
                            }
                            else if (!MatchesBinder(in instruction, actualVal, revEnv[..i], piSub))
                            {
                                ConvertArgument(actualVal, EvalRev(domExpr, revEnv[..i], piSub, revEpoch), argExpr, i);
                            }
#else
#if DIESIS_V2
                            bool matched = instruction.Register < (uint)i
                                ? actualVal == revEnv[i - 1 - (int)instruction.Register]
                                : MatchesValRev(actualVal, domExpr, revEnv[..i], piSub);
                            if (!matched)
#else
                            if (!MatchesValRev(actualVal, domExpr, revEnv[..i], piSub))
#endif
                            {
                                uint domVal = EvalRev(domExpr, revEnv[..i], piSub, revEpoch);
                                if (actualVal != domVal)
                                {
                                    bool setEager = IsEagerReduceApp(argExpr);
                                    bool equal;
                                    if (setEager && !_eagerReduce)
                                    {
                                        _eagerReduce = true;
                                        try { equal = IsDefEq(actualVal, domVal); }
                                        finally { _eagerReduce = false; }
                                    }
                                    else
                                    {
                                        equal = IsDefEq(actualVal, domVal);
                                    }
                                    if (!equal)
#if DIESIS_V5
                                        ThrowArgumentType(i);
#else
                                        throw new TypeCheckException($"Argument {i} has the wrong type.");
#endif
                                }
                            }
#endif
                        }
                    }

#if DIESIS_V2
                    if (!needsValue)
                    {
                        revEnv[i] = ValueStore.DummyVal;
                        demand = 0;
                    }
#else
                    if (!_a.UsesBVar0(bodyExpr)) revEnv[i] = ValueStore.DummyVal;
#endif
                    else if (argValue != ValueStore.DummyVal)
                    {
                        CountTraverse();
                        revEnv[i] = argValue;
                    }
#if DIESIS_GRAPH
                    else if (child != 0)
                    {
#if DIESIS_V4
                        revEnv[i] = ForceApplication(child, args[i], envId, subId);
#else
                        CountTraverse();
                        uint forced = _store.Graph[child].ValuePlusOne;
                        revEnv[i] = forced == 0
                            ? EvalCompound(args[i], in _a[args[i]], envId, subId, child)
                            : forced - 1;
#endif
                    }
#endif
                    else revEnv[i] = Eval(args[i], envId, subId);
                    piExpr = bodyExpr;
                    i++;
                }

                fnType = EvalRev(piExpr, revEnv[..i], piSub, revEpoch);
#if DIESIS_V2
                // Every argument was checked and materialized in source order.
                // With a neutral constant head this is exactly the value that
                // the caller would reconstruct by walking the spine again.
                if (demand != 0 && i == count)
                {
                    CountTraverse();
                    uint head = EvalConst(cur, in cNode, subId);
#if DIESIS_V5
                    _store.ForceClosure(demand, _store.ConstantApplication(head, revEnv));
#else
                    _store.ForceClosure(demand, _store.MkApp(head, revEnv));
#endif
                }
#endif
            }
#if !DIESIS_V2
            else
            {
                fnType = GetConstType(info, listId);
            }
#endif
        }
        else
        {
            fnType = hasPrefixType ? prefixType : Infer(cur, envId, subId, checkMode);
        }

#if DIESIS_V5
        if (i == count) return fnType;
        return InferRemaining(cur, args, i, fnType, envId, subId, checkMode);
    }

    private uint InferRemaining(ExprId cur, ReadOnlySpan<ExprId> args, int i, uint fnType,
        uint envId, uint subId, bool checkMode)
    {
        int count = args.Length;
#endif
        while (i < count)
        {
            fnType = Whnf(fnType);
            if (!IsForallKind(_store.Nodes[fnType].Kind))
#if DIESIS_V5
                ThrowNotFunction(FullArgIndex(cur, i));
#else
                throw new TypeCheckException($"Applied a term of non-function type at argument {FullArgIndex(cur, i)}.");
#endif

            uint domVal = ForallDomain(fnType);
            if (checkMode)
            {
                ExprId argExpr = args[i];
                uint actualVal = _a.Kind(argExpr) == ExprKind.BVar
                    ? TypeOf(_store.EnvLookup(envId, _a[argExpr].A))
                    : Infer(argExpr, envId, subId, checkMode: true);
                if (actualVal != domVal)
                {
                    bool setEager = IsEagerReduceApp(argExpr);
                    bool equal;
                    if (setEager && !_eagerReduce)
                    {
                        _eagerReduce = true;
                        try { equal = IsDefEq(actualVal, domVal); }
                        finally { _eagerReduce = false; }
                    }
                    else
                    {
                        equal = IsDefEq(actualVal, domVal);
                    }
                    if (!equal)
#if DIESIS_V5
                        ThrowArgumentType(_a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
#else
                        throw new TypeCheckException($"Argument {(_a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i)} has the wrong type.");
#endif
                }
            }

            if (!ForallUsesArg(fnType))
            {
                fnType = InstForall(fnType, ValueStore.DummyVal);
            }
            else
            {
                uint argVal = Eval(args[i], envId, subId);
                fnType = InstForall(fnType, argVal);
            }
            i++;
        }

        return fnType;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InferAppLarge(
        ExprId expr,
        ExprId cur,
        int count,
        uint prefixType,
        bool hasPrefixType,
        uint envId,
        uint subId,
        bool checkMode)
    {
        ExprId[] rentedArgs = ArrayPool<ExprId>.Shared.Rent(count);
        try
        {
            Span<ExprId> args = rentedArgs.AsSpan(0, count);
            ExprId walk = expr;
            for (int k = count - 1; k >= 0; k--)
            {
                ref readonly Node wn = ref _a[walk];
                args[k] = new ExprId(wn.B);
                walk = new ExprId(wn.A);
            }

            uint fnType;
            int i = 0;

            if (!hasPrefixType && _a.Kind(cur) == ExprKind.Const)
            {
                ref readonly Node cNode = ref _a[cur];
                ReadOnlySpan<LevelId> us = _a.ConstLevels(cur);
                if (checkMode && subId == ValueStore.EmptySub)
                {
                    for (int u = 0; u < us.Length; u++) CheckLevelDeclared(us[u]);
                }

                ConstantInfo info = RequireConstant(new NameId((int)cNode.A));
                if (us.Length != info.LevelParams.Length)
                    throw new TypeCheckException(
                        $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {us.Length}.");

                uint listId = EvalConstLevelList(cur, subId);
                ExprId piExpr = info.Type;
                ref readonly Node piRoot = ref _a[piExpr];

                if (piRoot.Tag == ExprKind.ForallE)
                {
                    uint piSub = (piRoot.Flags & ExprTraits.HasLevelParam) != 0
                        ? _store.InternSubForConst(info.Name, info.LevelParams, listId)
                        : ValueStore.EmptySub;
                    uint revEpoch = NextRevEpoch();
                    uint[] rentedRev = ArrayPool<uint>.Shared.Rent(count);
                    try
                    {
                        Span<uint> revEnv = rentedRev.AsSpan(0, count);
                        while (i < count)
                        {
                            ref readonly Node pn = ref _a[piExpr];
                            if (pn.Tag != ExprKind.ForallE) break;

                            ExprId domExpr = new ExprId(pn.A);
                            ExprId bodyExpr = new ExprId(pn.B);
                            if (checkMode)
                            {
                                ExprId argExpr = args[i];
                                ref readonly Node argNode = ref _a[argExpr];
                                uint actualVal = argNode.Tag == ExprKind.BVar
                                    ? TypeOf(_store.EnvLookup(envId, argNode.A))
                                    : Infer(argExpr, envId, subId, checkMode: true);
                                if (!MatchesValRev(actualVal, domExpr, revEnv[..i], piSub))
                                {
                                    uint domVal = EvalRev(domExpr, revEnv[..i], piSub, revEpoch);
                                    if (actualVal != domVal)
                                    {
                                        bool setEager = IsEagerReduceApp(argExpr);
                                        bool equal;
                                        if (setEager && !_eagerReduce)
                                        {
                                            _eagerReduce = true;
                                            try { equal = IsDefEq(actualVal, domVal); }
                                            finally { _eagerReduce = false; }
                                        }
                                        else
                                        {
                                            equal = IsDefEq(actualVal, domVal);
                                        }
                                        if (!equal)
#if DIESIS_V5
                                            ThrowArgumentType(i);
#else
                                            throw new TypeCheckException($"Argument {i} has the wrong type.");
#endif
                                    }
                                }
                            }

                            revEnv[i] = _a.LooseBVars(bodyExpr) != 0 && _a.UsesBVar0(bodyExpr)
                                ? Eval(args[i], envId, subId)
                                : ValueStore.DummyVal;
                            piExpr = bodyExpr;
                            i++;
                        }

                        fnType = EvalRev(piExpr, revEnv[..i], piSub, revEpoch);
                    }
                    finally
                    {
                        ArrayPool<uint>.Shared.Return(rentedRev);
                    }
                }
                else
                {
                    fnType = GetConstType(info, listId);
                }
            }
            else
            {
                fnType = hasPrefixType ? prefixType : Infer(cur, envId, subId, checkMode);
            }

            while (i < count)
            {
                fnType = Whnf(fnType);
                if (!IsForallKind(_store.Nodes[fnType].Kind))
#if DIESIS_V5
                    ThrowNotFunction(FullArgIndex(cur, i));
#else
                    throw new TypeCheckException($"Applied a term of non-function type at argument {FullArgIndex(cur, i)}.");
#endif

                uint domVal = ForallDomain(fnType);
                if (checkMode)
                {
                    ExprId argExpr = args[i];
                    uint actualVal = _a.Kind(argExpr) == ExprKind.BVar
                        ? TypeOf(_store.EnvLookup(envId, _a[argExpr].A))
                        : Infer(argExpr, envId, subId, checkMode: true);
                    if (actualVal != domVal)
                    {
                        bool setEager = IsEagerReduceApp(argExpr);
                        bool equal;
                        if (setEager && !_eagerReduce)
                        {
                            _eagerReduce = true;
                            try { equal = IsDefEq(actualVal, domVal); }
                            finally { _eagerReduce = false; }
                        }
                        else
                        {
                            equal = IsDefEq(actualVal, domVal);
                        }
                        if (!equal)
#if DIESIS_V5
                            ThrowArgumentType(_a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
#else
                            throw new TypeCheckException($"Argument {(_a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i)} has the wrong type.");
#endif
                    }
                }

                if (!ForallUsesArg(fnType))
                    fnType = InstForall(fnType, ValueStore.DummyVal);
                else
                    fnType = InstForall(fnType, Eval(args[i], envId, subId));
                i++;
            }

            return fnType;
        }
        finally
        {
            ArrayPool<ExprId>.Shared.Return(rentedArgs);
        }
    }

    private bool TryLookupCachedInfer(ExprId expr, uint envId, uint subId, bool checkMode, out uint typeVal)
    {
        if (_a.IsClosed(expr) && subId == ValueStore.EmptySub)
        {
            if (checkMode)
            {
                if (_store.TryGetCheckedExpr(expr, out ValueStore.CheckedExprSlot cached)
                    && cached.MaxConstOrder < _visibleBelow
                    && UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId))
                {
                    if (cached.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = cached.MaxConstOrder;
                    typeVal = cached.TypeVal;
                    return true;
                }
                typeVal = 0;
                return false;
            }
            else
            {
                if (_store.TryGetCheckedExpr(expr, out ValueStore.CheckedExprSlot checkedHit)
                    && checkedHit.MaxConstOrder < _visibleBelow)
                {
                    if (checkedHit.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = checkedHit.MaxConstOrder;
                    typeVal = checkedHit.TypeVal;
                    return true;
                }
                return _store.TryGetInferOnly(expr, _visibleBelow, out typeVal);
            }
        }

        uint effSub = (_a.Flags(expr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if (checkMode)
        {
            if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot openHit)
                && openHit.MaxConstOrder < _visibleBelow
                && UParamSetIsSubset(openHit.UParamSetId, _currentUParamSetId))
            {
                if (openHit.MaxConstOrder > _subtreeMaxOrder)
                    _subtreeMaxOrder = openHit.MaxConstOrder;
                typeVal = openHit.TypeVal;
                return true;
            }
            typeVal = 0;
            return false;
        }

        if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot openChecked)
            && openChecked.MaxConstOrder < _visibleBelow)
        {
            if (openChecked.MaxConstOrder > _subtreeMaxOrder)
                _subtreeMaxOrder = openChecked.MaxConstOrder;
            typeVal = openChecked.TypeVal;
            return true;
        }
        return TryInferOnlyOpen(expr, envId, effSub, out typeVal);
    }

    private uint InferLam(ExprId expr, uint envId, uint subId, bool checkMode)
    {
        ExprId domExpr = _a.BindingDomain(expr);
        ExprId bodyExpr = _a.BindingBody(expr);
#if DIESIS_V4
        uint domVal = EvaluateDomain(domExpr, envId, subId, checkMode, out _);
#else
        if (checkMode) EnsureSort(domExpr, envId, subId, checkMode: true);
        uint domVal = Eval(domExpr, envId, subId);
#endif

        if (checkMode)
        {
            uint loc = OpenLocal(domVal);
            uint bodyTy;
            try
            {
                bodyTy = Infer(bodyExpr, _store.EnvPush(envId, loc), subId, checkMode: true);
            }
            finally
            {
                _depth--;
            }

            if (!_a.UsesBVar0(bodyExpr) || !_store.IsOpen(bodyTy))
                return _store.MkForallConst(domVal, bodyTy);

            uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
            uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            return _store.MkForallLam(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
        }
        else
        {
            if (!_a.UsesBVar0(bodyExpr))
            {
                uint bodyTy = Infer(bodyExpr, _store.EnvPush(envId, ValueStore.DummyVal), subId, checkMode: false);
                return _store.MkForallConst(domVal, bodyTy);
            }

            uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
            uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            return _store.MkForallLam(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
        }
    }

    private uint InferForall(ExprId expr, uint envId, uint subId, bool checkMode)
    {
        int count = 0;
        ExprId cur = expr;
        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            count++;
            cur = _a.BindingBody(cur);
        }

        LevelId[]? rented = count <= 32 ? null : ArrayPool<LevelId>.Shared.Rent(count);
        Span<LevelId> domLevels = rented is null ? stackalloc LevelId[count] : rented.AsSpan(0, count);
        uint savedDepth = _depth;
        try
        {
            cur = expr;
            for (int i = 0; i < count; i++)
            {
                ExprId domExpr = _a.BindingDomain(cur);
#if DIESIS_V4
                uint domVal;
                if (checkMode) domVal = EvaluateDomain(domExpr, envId, subId, true, out domLevels[i]);
                else
                {
                    domLevels[i] = EnsureSort(domExpr, envId, subId, checkMode: false);
                    domVal = Eval(domExpr, envId, subId);
                }
#else
                domLevels[i] = EnsureSort(domExpr, envId, subId, checkMode);
                uint domVal = Eval(domExpr, envId, subId);
#endif
                uint loc = OpenLocal(domVal);
                envId = _store.EnvPush(envId, loc);
                cur = _a.BindingBody(cur);
            }

            LevelId bodyLevel = EnsureSort(cur, envId, subId, checkMode);
            for (int i = count - 1; i >= 0; i--)
                bodyLevel = _lv.IMax(domLevels[i], bodyLevel);
            return _store.MkSort(bodyLevel);
        }
        finally
        {
            _depth = savedDepth;
            if (rented is not null) ArrayPool<LevelId>.Shared.Return(rented);
        }
    }

    private uint InferLet(ExprId expr, uint envId, uint subId, bool checkMode)
    {
        while (_a.Kind(expr) == ExprKind.LetE)
        {
            ExprId tyExpr = _a.LetType(expr);
            ExprId valExpr = _a.LetValue(expr);
            if (checkMode)
            {
#if DIESIS_V4
                uint tyVal = EvaluateDomain(tyExpr, envId, subId, true, out _);
#else
                EnsureSort(tyExpr, envId, subId, checkMode: true);
                uint tyVal = Eval(tyExpr, envId, subId);
#endif
                uint actualVal = _a.Kind(valExpr) == ExprKind.BVar
                    ? TypeOf(_store.EnvLookup(envId, _a[valExpr].A))
                    : Infer(valExpr, envId, subId, checkMode: true);
                if (actualVal != tyVal && !IsDefEq(actualVal, tyVal))
                    throw new TypeCheckException("A let binding's value does not match its declared type.");
            }
            ExprId bodyExpr = _a.LetBody(expr);
            uint valVal = _a.UsesBVar0(bodyExpr) ? Eval(valExpr, envId, subId) : ValueStore.DummyVal;
            envId = _store.EnvPush(envId, valVal);
            expr = bodyExpr;
        }

        return Infer(expr, envId, subId, checkMode);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int FullArgIndex(ExprId head, int suffixIndex)
    {
        int prefix = 0;
        while (_a.Kind(head) == ExprKind.App)
        {
            prefix++;
            head = _a.AppFn(head);
        }
        return prefix + suffixIndex;
    }

#if DIESIS_V5
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
#else
    [MethodImpl(MethodImplOptions.NoInlining)]
#endif
    private static void ThrowMismatch(string? mismatchMessage, int argIndex)
        => throw new TypeCheckException(mismatchMessage ?? $"Argument {argIndex} has the wrong type.");

    private void CheckTerm(
        ExprId term,
        uint envId,
        uint subId,
        uint expectedTypeVal,
        string? mismatchMessage,
        bool allowEagerReduce = false,
        int argIndex = -1)
    {
        if (_a.Kind(term) == ExprKind.Lam)
        {
            uint effSub = (_a.Flags(term) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            if (_store.TryGetLamCheck(term, envId, effSub, expectedTypeVal, out ValueStore.LamCheckSlot lamHit)
                && lamHit.MaxConstOrder < _visibleBelow
                && UParamSetIsSubset(lamHit.UParamSetId, _currentUParamSetId))
            {
                if (lamHit.MaxConstOrder > _subtreeMaxOrder)
                    _subtreeMaxOrder = lamHit.MaxConstOrder;
                return;
            }

            int outerMax = _subtreeMaxOrder;
            _subtreeMaxOrder = -1;
            bool outerAbsent = _absentRead;
            _absentRead = false;
            try
            {
                CheckTermCore(term, envId, subId, expectedTypeVal, mismatchMessage, allowEagerReduce, argIndex);
            }
            finally
            {
                if (_absentRead) outerAbsent = true;
            }

            int myMax = _subtreeMaxOrder;
            _subtreeMaxOrder = Math.Max(outerMax, myMax);
            bool hadAbsent = _absentRead;
            _absentRead = outerAbsent;

            if (!hadAbsent)
            {
                uint upSet = (_a.Flags(term) & ExprTraits.HasLevelParam) != 0 && subId == ValueStore.EmptySub
                    ? _currentUParamSetId
                    : 0u;
                _store.PutLamCheck(term, envId, effSub, expectedTypeVal, myMax, upSet);
            }
            return;
        }

        CheckTermCore(term, envId, subId, expectedTypeVal, mismatchMessage, allowEagerReduce, argIndex);
    }

    private void CheckTermCore(
        ExprId term,
        uint envId,
        uint subId,
        uint expectedTypeVal,
        string? mismatchMessage,
        bool allowEagerReduce,
        int argIndex)
    {
        uint savedDepth = _depth;
        try
        {
            while (true)
            {
                ref readonly Node tn = ref _a[term];
                ExprKind k = tn.Tag;
                if (k == ExprKind.BVar)
                {
                    uint actualBVar = TypeOf(_store.EnvLookup(envId, tn.A));
                    if (actualBVar != expectedTypeVal && !IsDefEq(actualBVar, expectedTypeVal))
                        ThrowMismatch(mismatchMessage, argIndex);
                    return;
                }

                if (k == ExprKind.LetE)
                {
                    Burn();
                    ExprId tyExpr = new ExprId(tn.A);
                    ExprId valExpr = new ExprId(tn.B);
#if DIESIS_V4
                    uint tyVal = EvaluateDomain(tyExpr, envId, subId, true, out _);
#else
                    EnsureSort(tyExpr, envId, subId, checkMode: true);
                    uint tyVal = Eval(tyExpr, envId, subId);
#endif
                    CheckTerm(valExpr, envId, subId, tyVal, "A let binding's value does not match its declared type.");
                    uint valVal = Eval(valExpr, envId, subId);
                    envId = _store.EnvPush(envId, valVal);
                    term = new ExprId(tn.C);
                    continue;
                }

                if (k == ExprKind.Lam)
                {
                    Burn();
                    if (TryLookupCachedInfer(term, envId, subId, checkMode: true, out uint cachedLamType))
                    {
                        if (cachedLamType != expectedTypeVal && !IsDefEq(cachedLamType, expectedTypeVal))
                            ThrowMismatch(mismatchMessage, argIndex);
                        return;
                    }

                    uint expW = Whnf(expectedTypeVal);
                    if (IsForallKind(_store.Nodes[expW].Kind))
                    {
                        ExprId domExpr = new ExprId(tn.A);
#if DIESIS_V4
                        uint domVal = EvaluateDomain(domExpr, envId, subId, true, out _);
#else
                        EnsureSort(domExpr, envId, subId, checkMode: true);
                        uint domVal = Eval(domExpr, envId, subId);
#endif
                        uint expDom = ForallDomain(expW);
                        if (domVal != expDom && !IsDefEq(domVal, expDom))
                            ThrowMismatch(mismatchMessage, argIndex);

                        uint loc = OpenLocal(domVal);
                        expectedTypeVal = InstForall(expW, loc);
                        envId = _store.EnvPush(envId, loc);
                        term = new ExprId(tn.B);
                        allowEagerReduce = false;
                        continue;
                    }
                }

                uint actualVal = Infer(term, envId, subId, checkMode: true);
                if (actualVal == expectedTypeVal) return;

                bool setEager = allowEagerReduce && IsEagerReduceApp(term);
                bool equal;
                if (setEager && !_eagerReduce)
                {
                    _eagerReduce = true;
                    try { equal = IsDefEq(actualVal, expectedTypeVal); }
                    finally { _eagerReduce = false; }
                }
                else
                {
                    equal = IsDefEq(actualVal, expectedTypeVal);
                }

                if (!equal)
                    ThrowMismatch(mismatchMessage, argIndex);
                return;
            }
        }
        finally
        {
            _depth = savedDepth;
        }
    }

#if DIESIS_V5
    // Keep conversion and its exception handler off the binder loop's stack.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ConvertArgument(uint actual, uint expected, ExprId expression, int index)
    {
        if (actual == expected) return;
        bool equal;
        if (!_eagerReduce && IsEagerReduceApp(expression))
        {
            _eagerReduce = true;
            try { equal = IsDefEq(actual, expected); }
            finally { _eagerReduce = false; }
        }
        else equal = IsDefEq(actual, expected);
        if (!equal) ThrowArgumentType(index);
    }
#endif

    private bool IsEagerReduceApp(ExprId term)
    {
        NameId eager = _owner.EagerReduce;
        if (eager.IsAnonymous || _a.Kind(term) != ExprKind.App) return false;
        ExprId fn1 = _a.AppFn(term);
        if (_a.Kind(fn1) != ExprKind.App) return false;
        ExprId head = _a.AppFn(fn1);
        return _a.Kind(head) == ExprKind.Const && _a.ConstName(head) == eager;
    }

#if DIESIS_V4
    // A domain needs a sort judgment and its value. Keep the handle returned
    // by verification across reduction, even if the graph moves in between.
    private uint EvaluateDomain(ExprId expr, uint env, uint sub, bool check, out LevelId level)
    {
        ref readonly Node node = ref _a[expr];
        if (check && node.Tag == ExprKind.App && node.LooseBVars != 0)
        {
            Burn();
            uint type = VerifyClosure(expr, in node, env, sub, out int child, demand: true);
            uint sort = Whnf(type);
            if (_store.Nodes[sort].Kind != ValKind.Sort)
                throw new TypeCheckException("Expected a type.");
            level = new LevelId((int)_store.Nodes[sort].A);
            return ForceApplication(child, expr, env, sub);
        }
        level = check ? EnsureSort(expr, env, sub, checkMode: true) : default;
        return Eval(expr, env, sub);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ForceApplication(int child, ExprId expr, uint env, uint sub)
    {
        CountTraverse();
        uint forced = _store.Graph[child].ValuePlusOne;
        return forced == 0 ? EvalCompound(expr, in _a[expr], env, sub, child) : forced - 1;
    }
#endif

    private LevelId EnsureSort(ExprId expr, uint envId, uint subId, bool checkMode)
    {
        uint ty = Whnf(Infer(expr, envId, subId, checkMode));
        ref readonly ValNode n = ref _store.Nodes[ty];
        if (n.Kind != ValKind.Sort)
            throw new TypeCheckException("Expected a type.");
        return new LevelId((int)n.A);
    }

    // ---- value-level TypeOf & projection typing --------------------------

#if DIESIS_V5
    // Nearly every request reads the memo. Keep that read in the caller.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint TypeOf(uint val)
    {
        uint cached = _store.Memos[val].TypePlus1;
        return cached != 0 ? cached - 1 : TypeOfUnknown(val);
    }

    private uint TypeOfUnknown(uint val)
    {
#else
    private uint TypeOf(uint val)
    {
        uint cached = _store.Memos[val].TypePlus1;
        if (cached != 0) return cached - 1;

#endif
        uint res = TypeOfCore(val);
        if (!_absentRead) _store.Memos[val].TypePlus1 = res + 1;
        return res;
    }

    private uint TypeOfCore(uint val)
    {
        Burn();
        ref readonly ValNode n = ref _store.Nodes[val];
        switch (n.Kind)
        {
            case ValKind.NeuLocal:
                if (n.B == ValueStore.DummyVal)
                {
                    if (_externalFVarByLocalId.TryGetValue(n.A, out uint fvarId))
#if DIESIS_V5
                        ThrowNotInContext(fvarId);
#else
                        throw new TypeCheckException($"Free variable {fvarId} is not in the local context.");
#endif
                    if (_looseBVarByLocalId.TryGetValue(n.A, out uint looseIdx))
#if DIESIS_V5
                        LooseArgument(looseIdx);
#else
                        throw new TypeCheckException($"Loose bound variable #{looseIdx} reached inference; the term is not closed.");
#endif
                }
                return n.B;

            case ValKind.Sort:
                return _store.MkSort(_lv.Succ(new LevelId((int)n.A)));

            case ValKind.LitNatSmall:
                if (_natName.IsAnonymous || FindConstant(_natName) is null)
                    throw new TypeCheckException("A numeral has a type only once Nat has been admitted as the built-in.");
                return NatConstVal();

            case ValKind.LitRef:
            {
                LiteralValue lit = _store.RefLiterals[(int)n.A];
                if (lit.Kind == LiteralKind.Nat)
                {
                    if (_natName.IsAnonymous || FindConstant(_natName) is null)
                        throw new TypeCheckException("A numeral has a type only once Nat has been admitted as the built-in.");
                    return NatConstVal();
                }
                if (_stringName.IsAnonymous || FindConstant(_stringName) is null)
                    throw new TypeCheckException(
                        "A string literal has a type only once Nat, Char.ofNat and String.ofList have been admitted as the built-ins.");
                return StringConstVal();
            }

            case ValKind.NeuConst:
            {
                ConstantInfo info = RequireConstant(new NameId((int)n.A));
                if (_store.LevelListLen[n.B] != info.LevelParams.Length)
#if DIESIS_V5
                    ThrowUniverseArity(info, _store.LevelListLen[n.B]);
#else
                    throw new TypeCheckException(
                        $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {_store.LevelListLen[n.B]}.");
#endif
                return GetConstType(info, n.B);
            }

            case ValKind.Lam:
            {
                ExprId lamExpr = new ExprId(n.A);
                uint lamEnv = n.B;
                uint lamSub = n.C;
                uint domVal = ForceLamDomain(val);
                ExprId bodyExpr = _a.BindingBody(lamExpr);
                if (!_a.UsesBVar0(bodyExpr))
                {
                    uint cod = Infer(bodyExpr, _store.EnvPush(lamEnv, ValueStore.DummyVal), lamSub, checkMode: false);
                    return _store.MkForallConst(domVal, cod);
                }

                uint bodyEnv = TrimEnvForBinderBody(lamEnv, bodyExpr);
                uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? lamSub : ValueStore.EmptySub;
                return _store.MkForallLam(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
            }

            case ValKind.ForallConst:
            {
                uint dom = n.A;
                uint cod = n.B;
                LevelId d = EnsureSortVal(dom);
                LevelId c = EnsureSortVal(cod);
                return _store.MkSort(_lv.IMax(d, c));
            }

            case ValKind.Forall:
            case ValKind.ForallLam:
            {
                uint domVal = _store.BinderWord(val);
                LevelId d = EnsureSortVal(domVal);
                uint loc = OpenLocal(domVal);
                LevelId c;
                try
                {
                    c = EnsureSortVal(InstForall(val, loc));
                }
                finally
                {
                    _depth--;
                }
                return _store.MkSort(_lv.IMax(d, c));
            }

            case ValKind.NeuApp:
            {
                int spineStart = (int)n.B;
                int spineLen = (int)n.C;
                int consumed = 0;
                uint headType;
#if DIESIS_V3
                if (_store.Nodes[n.A].Kind == ValKind.NeuConst)
                    headType = ConstantSpineType(n.A, _store.SpinePool.AsSpan(spineStart, spineLen), out consumed);
                else
#endif
                    headType = TypeOf(n.A);
                for (int i = consumed; i < spineLen; i++)
                {
                    headType = Whnf(headType);
                    if (!IsForallKind(_store.Nodes[headType].Kind))
#if DIESIS_V5
                        ThrowNotFunction(i);
#else
                        throw new TypeCheckException($"Applied a term of non-function type at argument {i}.");
#endif
                    headType = InstForall(headType, _store.SpinePool[spineStart + i]);
                }
                return headType;
            }

            case ValKind.NeuProj:
            {
                NameId structName = new NameId((int)n.A);
                uint fieldIdx = n.B;
                uint target = n.C;
                uint targetType = Whnf(TypeOf(target));
                return ProjType(structName, fieldIdx, target, targetType);
            }

            default:
#if DIESIS_V5
                ThrowCannotInferValue(n.Kind);
                return default;
#else
                throw new TypeCheckException($"Cannot infer the type of value kind {n.Kind}.");
#endif
        }
    }

#if DIESIS_V3
    // TypeOf runs on values. Argument verification stays in InferApp. For
    // an explicit telescope, substitution into the result needs no domains.
    // The spine is already in EvalRev order (last argument is variable zero).
    private uint ConstantSpineType(uint head, ReadOnlySpan<uint> args, out int consumed)
    {
        ref readonly ValNode node = ref _store.Nodes[head];
        ConstantInfo info = RequireConstant(new NameId((int)node.A));
        uint levels = node.B;
        consumed = 0;
        if (_store.LevelListLen[levels] != info.LevelParams.Length)
            return TypeOf(head);

        ExprId tail = info.Type;
        while (consumed < args.Length && _a.Kind(tail) == ExprKind.ForallE)
        {
            CountTraverse();
            tail = _a.BindingBody(tail);
            consumed++;
        }
        if (consumed == 0) return TypeOf(head);

        uint sub = (_a.Flags(tail) & ExprTraits.HasLevelParam) != 0
            ? _store.InternSubForConst(info.Name, info.LevelParams, levels)
            : ValueStore.EmptySub;
        return EvalRev(tail, args[..consumed], sub, NextRevEpoch());
    }
#endif

    private LevelId EnsureSortVal(uint typeVal)
    {
        uint s = Whnf(TypeOf(typeVal));
        ref readonly ValNode n = ref _store.Nodes[s];
        if (n.Kind != ValKind.Sort)
            throw new TypeCheckException("Expected a type.");
        return new LevelId((int)n.A);
    }

    private bool IsPropVal(uint typeVal)
    {
        try
        {
            uint cur = typeVal;
            uint savedDepth = _depth;
            try
            {
                while (true)
                {
                    ref readonly ValNode n = ref _store.Nodes[cur];
                    if (n.Kind == ValKind.ForallConst)
                    {
                        cur = n.B;
                        continue;
                    }
                    if (n.Kind is ValKind.Forall or ValKind.ForallLam)
                    {
                        uint loc = OpenLocal(_store.BinderWord(cur));
                        cur = InstForall(cur, loc);
                        continue;
                    }
                    break;
                }

                uint s = Whnf(TypeOf(cur));
                ref readonly ValNode sn = ref _store.Nodes[s];
                return sn.Kind == ValKind.Sort && _lv.IsZero(_lv.Normalize(new LevelId((int)sn.A), _levelStep));
            }
            finally
            {
                _depth = savedDepth;
            }
        }
        catch (TypeCheckException)
        {
            return false;
        }
    }

    private uint InferProj(NameId structName, uint fieldIdx, ExprId targetExpr, uint envId, uint subId, bool checkMode)
    {
        RequireConstant(structName);
        uint targetType = Whnf(Infer(targetExpr, envId, subId, checkMode));
        uint targetVal = Eval(targetExpr, envId, subId);
        return ProjType(structName, fieldIdx, targetVal, targetType);
    }

    private uint ProjType(NameId structName, uint fieldIdx, uint targetVal, uint targetType)
    {
        RequireConstant(structName);
        ref readonly ValNode tn = ref _store.Nodes[targetType];
        uint head;
        int spineStart = 0;
        int spineLen = 0;
        if (tn.Kind == ValKind.NeuConst)
        {
            head = targetType;
        }
        else if (tn.Kind == ValKind.NeuApp)
        {
            head = tn.A;
            spineStart = (int)tn.B;
            spineLen = (int)tn.C;
        }
        else
        {
#if DIESIS_V5
            ThrowProjectionTarget(structName);
            return 0;
#else
            throw new TypeCheckException($"projection expects a value of the structure it names (#{structName.Value})");
#endif
        }

        ref readonly ValNode hn = ref _store.Nodes[head];
        if (hn.Kind != ValKind.NeuConst || new NameId((int)hn.A) != structName)
#if DIESIS_V5
            ThrowProjectionTarget(structName);
#else
            throw new TypeCheckException($"projection expects a value of the structure it names (#{structName.Value})");
#endif

        if (!TryVisibleStructureConstructor(structName, out NameId ctorName))
#if DIESIS_V5
            ThrowNotStructure(structName);
#else
            throw new TypeCheckException($"#{structName.Value} is not a single-constructor type and has no projections");
#endif

        ConstantInfo ctor = RequireConstant(ctorName);
#if DIESIS_V5
        ConstructorMeta? found = FindVisibleConstructor(ctorName);
        if (found is null) ThrowNotStructure(structName);
        ConstructorMeta meta = found;
#else
        ConstructorMeta meta = FindVisibleConstructor(ctorName)
            ?? throw new TypeCheckException($"#{structName.Value} is not a single-constructor type and has no projections");
#endif

        if (spineLen < (int)meta.NumParams)
            throw new TypeCheckException("the structure type is not fully applied to its parameters");

        uint structLevels = hn.B;
        if (_store.LevelListLen[structLevels] != ctor.LevelParams.Length)
            throw new TypeCheckException("structure universe argument count mismatch");

        bool structIsProp = _lv.IsZero(_lv.Normalize(EnsureSortVal(targetType), _levelStep));
        if (!structIsProp)
        {
            ExprId fieldBinder = ctor.Type;
            uint pEnv = ValueStore.EmptyEnv;
            for (int i = 0; i < meta.NumParams; i++)
            {
                if (_a.Kind(fieldBinder) != ExprKind.ForallE)
                    throw new TypeCheckException("the constructor has fewer parameters than declared");
                pEnv = _store.EnvPush(pEnv, _store.SpinePool[spineStart + i]);
                fieldBinder = _a.BindingBody(fieldBinder);
            }

            for (uint j = 0; j < fieldIdx; j++)
            {
                if (_a.Kind(fieldBinder) != ExprKind.ForallE)
#if DIESIS_V5
                    ThrowNoField(fieldIdx);
#else
                    throw new TypeCheckException($"the structure has no field {fieldIdx}");
#endif
                pEnv = _store.EnvPush(pEnv, _store.MkProj(structName, j, targetVal));
                fieldBinder = _a.BindingBody(fieldBinder);
            }

            if (_a.Kind(fieldBinder) != ExprKind.ForallE)
#if DIESIS_V5
                ThrowNoField(fieldIdx);
#else
                throw new TypeCheckException($"the structure has no field {fieldIdx}");
#endif

            uint ctorSub = _store.InternSub(ctor.LevelParams, structLevels);
            return Eval(_a.BindingDomain(fieldBinder), pEnv, ctorSub);
        }

        uint ctorType = GetConstType(ctor, structLevels);
        for (int i = 0; i < meta.NumParams; i++)
        {
            uint w = Whnf(ctorType);
            if (!IsForallKind(_store.Nodes[w].Kind))
                throw new TypeCheckException("the constructor has fewer parameters than declared");
            ctorType = InstForall(w, _store.SpinePool[spineStart + i]);
        }

        for (uint j = 0; j < fieldIdx; j++)
        {
            uint w = Whnf(ctorType);
            if (!IsForallKind(_store.Nodes[w].Kind))
#if DIESIS_V5
                ThrowNoField(fieldIdx);
#else
                throw new TypeCheckException($"the structure has no field {fieldIdx}");
#endif

            if (ForallUsesArg(w))
            {
                if (!_lv.IsZero(_lv.Normalize(EnsureSortVal(ForallDomain(w)), _levelStep)))
#if DIESIS_V5
                    ThrowFieldDependsOnData(fieldIdx, j);
#else
                    throw new TypeCheckException(
                        $"field {fieldIdx} of a proposition depends on field {j}, which is not a proof");
#endif
                ctorType = InstForall(w, _store.MkProj(structName, j, targetVal));
            }
            else
            {
                ctorType = InstForall(w, ValueStore.DummyVal);
            }
        }

        uint fieldPi = Whnf(ctorType);
        if (!IsForallKind(_store.Nodes[fieldPi].Kind))
#if DIESIS_V5
            ThrowNoField(fieldIdx);
#else
            throw new TypeCheckException($"the structure has no field {fieldIdx}");
#endif

        uint fieldType = ForallDomain(fieldPi);
        if (!_lv.IsZero(_lv.Normalize(EnsureSortVal(fieldType), _levelStep)))
#if DIESIS_V5
            ThrowFieldNotProof(fieldIdx);
#else
            throw new TypeCheckException(
                $"field {fieldIdx} of a proposition is not a proof and cannot be projected");
#endif

        return fieldType;
    }

#if DIESIS_V5
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowProjectionTarget(NameId structName)
        => throw new TypeCheckException($"projection expects a value of the structure it names (#{structName.Value})");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNotStructure(NameId structName)
        => throw new TypeCheckException($"#{structName.Value} is not a single-constructor type and has no projections");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNoField(uint fieldIdx)
        => throw new TypeCheckException($"the structure has no field {fieldIdx}");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowFieldDependsOnData(uint fieldIdx, uint j)
        => throw new TypeCheckException($"field {fieldIdx} of a proposition depends on field {j}, which is not a proof");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowFieldNotProof(uint fieldIdx)
        => throw new TypeCheckException($"field {fieldIdx} of a proposition is not a proof and cannot be projected");
#endif
}
