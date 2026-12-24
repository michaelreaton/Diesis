// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

public sealed partial class TypeChecker
{
    /// <summary>
    /// A term paired with delayed bound-variable and universe-parameter substitutions.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Weak head reduction evaluates terms as closures on a Krivine-style argument stack instead
    /// of eagerly rebuilding syntax trees at every beta, zeta, projection or delta step. A binder's
    /// domain, a discarded argument, a non-projected structure field or an intermediate application
    /// spine is never traversed or interned unless reduction actually demands it.
    /// </para>
    /// <para>
    /// Every binding in <see cref="_envVals"/> carries its own <see cref="Env"/> and
    /// <see cref="LEnv"/> captured at the site where the argument or let-value originated. When a
    /// closure is materialised back into the arena, substituting a bound variable resolves it in
    /// its own level environment rather than the callee's, preventing universe-parameter capture
    /// when caller and callee share parameter names.
    /// </para>
    /// <para>
    /// All closure stacks belong to the enclosing top-level reduction call and are restored in
    /// <c>finally</c>, so no closure or arena id can outlive the call or survive a rollback.
    /// </para>
    /// </remarks>
    private readonly struct Clos(ExprId expr, int env, int lEnv)
    {
        public readonly ExprId Expr = expr;
        public readonly int Env = env;
        public readonly int LEnv = lEnv;
    }

    private struct EnvFrame
    {
        public int Parent;
        public int Start;
        public int Count;
        public int TotalCount;
    }

    private struct EnvVal
    {
        public Clos Value;
        public uint MaterializedPlus1;
        public uint WhnfPlus1;
    }

    private struct LevelEnvEntry
    {
        public NameId[] Params;
        public int ArgsStart;
        public int ArgsCount;
    }

    private const int MachineStackRetainedSlots = 4_096;

    /// <summary>
    /// Lazy unfold count per polymorphic constant instance in the current run. Instances unfolded
    /// fewer than <see cref="PolyCacheThreshold"/> times stay lazy on the closure stack; hotter
    /// definitions populate <see cref="_constLevelCache"/> so later unfolds run with <c>lenv = -1</c>.
    /// </summary>
    private Dictionary<uint, byte> _unfoldHits = [];

    private Clos[] _argStack = new Clos[256];
    private int _argTop;

    private EnvFrame[] _envFrames = new EnvFrame[128];
    private int _envFrameTop;

    private EnvVal[] _envVals = new EnvVal[256];
    private int _envValTop;

    private LevelEnvEntry[] _lEnvs = new LevelEnvEntry[64];
    private int _lEnvTop;

    private LevelId[] _lArgs = new LevelId[128];
    private int _lArgTop;

    private const uint EnvValSeenOnceBit = 0x8000_0000u;

    private Clos[] _iotaScratch = new Clos[64];
    private int _iotaScratchTop;

    /// <summary>
    /// Bare terms projected once without caching their full WHNF in <see cref="_whnfCache"/>.
    /// First projection reduces on the closure stack and extracts only the requested field without
    /// materialising sibling fields; a second projection routes through <see cref="Whnf(ExprId)"/>
    /// so shared structures populate <see cref="_whnfCache"/>. Cleared before every rollback.
    /// </summary>
    private HashSet<uint> _projSeenOnce = [];

    private readonly Stack<(ExprId Expr, uint Depth)> _bvarScanStack = new();
    private readonly HashSet<(uint Expr, uint Depth)> _bvarScanVisited = [];

    /// <summary>
    /// Trims oversized closure-machine buffers at declaration/run rollback boundaries so a single
    /// huge reduction does not pin large arrays for the rest of the run.
    /// </summary>
    private void TrimMachineStacks()
    {
        if (_argTop == 0 && _argStack.Length > MachineStackRetainedSlots)
            _argStack = new Clos[MachineStackRetainedSlots];
        if (_envFrameTop == 0 && _envFrames.Length > MachineStackRetainedSlots)
            _envFrames = new EnvFrame[MachineStackRetainedSlots];
        if (_envValTop == 0 && _envVals.Length > MachineStackRetainedSlots)
            _envVals = new EnvVal[MachineStackRetainedSlots];
        if (_lEnvTop == 0 && _lEnvs.Length > MachineStackRetainedSlots)
            _lEnvs = new LevelEnvEntry[MachineStackRetainedSlots];
        if (_lArgTop == 0 && _lArgs.Length > MachineStackRetainedSlots)
            _lArgs = new LevelId[MachineStackRetainedSlots];
        if (_iotaScratchTop == 0 && _iotaScratch.Length > MachineStackRetainedSlots)
            _iotaScratch = new Clos[MachineStackRetainedSlots];
        _bvarScanStack.Clear();
        _bvarScanStack.TrimExcess(MachineStackRetainedSlots);
        _bvarScanVisited.Clear();
        _bvarScanVisited.TrimExcess(MachineStackRetainedSlots);
        EmptyCache(ref _unfoldHits);
        EmptySet(ref _projSeenOnce);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void PushArg(Clos clos)
    {
        int top = _argTop;
        if (top == _argStack.Length)
            LargePages.Resize(ref _argStack, checked(top * 2));
        _argStack[top] = clos;
        _argTop = top + 1;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void PushEnvVal(Clos clos)
    {
        int top = _envValTop;
        if (top == _envVals.Length)
            LargePages.Resize(ref _envVals, checked(top * 2));
        _envVals[top] = new EnvVal { Value = clos, MaterializedPlus1 = 0, WhnfPlus1 = 0 };
        _envValTop = top + 1;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int PushEnvFrame(int parent, int start, int count)
    {
        int top = _envFrameTop;
        if (top == _envFrames.Length)
            LargePages.Resize(ref _envFrames, checked(top * 2));
        int parentTotal = parent < 0 ? 0 : _envFrames[parent].TotalCount;
        _envFrames[top] = new EnvFrame
        {
            Parent = parent,
            Start = start,
            Count = count,
            TotalCount = checked(parentTotal + count),
        };
        _envFrameTop = top + 1;
        return top;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int LookupEnvSlot(int env, uint index)
    {
        int cur = env;
        uint rem = index;
        while (cur >= 0)
        {
            ref readonly EnvFrame f = ref _envFrames[cur];
            if (rem < (uint)f.Count)
                return f.Start + (f.Count - 1 - (int)rem);
            rem -= (uint)f.Count;
            cur = f.Parent;
        }

#if DIESIS_V5
        ThrowEnvDepth(index);
        return 0;
    }

    // Formatted out of line: inlined, the message handler became a local
    // with references that each reducer zeroed in its prolog on every call.
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowEnvDepth(uint index)
        => throw new InvalidOperationException($"Bound variable #{index} exceeded environment depth.");
#else
        throw new InvalidOperationException($"Bound variable #{index} exceeded environment depth.");
    }
#endif

    private int PushLevelEnv(NameId[] ps, ReadOnlySpan<LevelId> rawArgs, int outerLEnv)
    {
        if (ps.Length == 0) return -1;

        if (outerLEnv < 0)
        {
            if (IsIdentityLevelSubstitution(ps, rawArgs))
            {
                LevelInstantiationIdentities++;
                return -1;
            }

            int start = _lArgTop;
            int needed = checked(start + rawArgs.Length);
            if (needed > _lArgs.Length)
                LargePages.Resize(ref _lArgs, Math.Max(needed, checked(_lArgs.Length * 2)));
            rawArgs.CopyTo(_lArgs.AsSpan(start, rawArgs.Length));
            _lArgTop = needed;

            int top = _lEnvTop;
            if (top == _lEnvs.Length)
                Array.Resize(ref _lEnvs, checked(top * 2));
            _lEnvs[top] = new LevelEnvEntry { Params = ps, ArgsStart = start, ArgsCount = rawArgs.Length };
            _lEnvTop = top + 1;
            return top;
        }
        else
        {
            int start = _lArgTop;
            int needed = checked(start + rawArgs.Length);
            if (needed > _lArgs.Length)
                LargePages.Resize(ref _lArgs, Math.Max(needed, checked(_lArgs.Length * 2)));

            ref readonly LevelEnvEntry outer = ref _lEnvs[outerLEnv];
            NameId[] outerParams = outer.Params;
            ReadOnlySpan<LevelId> outerArgs = _lArgs.AsSpan(outer.ArgsStart, outer.ArgsCount);

            for (int i = 0; i < rawArgs.Length; i++)
            {
                LevelId raw = rawArgs[i];
                _lArgs[start + i] = _lv.HasParam(raw)
                    ? _lv.InstantiateParams(raw, outerParams, outerArgs)
                    : raw;
            }

            if (IsIdentityLevelSubstitution(ps, _lArgs.AsSpan(start, rawArgs.Length)))
            {
                LevelInstantiationIdentities++;
                return -1;
            }

            _lArgTop = needed;
            int top = _lEnvTop;
            if (top == _lEnvs.Length)
                Array.Resize(ref _lEnvs, checked(top * 2));
            _lEnvs[top] = new LevelEnvEntry { Params = ps, ArgsStart = start, ArgsCount = rawArgs.Length };
            _lEnvTop = top + 1;
            return top;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private LevelId EvalLevel(LevelId l, int lEnv)
    {
        if (lEnv < 0 || !_lv.HasParam(l)) return l;
        ref readonly LevelEnvEntry entry = ref _lEnvs[lEnv];
        return _lv.InstantiateParams(l, entry.Params, _lArgs.AsSpan(entry.ArgsStart, entry.ArgsCount));
    }

    /// <summary>
    /// True when <paramref name="e"/> can take a weak-head reduction step without delta or numeral
    /// arithmetic. Used to bypass both the <see cref="_whnfCoreCache"/> probe and the reduction
    /// machine for the vast majority of terms that are already in weak head normal form.
    /// </summary>
    private bool MayReduceWithoutDelta(ExprId e)
    {
        ExprKind kind = _a.Kind(e);
        if (kind is ExprKind.LetE or ExprKind.Proj) return true;
        if (kind != ExprKind.App) return false;

        ExprId head = _a.AppHead(e);
        ExprKind headKind = _a.Kind(head);
        if (headKind is ExprKind.Lam or ExprKind.LetE or ExprKind.Proj) return true;
        if (headKind != ExprKind.Const) return false;

        NameId cname = _a.ConstName(head);
        return FindRecursor(cname) is not null
            || (!_quotMk.IsAnonymous && (cname == _quotLift || cname == _quotInd));
    }

    private bool CanConstAppReduce(ExprId appHead, bool delta)
    {
        NameId hn = _a.ConstName(appHead);
        if (FindRecursor(hn) is not null) return true;
        if (!_quotMk.IsAnonymous && (hn == _quotLift || hn == _quotInd)) return true;
        if (!delta) return false;
        if (_nat is not null && (hn == _nat.Succ || IsAcceleratedNatOp(hn))) return true;
        ConstantInfo? c = FindConstant(hn);
        return c is not null && c.IsDeltaCandidate
            && _a.ConstLevels(appHead).Length == c.LevelParams.Length;
    }

    private ExprId WhnfMachineRun(ExprId e, bool delta, bool cheapProj, bool checkCacheInitially = false)
    {
        int savedArgTop = _argTop;
        int savedEnvFrameTop = _envFrameTop;
        int savedEnvValTop = _envValTop;
        int savedLEnvTop = _lEnvTop;
        int savedLArgTop = _lArgTop;

        try
        {
            ExprId cur = e;
            int env = -1;
            int lenv = -1;
            ReduceClos(ref cur, ref env, ref lenv, savedArgTop, delta, cheapProj, checkCacheInitially, rootExpr: e);
            return MaterializeApp(new Clos(cur, env, lenv), savedArgTop);
        }
        finally
        {
            _argTop = savedArgTop;
            _envFrameTop = savedEnvFrameTop;
            _envValTop = savedEnvValTop;
            _lEnvTop = savedLEnvTop;
            _lArgTop = savedLArgTop;
        }
    }

    /// <summary>
    /// Unfolds <paramref name="definition"/> at the head of <paramref name="e"/> and chains any
    /// further strictly-higher-priority delta unfolds (relative to <paramref name="otherDef"/>)
    /// directly inside the closure machine before materialising once.
    /// </summary>
    /// <remarks>
    /// Chaining stops whenever the other side could take a projection or numeral step, or when
    /// the unfolded head is not a delta candidate strictly higher in priority than
    /// <paramref name="otherDef"/>, or could trigger numeral/offset comparison. Every chained step
    /// is therefore the exact step <see cref="LazyDeltaReduction"/> would take next.
    /// </remarks>
    private ExprId WhnfCoreUnfoldedChain(
        ConstantInfo definition,
        ExprId e,
        ConstantInfo? otherDef,
        ExprId otherTerm,
        bool allowChain = true)
    {
        WhnfCoreCalls++;

        bool otherBlocks = !allowChain;
        if (!otherBlocks && otherDef is null && _a.Kind(_a.AppHead(otherTerm)) == ExprKind.Proj)
        {
            otherBlocks = true;
        }
        else if (!otherBlocks && _nat is not null)
        {
            ExprKind ok = _a.Kind(otherTerm);
            if (ok == ExprKind.Lit)
            {
                otherBlocks = true;
            }
            else
            {
                ExprId oh = _a.AppHead(otherTerm);
                if (_a.Kind(oh) == ExprKind.Const)
                {
                    NameId on = _a.ConstName(oh);
                    if (on == _nat.Zero || on == _nat.Succ || IsAcceleratedNatOp(on))
                        otherBlocks = true;
                }
            }
        }

        int savedArgTop = _argTop;
        int savedEnvFrameTop = _envFrameTop;
        int savedEnvValTop = _envValTop;
        int savedLEnvTop = _lEnvTop;
        int savedLArgTop = _lArgTop;

        try
        {
            ExprId walk = e;
            int pushed = 0;
            while (_a.Kind(walk) == ExprKind.App)
            {
                PushArg(new Clos(_a.AppArg(walk), -1, -1));
                walk = _a.AppFn(walk);
                pushed++;
            }
            if (pushed > 0)
            {
                SpineOfCalls++;
                SpineOfArgs += pushed;
            }

            ExprId cur = default;
            int env = -1;
            int lenv = -1;
            UnfoldConstInMachine(definition, walk, savedArgTop, ref cur, ref env, ref lenv);

            ReduceClos(ref cur, ref env, ref lenv, savedArgTop, delta: false, cheapProj: true);

            while (!otherBlocks)
            {
                if (_a.Kind(cur) == ExprKind.App)
                {
                    ExprId appHead = _a.AppHead(cur);
                    if (_a.Kind(appHead) != ExprKind.Const) break;
                    NameId ahn = _a.ConstName(appHead);
                    if (_nat is not null && (ahn == _nat.Zero || ahn == _nat.Succ || IsAcceleratedNatOp(ahn)))
                        break;
                    ConstantInfo? ahDef = FindConstant(ahn);
                    if (ahDef is null || !ahDef.IsDeltaCandidate
                        || _a.ConstLevels(appHead).Length != ahDef.LevelParams.Length)
                        break;
                    if (otherDef is not null && CompareHints(ahDef, otherDef) >= 0)
                        break;

                    UnwindApp(cur, env, lenv, out cur);
                    if (env >= 0 && _a.LooseBVars(cur) == 0) env = -1;
                    if (lenv >= 0 && (_a.Flags(cur) & ExprTraits.HasLevelParam) == 0) lenv = -1;
                    Burn();
                    WhnfCoreCalls++;
                    UnfoldConstInMachine(ahDef, cur, savedArgTop, ref cur, ref env, ref lenv);
                    ReduceClos(ref cur, ref env, ref lenv, savedArgTop, delta: false, cheapProj: true);
                    continue;
                }

                if (_a.Kind(cur) != ExprKind.Const) break;
                NameId cname = _a.ConstName(cur);
                if (_nat is not null && (cname == _nat.Zero || cname == _nat.Succ || IsAcceleratedNatOp(cname)))
                    break;
                ConstantInfo? nextDef = FindConstant(cname);
                if (nextDef is null || !nextDef.IsDeltaCandidate
                    || _a.ConstLevels(cur).Length != nextDef.LevelParams.Length)
                    break;
                if (otherDef is not null && CompareHints(nextDef, otherDef) >= 0)
                    break;

                Burn();
                WhnfCoreCalls++;
                UnfoldConstInMachine(nextDef, cur, savedArgTop, ref cur, ref env, ref lenv);
                ReduceClos(ref cur, ref env, ref lenv, savedArgTop, delta: false, cheapProj: true);
            }

            return MaterializeApp(new Clos(cur, env, lenv), savedArgTop);
        }
        finally
        {
            _argTop = savedArgTop;
            _envFrameTop = savedEnvFrameTop;
            _envValTop = savedEnvValTop;
            _lEnvTop = savedLEnvTop;
            _lArgTop = savedLArgTop;
        }
    }

    private void UnfoldConstInMachine(
        ConstantInfo c,
        ExprId constNode,
        int argBase,
        ref ExprId cur,
        ref int env,
        ref int lenv)
    {
        ExprId val = c.Value ?? throw new InvalidOperationException("Constant has no value.");
        env = -1;

        if (c.LevelParams.Length == 0)
        {
            cur = val;
            lenv = -1;
            return;
        }

        int argCount = _argTop - argBase;
        if (lenv < 0)
        {
            if (UseConstLevelCache && _constLevelCache.TryGetValue(constNode.Value, out ExprId hit))
            {
                LevelInstantiationHits++;
                cur = hit;
                return;
            }

            if (argCount == 0)
            {
                cur = InstantiateConstLevels(c, constNode);
                return;
            }

            // Strip up to argCount leading lambdas: their binder domains are discarded by beta
            // reduction and never need universe substitution. If the remaining body has no
            // universe parameters (the common case for class method projections and combinators),
            // universe substitution is bypassed altogether.
            ExprId stripped = val;
            int lamCount = 0;
            while (lamCount < argCount && _a.Kind(stripped) == ExprKind.Lam)
            {
                stripped = _a.BindingBody(stripped);
                lamCount++;
            }

            if ((_a.Flags(stripped) & ExprTraits.HasLevelParam) == 0)
            {
                if (lamCount > 0)
                {
                    int start = _envValTop;
                    for (int i = 0; i < lamCount; i++)
                        PushEnvVal(_argStack[--_argTop]);
                    env = PushEnvFrame(-1, start, lamCount);
                }
                cur = stripped;
                return;
            }

            // Body mentions universe parameters. Run lazily for cold instances (including 0-arg
            // instances such as projected structures); populate _constLevelCache once an instance
            // reaches PolyCacheThreshold so hot definitions hit the cache in O(1) with lenv = -1.
            if (UseConstLevelCache)
            {
                int threshold = PolyCacheThreshold;
                if (threshold <= 0)
                {
                    cur = InstantiateConstLevels(c, constNode);
                    return;
                }
                if (threshold < 255)
                {
                    ref byte hits = ref CollectionsMarshal.GetValueRefOrAddDefault(_unfoldHits, constNode.Value, out _);
                    if (hits >= threshold)
                    {
                        cur = InstantiateConstLevels(c, constNode);
                        return;
                    }
                    hits++;
                }
            }

            lenv = PushLevelEnv(c.LevelParams, _a.ConstLevels(constNode), -1);
            if (lamCount > 0)
            {
                int start = _envValTop;
                for (int i = 0; i < lamCount; i++)
                    PushEnvVal(_argStack[--_argTop]);
                env = PushEnvFrame(-1, start, lamCount);
            }
            cur = stripped;
            return;
        }

        // Inside an existing lazy level environment: compose and stay lazy.
        lenv = PushLevelEnv(c.LevelParams, _a.ConstLevels(constNode), lenv);
        cur = val;
    }

    private void ReduceClos(
        ref ExprId cur,
        ref int env,
        ref int lenv,
        int argBase,
        bool delta,
        bool cheapProj,
        bool checkCache = true,
        ExprId rootExpr = default)
    {
        Burn();

        while (true)
        {
            if (env >= 0 && _a.LooseBVars(cur) == 0) env = -1;
            if (lenv >= 0 && (_a.Flags(cur) & ExprTraits.HasLevelParam) == 0) lenv = -1;

            if (checkCache && env < 0 && lenv < 0 && _argTop == argBase)
            {
                if (delta)
                {
                    if (_whnfCache.TryGetValue(cur.Value, out ExprId wHit))
                    {
                        WhnfCacheHits++;
                        cur = wHit;
                        return;
                    }
                }
                else if (UseWhnfCoreCache)
                {
                    ExprKind ck = _a.Kind(cur);
                    if (ck is ExprKind.App or ExprKind.LetE or ExprKind.Proj
                        && _whnfCoreCache.TryGetValue(cur.Value, out ExprId cHit))
                    {
                        WhnfCoreCacheHits++;
                        cur = cHit;
                        return;
                    }
                }
            }
            checkCache = true;

            ExprKind kind = _a.Kind(cur);

            if (kind == ExprKind.App)
            {
                if (_argTop == argBase)
                {
                    ExprId appHead = _a.AppHead(cur);
                    ExprKind hk = _a.Kind(appHead);
                    if (hk is not (ExprKind.Lam or ExprKind.LetE or ExprKind.Proj or ExprKind.Const)
                        && (env < 0 || hk != ExprKind.BVar))
                        return;
                    if (hk == ExprKind.Const && !CanConstAppReduce(appHead, delta))
                        return;
                }

                // When unwinding a recursor-headed application in full/whnf-core mode, consult
                // _whnfCache/_whnfCoreCache on closed sub-applications and route exact-arity
                // closed recursor sub-applications through Whnf/WhnfCore so higher-order recursors
                // (e.g. `ih (ih a)`) share their computed values instead of re-reducing exponentially.
                ExprId unwindHead = _a.AppHead(cur);
                RecursorMeta? bareRec = !cheapProj && _a.Kind(unwindHead) == ExprKind.Const
                    ? FindRecursor(_a.ConstName(unwindHead))
                    : null;
                ExprId topApp = cur;
                int prevArgTop = _argTop;
                int pushed = 0;
                bool hitRecCache = false;
                ExprId matchedRecApp = default;
                do
                {
                    if (bareRec is not null && cur != rootExpr
                        && (env < 0 || _a.LooseBVars(cur) == 0)
                        && (lenv < 0 || (_a.Flags(cur) & ExprTraits.HasLevelParam) == 0))
                    {
                        if (delta && _whnfCache.TryGetValue(cur.Value, out ExprId recHit))
                        {
                            WhnfCacheHits++;
                            matchedRecApp = cur;
                            cur = recHit;
                            env = -1;
                            lenv = -1;
                            hitRecCache = true;
                            break;
                        }
                        if (!delta && UseWhnfCoreCache && _whnfCoreCache.TryGetValue(cur.Value, out ExprId coreHit))
                        {
                            WhnfCoreCacheHits++;
                            matchedRecApp = cur;
                            cur = coreHit;
                            env = -1;
                            lenv = -1;
                            hitRecCache = true;
                            break;
                        }
                    }
                    PushArg(new Clos(_a.AppArg(cur), env, lenv));
                    cur = _a.AppFn(cur);
                    pushed++;
                }
                while (_a.Kind(cur) == ExprKind.App);
                SpineOfCalls++;
                SpineOfArgs += pushed;

                if (hitRecCache)
                {
                    if (_argTop == argBase) return;
                    if (cur == matchedRecApp) return;
                    if (_a.Kind(cur) == ExprKind.App) continue;
                }
                else if (bareRec is not null && pushed >= bareRec.Arity)
                {
                    int trailing = pushed - bareRec.Arity;
                    ExprId exactRecApp = topApp;
                    for (int t = 0; t < trailing; t++)
                        exactRecApp = _a.AppFn(exactRecApp);
                    if (exactRecApp != rootExpr
                        && (env < 0 || _a.LooseBVars(exactRecApp) == 0)
                        && (lenv < 0 || (_a.Flags(exactRecApp) & ExprTraits.HasLevelParam) == 0))
                    {
                        _argTop = prevArgTop + trailing;
                        cur = delta ? Whnf(exactRecApp) : WhnfCore(exactRecApp);
                        env = -1;
                        lenv = -1;
                        if (cur == exactRecApp || _argTop == argBase)
                            return;
                        continue;
                    }
                }

                if (env >= 0 && _a.LooseBVars(cur) == 0) env = -1;
                if (lenv >= 0 && (_a.Flags(cur) & ExprTraits.HasLevelParam) == 0) lenv = -1;
                kind = _a.Kind(cur);
            }

            switch (kind)
            {
                case ExprKind.BVar:
                {
                    if (env < 0) return;
                    uint idx = _a.BVarIndex(cur);
                    int total = _envFrames[env].TotalCount;
                    if (idx >= (uint)total) return;

                    int slot = LookupEnvSlot(env, idx);
                    ref readonly EnvVal ev = ref _envVals[slot];

                    // Call-by-need thunk reuse in full WHNF: if this binding has already been
                    // reduced to WHNF, reuse it immediately; when reducing it bare (no pending
                    // args) or when it holds a non-value computation (App/Proj/LetE, never Const
                    // so accelerated Nat ops still see their arguments), compute and memoise its
                    // WHNF so repeated references never re-reduce exponentially.
                    if (delta && !cheapProj)
                    {
                        uint cachedWhnf = ev.WhnfPlus1 & ~EnvValSeenOnceBit;
                        if (cachedWhnf != 0)
                        {
                            cur = new ExprId(cachedWhnf - 1);
                            env = -1;
                            lenv = -1;
                            if (_argTop == argBase) return;
                            continue;
                        }

                        if (_argTop == argBase)
                        {
                            cur = WhnfEnvSlot(slot);
                            env = -1;
                            lenv = -1;
                            return;
                        }

                        if (_a.Kind(ev.Value.Expr) is ExprKind.App or ExprKind.Proj or ExprKind.LetE)
                        {
                            cur = WhnfEnvSlot(slot);
                            env = -1;
                            lenv = -1;
                            continue;
                        }
                    }

                    // Keep ev.Value when it carries an environment so call-by-need WhnfPlus1
                    // sharing on outer slots is not discarded by a flattened MaterializedPlus1.
                    if (ev.MaterializedPlus1 != 0 && ev.Value.Env < 0)
                    {
                        cur = new ExprId(ev.MaterializedPlus1 - 1);
                        env = -1;
                        lenv = -1;
                    }
                    else
                    {
                        cur = ev.Value.Expr;
                        env = ev.Value.Env;
                        lenv = ev.Value.LEnv;
                    }
                    continue;
                }

                case ExprKind.LetE:
                {
                    Burn();
                    int start = _envValTop;
                    PushEnvVal(new Clos(_a.LetValue(cur), env, lenv));
                    env = PushEnvFrame(env, start, 1);
                    cur = _a.LetBody(cur);
                    continue;
                }

                case ExprKind.Lam:
                {
                    if (_argTop == argBase) return;

                    Burn();
                    int start = _envValTop;
                    int count = 0;
                    while (_argTop > argBase && _a.Kind(cur) == ExprKind.Lam)
                    {
                        PushEnvVal(_argStack[--_argTop]);
                        cur = _a.BindingBody(cur);
                        count++;
                    }
                    env = PushEnvFrame(env, start, count);
                    continue;
                }

                case ExprKind.Proj:
                {
                    if (TryProjClos(cur, env, lenv, cheapProj, out Clos fieldClos))
                    {
                        Burn();
                        // Route closed projected fields through Whnf so repeated brecOn/structure
                        // field evaluations populate and reuse _whnfCache. Applied fields are
                        // routed only when App/Proj/LetE (never Const, preserving accelerated Nat
                        // arithmetic); when the field is already cached and every pending argument
                        // unwraps to a closed term, cache the applied call in _whnfCache too.
                        if (delta && !cheapProj
                            && (fieldClos.Env < 0 || _a.LooseBVars(fieldClos.Expr) == 0)
                            && (fieldClos.LEnv < 0 || (_a.Flags(fieldClos.Expr) & ExprTraits.HasLevelParam) == 0))
                        {
                            if (_argTop == argBase)
                            {
                                cur = Whnf(fieldClos.Expr);
                                env = -1;
                                lenv = -1;
                                return;
                            }
                            if (_a.Kind(fieldClos.Expr) is ExprKind.App or ExprKind.Proj or ExprKind.LetE)
                            {
                                if (_whnfCache.ContainsKey(fieldClos.Expr.Value)
                                    && TryBuildBareApp(fieldClos.Expr, argBase, out ExprId applied)
                                    && applied != rootExpr)
                                {
                                    _argTop = argBase;
                                    cur = Whnf(applied);
                                    env = -1;
                                    lenv = -1;
                                    return;
                                }
                                cur = Whnf(fieldClos.Expr);
                                env = -1;
                                lenv = -1;
                                continue;
                            }
                        }
                        cur = fieldClos.Expr;
                        env = fieldClos.Env;
                        lenv = fieldClos.LEnv;
                        continue;
                    }
                    return;
                }

                case ExprKind.Const:
                {
                    NameId cname = _a.ConstName(cur);
                    int argCount = _argTop - argBase;

                    if (argCount > 0 && TryIotaClos(cur, lenv, cname, argBase, out Clos iotaNext))
                    {
                        Burn();
                        if (delta && !cheapProj && _argTop == argBase
                            && (iotaNext.Env < 0 || _a.LooseBVars(iotaNext.Expr) == 0)
                            && (iotaNext.LEnv < 0 || (_a.Flags(iotaNext.Expr) & ExprTraits.HasLevelParam) == 0)
                            && _a.Kind(iotaNext.Expr) is ExprKind.App or ExprKind.Proj or ExprKind.LetE)
                        {
                            cur = Whnf(iotaNext.Expr);
                            env = -1;
                            lenv = -1;
                            return;
                        }
                        cur = iotaNext.Expr;
                        env = iotaNext.Env;
                        lenv = iotaNext.LEnv;
                        continue;
                    }

                    if (argCount >= 5 && !_quotMk.IsAnonymous && (cname == _quotLift || cname == _quotInd)
                        && TryQuotClos(cname, argBase, out Clos quotNext))
                    {
                        Burn();
                        cur = quotNext.Expr;
                        env = quotNext.Env;
                        lenv = quotNext.LEnv;
                        continue;
                    }

                    if (delta)
                    {
                        if (_nat is not null && argCount is 1 or 2
                            && TryNatOpClos(cname, argCount, out ExprId computed))
                        {
                            _argTop = argBase;
                            cur = computed;
                            env = -1;
                            lenv = -1;
                            return;
                        }

                        ConstantInfo? c = FindConstant(cname);
                        if (c is not null && c.IsDeltaCandidate
                            && _a.ConstLevels(cur).Length == c.LevelParams.Length)
                        {
                            Burn();
                            UnfoldConstInMachine(c, cur, argBase, ref cur, ref env, ref lenv);
                            continue;
                        }
                    }

                    return;
                }

                default:
                    return;
            }
        }
    }

    private bool TryBuildBareApp(ExprId head, int argBase, out ExprId applied)
    {
        applied = default;
        int top = _argTop;
        for (int i = top - 1; i >= argBase; i--)
        {
            if (!TryUnwrapBareArg(_argStack[i], out _))
                return false;
        }
        ExprId res = head;
        for (int i = top - 1; i >= argBase; i--)
        {
            TryUnwrapBareArg(_argStack[i], out ExprId bareArg);
            res = _a.App(res, bareArg);
        }
        applied = res;
        return true;
    }

    private bool TryUnwrapBareArg(Clos a, out ExprId bareArg)
    {
        while (a.Env >= 0 && _a.Kind(a.Expr) == ExprKind.BVar)
        {
            uint bIdx = _a.BVarIndex(a.Expr);
            if (bIdx >= (uint)_envFrames[a.Env].TotalCount)
            {
                bareArg = default;
                return false;
            }
            ref readonly EnvVal aev = ref _envVals[LookupEnvSlot(a.Env, bIdx)];
            uint aWhnf = aev.WhnfPlus1 & ~EnvValSeenOnceBit;
            if (aWhnf != 0)
            {
                bareArg = new ExprId(aWhnf - 1);
                return true;
            }
            a = aev.Value;
        }
        if ((a.Env >= 0 && _a.LooseBVars(a.Expr) > 0)
            || (a.LEnv >= 0 && (_a.Flags(a.Expr) & ExprTraits.HasLevelParam) != 0))
        {
            bareArg = default;
            return false;
        }
        bareArg = a.Expr;
        return true;
    }

    private ExprId WhnfEnvSlot(int slotIdx)
    {
        uint cached = _envVals[slotIdx].WhnfPlus1 & ~EnvValSeenOnceBit;
        if (cached != 0) return new ExprId(cached - 1);

        ExprId res = WhnfFromClos(_envVals[slotIdx].Value);
        _envVals[slotIdx].WhnfPlus1 = checked(res.Value + 1);
        return res;
    }

    private bool TryExtractBareProjField(ExprId reduced, NameId structName, uint fieldIndex, out Clos fieldClos)
    {
        fieldClos = default;
        ExprId head = SpineHead(reduced, out int argCount);
        if (_a.Kind(head) != ExprKind.Const) return false;

        ConstructorMeta? meta = FindConstructor(_a.ConstName(head));
        if (meta is null || meta.InductiveName != structName
            || argCount != meta.NumParams + meta.NumFields || fieldIndex >= meta.NumFields)
            return false;

        int skip = argCount - 1 - (int)(meta.NumParams + fieldIndex);
        ExprId walk = reduced;
        for (int s = 0; s < skip; s++)
            walk = _a.AppFn(walk);
        fieldClos = new Clos(_a.AppArg(walk), -1, -1);
        return true;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryProjClos(ExprId projNode, int env, int lenv, bool cheapProj, out Clos fieldClos)
    {
        fieldClos = default;
        NameId structName = _a.ProjStruct(projNode);
        uint fieldIndex = _a.ProjIndex(projNode);

        ExprId innerCur = _a.ProjExpr(projNode);
        int innerEnv = env >= 0 && _a.LooseBVars(innerCur) == 0 ? -1 : env;
        int innerLEnv = lenv >= 0 && (_a.Flags(innerCur) & ExprTraits.HasLevelParam) == 0 ? -1 : lenv;

        // Bare arena term: hit _whnfCache in O(1); on a first full projection reduce directly on
        // the closure stack so sibling structure fields are never materialised; on a repeated
        // projection route through Whnf so shared instances populate _whnfCache.
        if (innerEnv < 0 && innerLEnv < 0)
        {
            if (cheapProj)
            {
                ExprId reduced = WhnfCore(innerCur, cheapProj: true);
                if (TryExpandStrLit(reduced, out ExprId asCtor))
                    reduced = Whnf(asCtor);
                return TryExtractBareProjField(reduced, structName, fieldIndex, out fieldClos);
            }

            if (_whnfCache.TryGetValue(innerCur.Value, out ExprId wHit))
            {
                WhnfCacheHits++;
                if (TryExpandStrLit(wHit, out ExprId asCtor))
                    wHit = Whnf(asCtor);
                return TryExtractBareProjField(wHit, structName, fieldIndex, out fieldClos);
            }

            if (!_projSeenOnce.Add(innerCur.Value))
            {
                ExprId reduced = Whnf(innerCur);
                if (TryExpandStrLit(reduced, out ExprId asCtor))
                    reduced = Whnf(asCtor);
                return TryExtractBareProjField(reduced, structName, fieldIndex, out fieldClos);
            }
        }

        // Full projection of a bound variable: reuse cached WHNF if already computed; run lazily
        // on the first projection without materialising sibling fields; populate call-by-need WHNF
        // on a second projection.
        if (!cheapProj && innerEnv >= 0 && _a.Kind(innerCur) == ExprKind.BVar)
        {
            uint idx = _a.BVarIndex(innerCur);
            if (idx < (uint)_envFrames[innerEnv].TotalCount)
            {
                int slot = LookupEnvSlot(innerEnv, idx);
                uint raw = _envVals[slot].WhnfPlus1;
                uint cached = raw & ~EnvValSeenOnceBit;
                if (cached != 0)
                {
                    ExprId reduced = new(cached - 1);
                    if (TryExpandStrLit(reduced, out ExprId asCtor))
                        reduced = Whnf(asCtor);
                    return TryExtractBareProjField(reduced, structName, fieldIndex, out fieldClos);
                }

                if (raw == 0)
                {
                    ref readonly EnvVal ev = ref _envVals[slot];
                    ExprId bareVal = default;
                    bool isBare = false;
                    if (ev.MaterializedPlus1 != 0 && ev.Value.Env < 0)
                    {
                        bareVal = new ExprId(ev.MaterializedPlus1 - 1);
                        isBare = true;
                    }
                    else if ((ev.Value.Env < 0 || _a.LooseBVars(ev.Value.Expr) == 0)
                        && (ev.Value.LEnv < 0 || (_a.Flags(ev.Value.Expr) & ExprTraits.HasLevelParam) == 0))
                    {
                        bareVal = ev.Value.Expr;
                        isBare = true;
                    }

                    if (isBare)
                    {
                        if (_whnfCache.TryGetValue(bareVal.Value, out ExprId wHit))
                        {
                            WhnfCacheHits++;
                            _envVals[slot].WhnfPlus1 = checked(wHit.Value + 1);
                            if (TryExpandStrLit(wHit, out ExprId asCtor))
                                wHit = Whnf(asCtor);
                            return TryExtractBareProjField(wHit, structName, fieldIndex, out fieldClos);
                        }
                        if (!_projSeenOnce.Add(bareVal.Value))
                        {
                            ExprId reduced = Whnf(bareVal);
                            _envVals[slot].WhnfPlus1 = checked(reduced.Value + 1);
                            if (TryExpandStrLit(reduced, out ExprId asCtor))
                                reduced = Whnf(asCtor);
                            return TryExtractBareProjField(reduced, structName, fieldIndex, out fieldClos);
                        }
                        _envVals[slot].WhnfPlus1 = EnvValSeenOnceBit;
                        innerCur = bareVal;
                        innerEnv = -1;
                        innerLEnv = -1;
                    }
                    else
                    {
                        _envVals[slot].WhnfPlus1 = EnvValSeenOnceBit;
                        innerCur = ev.Value.Expr;
                        innerEnv = ev.Value.Env;
                        innerLEnv = ev.Value.LEnv;
                    }
                }
                else
                {
                    ExprId reduced = WhnfEnvSlot(slot);
                    if (TryExpandStrLit(reduced, out ExprId asCtor))
                        reduced = Whnf(asCtor);
                    return TryExtractBareProjField(reduced, structName, fieldIndex, out fieldClos);
                }
            }
        }

        int innerArgBase = _argTop;
        try
        {
            ReduceClos(ref innerCur, ref innerEnv, ref innerLEnv, innerArgBase,
                delta: !cheapProj, cheapProj: cheapProj);
            if (_a.Kind(innerCur) == ExprKind.App)
                UnwindApp(innerCur, innerEnv, innerLEnv, out innerCur);

            int innerArgCount = _argTop - innerArgBase;
            if (innerArgCount == 0 && TryExpandStrLit(innerCur, out ExprId asConstructor))
            {
                ExprId expanded = Whnf(asConstructor);
                return TryExtractBareProjField(expanded, structName, fieldIndex, out fieldClos);
            }

            if (_a.Kind(innerCur) != ExprKind.Const) return false;

            ConstructorMeta? meta = FindConstructor(_a.ConstName(innerCur));
            if (meta is null || meta.InductiveName != structName
                || innerArgCount != meta.NumParams + meta.NumFields || fieldIndex >= meta.NumFields)
                return false;

            fieldClos = _argStack[_argTop - 1 - (int)(meta.NumParams + fieldIndex)];
            return true;
        }
        finally
        {
            _argTop = innerArgBase;
        }
    }

    /// <summary>
    /// True when <paramref name="minor"/> might reference any of the <paramref name="numRecs"/>
    /// induction-hypothesis binders placed immediately after <paramref name="numFields"/> field
    /// binders. Returns <c>false</c> only when <paramref name="minor"/> starts with at least
    /// <c>numFields + numRecs</c> lambdas whose remaining body (including nested binder domains
    /// and let types) has no free occurrence of bound variables <c>0 .. numRecs - 1</c>.
    /// </summary>
    private bool MinorUsesAnyIh(ExprId minor, int numFields, int numRecs)
    {
        ExprId m = minor;
        int total = numFields + numRecs;
        for (int k = 0; k < total; k++)
        {
            if (_a.Kind(m) != ExprKind.Lam) return true;
            m = _a.BindingBody(m);
        }
        return MentionsBVarRange(m, (uint)numRecs);
    }

    private bool MentionsBVarRange(ExprId root, uint count)
    {
        if (_a.LooseBVars(root) == 0) return false;
        _bvarScanStack.Clear();
        _bvarScanVisited.Clear();
        _bvarScanStack.Push((root, 0));
        while (_bvarScanStack.Count > 0)
        {
            (ExprId e, uint d) = _bvarScanStack.Pop();
            if (_a.LooseBVars(e) <= d) continue;
            if (!_bvarScanVisited.Add((e.Value, d))) continue;

            switch (_a.Kind(e))
            {
                case ExprKind.BVar:
                {
                    uint idx = _a.BVarIndex(e);
                    if (idx >= d && idx - d < count) return true;
                    break;
                }
                case ExprKind.App:
                    _bvarScanStack.Push((_a.AppFn(e), d));
                    _bvarScanStack.Push((_a.AppArg(e), d));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    _bvarScanStack.Push((_a.BindingDomain(e), d));
                    _bvarScanStack.Push((_a.BindingBody(e), d + 1));
                    break;
                case ExprKind.LetE:
                    _bvarScanStack.Push((_a.LetType(e), d));
                    _bvarScanStack.Push((_a.LetValue(e), d));
                    _bvarScanStack.Push((_a.LetBody(e), d + 1));
                    break;
                case ExprKind.Proj:
                    _bvarScanStack.Push((_a.ProjExpr(e), d));
                    break;
            }
        }
        return false;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryIotaClos(ExprId recHead, int recLEnv, NameId cname, int argBase, out Clos next)
    {
        next = default;
        RecursorMeta? rec = FindRecursor(cname);
        if (rec is null) return false;

        int outerArgTop = _argTop;
        int argCount = outerArgTop - argBase;
        if ((LeanProfile.Renovated && rec.RuleRightHandSides.Length == 0) || argCount < rec.Arity) return false;

        if (FindConstant(rec.Name) is not { } recInfo
            || _a.ConstLevels(recHead).Length != recInfo.LevelParams.Length)
            return false;

        if (rec.ConstantMinorArity != 0)
        {
            Clos minor = _argStack[outerArgTop - rec.MajorPosition];
            if (rec.TryConstantMinor(_a, minor.Expr, out ExprId body))
            {
                _argTop = outerArgTop - rec.Arity;
                next = new Clos(body, -1, minor.LEnv);
                return true;
            }
        }

        Clos majorClos = _argStack[outerArgTop - 1 - rec.MajorPosition];
        if (rec.IsK)
        {
            ExprId majorId = Materialize(majorClos);
            if (TryCanonicalConstructor(rec, majorId, out ExprId canonical))
                majorClos = new Clos(canonical, -1, -1);
        }
        bool written = false;
        if (rec.WrittenProof != ProofMajor.Never)
        {
            ExprId proof = Materialize(majorClos);
            written = IsWrittenProof(rec, proof);
            if (written) majorClos = new Clos(HeadBeta(proof), -1, -1);
        }

        int majorArgBase = _argTop;
        int savedScratchTop = _iotaScratchTop;
        bool committed = false;
        try
        {
            ExprId majorCur = majorClos.Expr;
            int majorEnv = majorClos.Env >= 0 && _a.LooseBVars(majorCur) == 0 ? -1 : majorClos.Env;
            int majorLEnv = majorClos.LEnv >= 0 && (_a.Flags(majorCur) & ExprTraits.HasLevelParam) == 0 ? -1 : majorClos.LEnv;

            // Route bare arena terms and bound-variable thunks through Whnf / WhnfEnvSlot so
            // _whnfCache and call-by-need slots are both read and populated.
            if (majorEnv < 0 && majorLEnv < 0)
            {
                if (!written) majorCur = Whnf(majorCur);
            }
            else if (majorEnv >= 0 && _a.Kind(majorCur) == ExprKind.BVar
                     && _a.BVarIndex(majorCur) < (uint)_envFrames[majorEnv].TotalCount)
            {
                majorCur = WhnfEnvSlot(LookupEnvSlot(majorEnv, _a.BVarIndex(majorCur)));
                majorEnv = -1;
                majorLEnv = -1;
            }
            else
            {
                ReduceClos(ref majorCur, ref majorEnv, ref majorLEnv, majorArgBase,
                    delta: true, cheapProj: false);
            }
            if (_a.Kind(majorCur) == ExprKind.App)
                UnwindApp(majorCur, majorEnv, majorLEnv, out majorCur);

            int majorArgCount = _argTop - majorArgBase;

            if (majorArgCount == 0 && _a.Kind(majorCur) == ExprKind.Lit)
            {
                if (TryExpandNatLit(majorCur, out ExprId expandedNat))
                {
                    UnwindBareApp(expandedNat, out majorCur);
                    majorEnv = -1;
                    majorLEnv = -1;
                    majorArgCount = _argTop - majorArgBase;
                }
                else if (TryExpandStrLit(majorCur, out ExprId expandedStr))
                {
                    majorCur = Whnf(expandedStr);
                    majorEnv = -1;
                    majorLEnv = -1;
                    if (_a.Kind(majorCur) == ExprKind.App)
                        UnwindBareApp(majorCur, out majorCur);
                    majorArgCount = _argTop - majorArgBase;
                }
            }
            else if (!(_a.Kind(majorCur) == ExprKind.Const && FindConstructor(_a.ConstName(majorCur)) is not null))
            {
                ExprId majorId = MaterializeApp(new Clos(majorCur, majorEnv, majorLEnv), majorArgBase);
                if (TryEtaExpandStructure(rec, majorId, out ExprId reassembled))
                {
                    _argTop = majorArgBase;
                    UnwindBareApp(reassembled, out majorCur);
                    majorEnv = -1;
                    majorLEnv = -1;
                    majorArgCount = _argTop - majorArgBase;
                }
            }

            if (_a.Kind(majorCur) != ExprKind.Const) return false;

            ConstructorMeta? ctor = FindConstructor(_a.ConstName(majorCur));
            if (ctor is null || ctor.InductiveName != rec.InductiveName) return false;
            if (majorArgCount != ctor.NumParams + ctor.NumFields) return false;

            MutualRecursorCase? mutualCase = null;
            if (rec.MutualCases is { } mutualCases && !mutualCases.TryGetValue(ctor.Name.Value, out mutualCase))
                return false;

            int numFields = (int)ctor.NumFields;
            int[] recursiveFields = mutualCase is null ? rec.RecursiveFields[ctor.Cidx] : mutualCase.FieldIndices;
            int totalScratch = numFields + recursiveFields.Length;

            int scratchStart = _iotaScratchTop;
            if (checked(scratchStart + totalScratch) > _iotaScratch.Length)
                LargePages.Resize(ref _iotaScratch, Math.Max(scratchStart + totalScratch, checked(_iotaScratch.Length * 2)));
            _iotaScratchTop = scratchStart + totalScratch;

            for (int f = 0; f < numFields; f++)
                _iotaScratch[scratchStart + f] = _argStack[_argTop - 1 - ((int)ctor.NumParams + f)];

            int minorOffset = mutualCase is null ? (int)ctor.Cidx : (int)mutualCase.MinorIndex;
            int minorIndex = (int)(rec.NumParams + rec.NumMotives) + minorOffset;
            next = _argStack[outerArgTop - 1 - minorIndex];

            if (recursiveFields.Length > 0)
            {
                bool needsIhs = MinorUsesAnyIh(next.Expr, numFields, recursiveFields.Length);
                int prefix = (int)(rec.NumParams + rec.NumMotives + rec.NumMinors);
                ExprId headId = default;
                ExprId recPrefix = default;
                if (needsIhs)
                {
                    headId = Materialize(new Clos(recHead, -1, recLEnv));
                    recPrefix = headId;
                    for (int p = 0; p < prefix; p++)
                        recPrefix = _a.App(recPrefix, Materialize(_argStack[outerArgTop - 1 - p]));
                }

                for (int r = 0; r < recursiveFields.Length; r++)
                {
                    int fi = recursiveFields[r];
                    ExprId field = Materialize(_iotaScratch[scratchStart + fi]);
                    (List<Binder> ys, ExprId body) = OpenTelescope(InferOnly(field));
                    using Spine indArgs = SpineOf(Whnf(body));
                    ExprId indHead = indArgs.Head;

                    NameId targetRecursor = mutualCase is null ? rec.Name : mutualCase.TargetRecursors[r];
                    RecursorMeta? target = FindRecursor(targetRecursor);
                    if (target is null
                        || _a.Kind(indHead) != ExprKind.Const
                        || _a.ConstName(indHead) != target.InductiveName)
                        return false;

                    int targetTypeParameters = (int)target.MajorTypeParameterCount;
                    if (indArgs.Count < targetTypeParameters) return false;

                    if (!needsIhs)
                    {
                        // Minor peels all numFields + recursiveFields.Length lambdas on the next
                        // ReduceClos step and never references any IH binder; skip building
                        // recPrefix and the recursive call while keeping the field-type check above.
                        _iotaScratch[scratchStart + numFields + r] = new Clos(recHead, -1, -1);
                        continue;
                    }

                    ExprId applied = Apply(field, FVarsOf(ys));
                    ExprId callHead;
                    if (targetRecursor == rec.Name)
                    {
                        callHead = recPrefix;
                    }
                    else
                    {
                        callHead = _a.Const(targetRecursor, _a.ConstLevels(headId));
                        for (int p = 0; p < prefix; p++)
                            callHead = _a.App(callHead, Materialize(_argStack[outerArgTop - 1 - p]));
                    }

                    ExprId call = Apply(
                        Apply(callHead, in indArgs, targetTypeParameters, indArgs.Count - targetTypeParameters),
                        [applied]);
                    _iotaScratch[scratchStart + numFields + r] = new Clos(MkLambda(ys, call), -1, -1);
                }
            }

            // Commit: drop major's args and the consumed recursor args, keeping any trailing args,
            // then push IHs and fields in reverse so field 0 sits at the top of the argument stack.
            _argTop = outerArgTop - rec.Arity;
            for (int r = recursiveFields.Length - 1; r >= 0; r--)
                PushArg(_iotaScratch[scratchStart + numFields + r]);
            for (int f = numFields - 1; f >= 0; f--)
                PushArg(_iotaScratch[scratchStart + f]);

            committed = true;
            return true;
        }
        finally
        {
            _iotaScratchTop = savedScratchTop;
            if (!committed)
                _argTop = outerArgTop;
        }
    }

    private void UnwindApp(ExprId e, int env, int lenv, out ExprId head)
    {
        while (_a.Kind(e) == ExprKind.App)
        {
            PushArg(new Clos(_a.AppArg(e), env, lenv));
            e = _a.AppFn(e);
        }
        head = e;
    }

    private void UnwindBareApp(ExprId e, out ExprId head) => UnwindApp(e, -1, -1, out head);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryQuotClos(NameId cname, int argBase, out Clos next)
    {
        next = default;
        int majorPos = cname == _quotLift ? 5 : 4;
        int outerArgTop = _argTop;
        if (outerArgTop - argBase < majorPos + 1) return false;

        Clos majorClos = _argStack[outerArgTop - 1 - majorPos];
        int majorArgBase = _argTop;
        bool committed = false;
        try
        {
            ExprId majorCur = majorClos.Expr;
            int majorEnv = majorClos.Env >= 0 && _a.LooseBVars(majorCur) == 0 ? -1 : majorClos.Env;
            int majorLEnv = majorClos.LEnv >= 0 && (_a.Flags(majorCur) & ExprTraits.HasLevelParam) == 0 ? -1 : majorClos.LEnv;

            if (majorEnv < 0 && majorLEnv < 0)
            {
                majorCur = Whnf(majorCur);
            }
            else if (majorEnv >= 0 && _a.Kind(majorCur) == ExprKind.BVar
                     && _a.BVarIndex(majorCur) < (uint)_envFrames[majorEnv].TotalCount)
            {
                majorCur = WhnfEnvSlot(LookupEnvSlot(majorEnv, _a.BVarIndex(majorCur)));
                majorEnv = -1;
                majorLEnv = -1;
            }
            else
            {
                ReduceClos(ref majorCur, ref majorEnv, ref majorLEnv, majorArgBase,
                    delta: true, cheapProj: false);
            }
            if (_a.Kind(majorCur) == ExprKind.App)
                UnwindApp(majorCur, majorEnv, majorLEnv, out majorCur);

            if (_a.Kind(majorCur) != ExprKind.Const || _a.ConstName(majorCur) != _quotMk) return false;
            if (_argTop - majorArgBase != 3) return false;

            Clos aClos = _argStack[_argTop - 1 - 2];
            Clos funClos = _argStack[outerArgTop - 1 - 3];

            _argTop = outerArgTop - (majorPos + 1);
            PushArg(aClos);
            next = funClos;
            committed = true;
            return true;
        }
        finally
        {
            if (!committed)
                _argTop = outerArgTop;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryNatOpClos(NameId cname, int argCount, out ExprId result)
    {
        result = default;
        int outerArgTop = _argTop;

        if (argCount == 1)
        {
            if (cname != _nat!.Succ) return false;
            ExprId arg = WhnfFromClos(_argStack[outerArgTop - 1]);
            if (!TryNatValue(arg, out BigInteger n)) return false;
            result = _a.NatLit(SizedNat(n + 1));
            return true;
        }

        if (!IsAcceleratedNatOp(cname)) return false;
        ExprId xVal = WhnfFromClos(_argStack[outerArgTop - 1]);
        if (!TryNatValue(xVal, out BigInteger x)) return false;
        ExprId yVal = WhnfFromClos(_argStack[outerArgTop - 2]);
        if (!TryNatValue(yVal, out BigInteger y)) return false;

        result = ComputeNatOp(cname, x, y);
        return true;
    }

    /// <summary>
    /// Full WHNF of a closure, routing bare arena terms through <see cref="Whnf(ExprId)"/> so
    /// numeral chains keep using <see cref="_whnfCache"/> and small stack frames.
    /// </summary>
    private ExprId WhnfFromClos(Clos clos)
    {
        ExprId cur = clos.Expr;
        int env = clos.Env >= 0 && _a.LooseBVars(cur) == 0 ? -1 : clos.Env;
        int lenv = clos.LEnv >= 0 && (_a.Flags(cur) & ExprTraits.HasLevelParam) == 0 ? -1 : clos.LEnv;

        if (env < 0 && lenv < 0) return Whnf(cur);
        if (env >= 0 && _a.Kind(cur) == ExprKind.BVar
            && _a.BVarIndex(cur) < (uint)_envFrames[env].TotalCount)
            return WhnfEnvSlot(LookupEnvSlot(env, _a.BVarIndex(cur)));

        int argBase = _argTop;
        int savedEnvFrameTop = _envFrameTop;
        int savedEnvValTop = _envValTop;
        int savedLEnvTop = _lEnvTop;
        int savedLArgTop = _lArgTop;
        try
        {
            ReduceClos(ref cur, ref env, ref lenv, argBase, delta: true, cheapProj: false);
            return MaterializeApp(new Clos(cur, env, lenv), argBase);
        }
        finally
        {
            _argTop = argBase;
            _envFrameTop = savedEnvFrameTop;
            _envValTop = savedEnvValTop;
            _lEnvTop = savedLEnvTop;
            _lArgTop = savedLArgTop;
        }
    }

    private ExprId MaterializeApp(Clos head, int argBase)
    {
        ExprId res = Materialize(head);
        for (int i = _argTop - 1; i >= argBase; i--)
            res = _a.App(res, Materialize(_argStack[i]));
        return res;
    }

    private ExprId Materialize(Clos clos)
    {
        ExprId e = clos.Expr;
        int env = clos.Env;
        int lenv = clos.LEnv;

        if (env >= 0 && _a.LooseBVars(e) == 0) env = -1;
        if (lenv >= 0 && (_a.Flags(e) & ExprTraits.HasLevelParam) == 0) lenv = -1;
        if (env < 0 && lenv < 0) return e;

        if (env < 0)
        {
            ref readonly LevelEnvEntry le = ref _lEnvs[lenv];
            return InstantiateLevelsIn(e, le.Params, _lArgs.AsSpan(le.ArgsStart, le.ArgsCount));
        }

        int total = _envFrames[env].TotalCount;
        if (_a.Kind(e) == ExprKind.BVar)
        {
            uint idx = _a.BVarIndex(e);
            if (idx >= (uint)total) return _a.BVar(idx - (uint)total);
            return MaterializeEnvSlot(LookupEnvSlot(env, idx));
        }

        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
        {
            if (_earlyDeadline != long.MaxValue)
                throw EarlyComparisonAbandoned.Instance;
            throw new BudgetExceededException(
                "The type checker ran out of stack space: the recursion is too deep for this thread.");
        }

        return Subst.TraverseMap(
            _a,
            e,
            new ClosureMaterializer(this, env, total, lenv),
            memoizeImmediately: total > 1);
    }

    private ExprId MaterializeEnvSlot(int slotIdx)
    {
        uint cached = _envVals[slotIdx].MaterializedPlus1;
        if (cached != 0) return new ExprId(cached - 1);

        ExprId res = Materialize(_envVals[slotIdx].Value);
        _envVals[slotIdx].MaterializedPlus1 = checked(res.Value + 1);
        return res;
    }

    private readonly struct ClosureMaterializer(TypeChecker owner, int env, int envTotal, int lenv)
        : Subst.INodeMap
    {
        public bool Skip(ExprArena a, ExprId e, in Node node, int depth)
            => node.LooseBVars <= (uint)depth
               && (lenv < 0 || (node.Flags & ExprTraits.HasLevelParam) == 0);

        public bool TryMapLeaf(ExprArena a, ExprId e, in Node node, int depth, out ExprId result)
        {
            switch (node.Tag)
            {
                case ExprKind.BVar:
                {
                    uint idx = node.A;
                    if (idx < (uint)depth)
                    {
                        result = e;
                    }
                    else if (idx - (uint)depth < (uint)envTotal)
                    {
                        ExprId val = owner.MaterializeEnvSlot(owner.LookupEnvSlot(env, idx - (uint)depth));
                        result = depth > 0 && a.LooseBVars(val) > 0 ? Subst.Lift(a, val, depth) : val;
                    }
                    else
                    {
                        result = a.BVar(idx - (uint)envTotal);
                    }
                    return true;
                }

                case ExprKind.Sort when lenv >= 0:
                {
                    LevelId orig = new((int)node.A);
                    LevelId mapped = owner.EvalLevel(orig, lenv);
                    result = mapped == orig ? e : a.Sort(mapped);
                    return true;
                }

                case ExprKind.Const when lenv >= 0:
                {
                    ReadOnlySpan<LevelId> us = a.ConstLevels(e);
                    Inline16<LevelId> mappedFrame = default;
                    Span<LevelId> mapped = us.Length <= 16 ? mappedFrame[..us.Length] : new LevelId[us.Length];
                    bool changed = false;
                    for (int i = 0; i < us.Length; i++)
                    {
                        LevelId m = owner.EvalLevel(us[i], lenv);
                        mapped[i] = m;
                        if (m != us[i]) changed = true;
                    }
                    result = changed ? a.Const(new NameId((int)node.A), mapped) : e;
                    return true;
                }

                default:
                    result = default;
                    return false;
            }
        }
    }
}
