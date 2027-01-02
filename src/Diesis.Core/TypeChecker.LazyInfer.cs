// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

internal sealed partial class TypeChecker
{
    private readonly struct MatchFrame(ExprId a, ExprId b, int depth, byte mode)
    {
        public readonly ExprId A = a;
        public readonly ExprId B = b;
        public readonly int Depth = depth;
        // 0: A under sub1, B under sub2
        // 1: A bare,       B under sub2
        // 2: A under sub1, B bare
        public readonly byte Mode = mode;
    }

    private const int LazyInferRetainedSlots = 4_096;
    private const int MatchMemoVisitThreshold = 256;

    private MatchFrame[] _matchStack = new MatchFrame[64];
    private HashSet<(uint, uint, int, byte)>? _matchSeen;

    // Reusable flat buffer for extended argument slices during bidirectional Lam checking,
    // indexed by saved top so nested checks compose without heap allocation.
    private ExprId[] _bidirArgBuf = new ExprId[64];
    private int _bidirArgTop;

    /// <summary>
    /// Terms whose full well-typedness has already been verified in the current declaration/run
    /// by bidirectional closure checking (<see cref="TryCheckConstAppAgainstDomain"/> or
    /// <see cref="TryCheckLamAgainstDomain"/>) without materialising their return type. A later
    /// check of the same term can therefore compute its type via <see cref="InferOnly(ExprId)"/>
    /// and cache it in <see cref="_inferCache"/> without re-checking its subterms. Cleared before
    /// every rollback (<see cref="DiscardAllTermCaches"/>).
    /// </summary>
    private HashSet<uint> _verifiedTerms = [];

    /// <summary>
    /// Lazy use count per polymorphic constant head in the current run. Instances seen fewer than
    /// <see cref="PolyCacheThreshold"/> times stay lazy on the level environment stack; hotter
    /// constants populate <see cref="_constTypeCache"/> or <see cref="_scratchConstTypes"/>.
    /// </summary>
    private Dictionary<uint, byte> _constTypeHits = [];

    private void TrimLazyInferState()
    {
        if (_matchStack.Length > LazyInferRetainedSlots)
            _matchStack = new MatchFrame[LazyInferRetainedSlots];
        if (_matchSeen is { Count: > 0 } || (_matchSeen is not null && _matchSeen.EnsureCapacity(0) > LazyInferRetainedSlots))
            _matchSeen = null;
        if (_bidirArgTop == 0 && _bidirArgBuf.Length > LazyInferRetainedSlots)
            _bidirArgBuf = new ExprId[LazyInferRetainedSlots];
        EmptySet(ref _verifiedTerms);
        EmptyCache(ref _constTypeHits);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool ShouldStayLazyForConstType(ExprId head)
    {
        int threshold = PolyCacheThreshold;
        if (threshold <= 0) return false;
        if (threshold >= 255) return true;
        ref byte hits = ref CollectionsMarshal.GetValueRefOrAddDefault(_constTypeHits, head.Value, out _);
        if (hits >= threshold) return false;
        hits++;
        return true;
    }

    /// <summary>
    /// Materialises <paramref name="e"/> under reversed bound-variable arguments
    /// <paramref name="args"/> (outermost first, matching <see cref="Spine"/> order) and delayed
    /// universe substitution <paramref name="lenv"/> in a single fused traversal.
    /// </summary>
    /// <remarks>
    /// Arguments in <paramref name="args"/> originated in the caller and are never substituted by
    /// <paramref name="lenv"/>, preventing universe-parameter capture when caller and callee share
    /// parameter names.
    /// </remarks>
    private ExprId MaterializeAppType(ExprId e, ReadOnlySpan<ExprId> args, int lenv)
    {
        if (args.Length > 0 && _a.LooseBVars(e) == 0) args = default;
        if (lenv >= 0 && (_a.Flags(e) & ExprTraits.HasLevelParam) == 0) lenv = -1;
        if (args.IsEmpty && lenv < 0) return e;

        if (args.IsEmpty)
        {
            ref readonly LevelEnvEntry le = ref _lEnvs[lenv];
            return InstantiateLevelsIn(e, le.Params, _lArgs.AsSpan(le.ArgsStart, le.ArgsCount));
        }

        if (_a.Kind(e) == ExprKind.BVar && MaxTraverseStepsPerDeclaration == NoLimit)
        {
            uint idx = _a.BVarIndex(e);
            return idx < (uint)args.Length
                ? args[args.Length - 1 - (int)idx]
                : _a.BVar(idx - (uint)args.Length);
        }

        return Subst.TraverseMap(
            _a,
            e,
            new AppTypeMaterializer(this, args, lenv),
            memoizeImmediately: args.Length > 1);
    }

    private readonly ref struct AppTypeMaterializer(TypeChecker owner, ReadOnlySpan<ExprId> args, int lenv)
        : Subst.INodeMap
    {
        private readonly ReadOnlySpan<ExprId> _args = args;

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
                    else if (idx - (uint)depth < (uint)_args.Length)
                    {
                        ExprId val = _args[_args.Length - 1 - (int)(idx - (uint)depth)];
                        result = depth > 0 && a.LooseBVars(val) > 0 ? Subst.Lift(a, val, depth) : val;
                    }
                    else
                    {
                        result = a.BVar(idx - (uint)_args.Length);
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

    /// <summary>
    /// Returns true only when <paramref name="actual"/> is provably the exact same arena
    /// <see cref="ExprId"/> that <see cref="MaterializeAppType"/> would produce for
    /// <paramref name="pattern"/> under <paramref name="args"/> and <paramref name="lenv"/>.
    /// </summary>
    private bool MatchesUnderSubst(ExprId actual, ExprId pattern, ReadOnlySpan<ExprId> args, int lenv)
    {
        if (args.Length > 0 && _a.LooseBVars(pattern) == 0) args = default;
        if (lenv >= 0 && (_a.Flags(pattern) & ExprTraits.HasLevelParam) == 0) lenv = -1;
        if (args.IsEmpty && lenv < 0) return actual == pattern;

        if (_a.Kind(pattern) == ExprKind.BVar)
        {
            uint idx = _a.BVarIndex(pattern);
            if (idx < (uint)args.Length)
                return actual == args[args.Length - 1 - (int)idx];
            return _a.Kind(actual) == ExprKind.BVar && _a.BVarIndex(actual) == idx - (uint)args.Length;
        }

        return ClosuresEqual(actual, default, -1, pattern, args, lenv, initialMode: 1);
    }

    /// <summary>
    /// Returns true only when <c>MaterializeAppType(e1, args1, lenv1)</c> and
    /// <c>MaterializeAppType(e2, args2, lenv2)</c> are provably the exact same arena
    /// <see cref="ExprId"/>. Never allocates arena nodes, never recurses on the call stack, and
    /// activates a DAG memo after 256 visits so shared terms stay O(|DAG|) with no arbitrary limit.
    /// </summary>
    private bool ClosuresEqual(
        ExprId e1, ReadOnlySpan<ExprId> args1, int lenv1,
        ExprId e2, ReadOnlySpan<ExprId> args2, int lenv2,
        byte initialMode = 0)
    {
        if (initialMode == 0)
        {
            bool inert1 = (args1.IsEmpty || _a.LooseBVars(e1) == 0)
                          && (lenv1 < 0 || (_a.Flags(e1) & ExprTraits.HasLevelParam) == 0);
            bool inert2 = (args2.IsEmpty || _a.LooseBVars(e2) == 0)
                          && (lenv2 < 0 || (_a.Flags(e2) & ExprTraits.HasLevelParam) == 0);
            if (inert1 && inert2) return e1 == e2;
            if (inert1) initialMode = 1;
            else if (inert2) initialMode = 2;
        }

        int top = 0;
        int visits = 0;
        HashSet<(uint, uint, int, byte)>? seen = null;
        try
        {
            PushMatchFrame(ref top, new MatchFrame(e1, e2, 0, initialMode));

            while (top > 0)
            {
                MatchFrame frame = _matchStack[--top];
                ExprId x1 = frame.A;
                ExprId x2 = frame.B;
                int depth = frame.Depth;
                byte mode = frame.Mode;

                ref readonly Node n1 = ref _a[x1];
                ref readonly Node n2 = ref _a[x2];

                bool inert1 = mode == 1
                    || (n1.LooseBVars <= (uint)depth
                        && (lenv1 < 0 || (n1.Flags & ExprTraits.HasLevelParam) == 0));
                bool inert2 = mode == 2
                    || (n2.LooseBVars <= (uint)depth
                        && (lenv2 < 0 || (n2.Flags & ExprTraits.HasLevelParam) == 0));

                if (inert1 && inert2)
                {
                    if (x1 != x2) return false;
                    continue;
                }

                if (inert1) mode = 1;
                else if (inert2) mode = 2;

                if (mode != 1 && n1.Tag == ExprKind.BVar)
                {
                    uint idx = n1.A;
                    if (idx >= (uint)depth)
                    {
                        uint rel = idx - (uint)depth;
                        if (rel < (uint)args1.Length)
                        {
                            ExprId val = args1[args1.Length - 1 - (int)rel];
                            if (depth > 0 && _a.LooseBVars(val) > 0) return false;
                            if (mode == 2)
                            {
                                if (val != x2) return false;
                                continue;
                            }
                            PushMatchFrame(ref top, new MatchFrame(val, x2, depth, 1));
                            continue;
                        }

                        uint shifted1 = idx - (uint)args1.Length;
                        if (mode == 2)
                        {
                            if (n2.Tag != ExprKind.BVar || n2.A != shifted1) return false;
                            continue;
                        }
                        if (n2.Tag != ExprKind.BVar) return false;
                        uint idx2 = n2.A;
                        if (idx2 < (uint)depth)
                        {
                            if (idx2 != shifted1) return false;
                            continue;
                        }
                        uint rel2 = idx2 - (uint)depth;
                        if (rel2 < (uint)args2.Length)
                        {
                            ExprId val2 = args2[args2.Length - 1 - (int)rel2];
                            if (depth > 0 && _a.LooseBVars(val2) > 0) return false;
                            ref readonly Node nv2 = ref _a[val2];
                            if (nv2.Tag != ExprKind.BVar || nv2.A != shifted1) return false;
                            continue;
                        }
                        if (idx2 - (uint)args2.Length != shifted1) return false;
                        continue;
                    }
                }

                if (mode != 2 && n2.Tag == ExprKind.BVar)
                {
                    uint idx = n2.A;
                    if (idx >= (uint)depth)
                    {
                        uint rel = idx - (uint)depth;
                        if (rel < (uint)args2.Length)
                        {
                            ExprId val = args2[args2.Length - 1 - (int)rel];
                            if (depth > 0 && _a.LooseBVars(val) > 0) return false;
                            if (mode == 1)
                            {
                                if (x1 != val) return false;
                                continue;
                            }
                            PushMatchFrame(ref top, new MatchFrame(x1, val, depth, 2));
                            continue;
                        }

                        uint shifted2 = idx - (uint)args2.Length;
                        if (n1.Tag != ExprKind.BVar || n1.A != shifted2) return false;
                        continue;
                    }
                }

                if (visits++ >= MatchMemoVisitThreshold)
                {
                    seen ??= _matchSeen ??= [];
                    if (!seen.Add((x1.Value, x2.Value, depth, mode)))
                        continue;
                }

                ExprKind k1 = n1.Tag;
                if (k1 != n2.Tag) return false;

                switch (k1)
                {
                    case ExprKind.Sort:
                    {
                        LevelId l1 = mode != 1 ? EvalLevel(new LevelId((int)n1.A), lenv1) : new LevelId((int)n1.A);
                        LevelId l2 = mode != 2 ? EvalLevel(new LevelId((int)n2.A), lenv2) : new LevelId((int)n2.A);
                        if (l1 != l2) return false;
                        break;
                    }

                    case ExprKind.Const:
                    {
                        if (n1.A != n2.A) return false;
                        ReadOnlySpan<LevelId> us1 = _a.ConstLevels(x1);
                        ReadOnlySpan<LevelId> us2 = _a.ConstLevels(x2);
                        if (us1.Length != us2.Length) return false;
                        for (int j = 0; j < us1.Length; j++)
                        {
                            LevelId l1 = mode != 1 ? EvalLevel(us1[j], lenv1) : us1[j];
                            LevelId l2 = mode != 2 ? EvalLevel(us2[j], lenv2) : us2[j];
                            if (l1 != l2) return false;
                        }
                        break;
                    }

                    case ExprKind.App:
                    {
                        // O(1) head-mismatch rejection before pushing any argument frames.
                        ExprId h1 = new(n1.C);
                        ExprId h2 = new(n2.C);
                        ref readonly Node nh1 = ref _a[h1];
                        ref readonly Node nh2 = ref _a[h2];
                        if (nh1.Tag != ExprKind.BVar && nh2.Tag != ExprKind.BVar)
                        {
                            if (nh1.Tag != nh2.Tag) return false;
                            if (nh1.Tag == ExprKind.Const && nh1.A != nh2.A) return false;
                            if (nh1.Tag == ExprKind.FVar && h1 != h2) return false;
                        }

                        // Walk the left application spine in registers without pushing AppFn frames.
                        ExprId f1 = x1;
                        ExprId f2 = x2;
                        while (true)
                        {
                            ref readonly Node nf1 = ref _a[f1];
                            ref readonly Node nf2 = ref _a[f2];
                            if (nf1.Tag != ExprKind.App || nf2.Tag != ExprKind.App) break;
                            ExprId a1 = new(nf1.B);
                            ExprId a2 = new(nf2.B);
                            if (a1 != a2)
                            {
                                PushMatchFrame(ref top, new MatchFrame(a1, a2, depth, mode));
                            }
                            else
                            {
                                ref readonly Node na = ref _a[a1];
                                if (na.LooseBVars > (uint)depth || (na.Flags & ExprTraits.HasLevelParam) != 0)
                                    PushMatchFrame(ref top, new MatchFrame(a1, a2, depth, mode));
                            }
                            f1 = new(nf1.A);
                            f2 = new(nf2.A);
                        }

                        PushMatchFrame(ref top, new MatchFrame(f1, f2, depth, mode));
                        break;
                    }

                    case ExprKind.Lam:
                    case ExprKind.ForallE:
                        // ExprArena hash-consing includes BinderInfo (not BinderName) in identity.
                        if (n1.Binder != n2.Binder) return false;
                        PushMatchFrame(ref top, new MatchFrame(new ExprId(n1.B), new ExprId(n2.B), depth + 1, mode));
                        PushMatchFrame(ref top, new MatchFrame(new ExprId(n1.A), new ExprId(n2.A), depth, mode));
                        break;

                    case ExprKind.LetE:
                        PushMatchFrame(ref top, new MatchFrame(new ExprId(n1.C), new ExprId(n2.C), depth + 1, mode));
                        PushMatchFrame(ref top, new MatchFrame(new ExprId(n1.B), new ExprId(n2.B), depth, mode));
                        PushMatchFrame(ref top, new MatchFrame(new ExprId(n1.A), new ExprId(n2.A), depth, mode));
                        break;

                    case ExprKind.Proj:
                        if (n1.A != n2.A || n1.B != n2.B)
                            return false;
                        PushMatchFrame(ref top, new MatchFrame(new ExprId(n1.C), new ExprId(n2.C), depth, mode));
                        break;

                    default:
                        if (x1 != x2) return false;
                        break;
                }
            }

            return true;
        }
        finally
        {
            if (seen is not null)
            {
                if (seen.Count > LazyInferRetainedSlots) _matchSeen = null;
                else seen.Clear();
            }
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void PushMatchFrame(ref int top, MatchFrame frame)
    {
        if (top == _matchStack.Length)
            LargePages.Resize(ref _matchStack, checked(top * 2));
        _matchStack[top++] = frame;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void PushBidirArg(ExprId e)
    {
        int top = _bidirArgTop;
        if (top == _bidirArgBuf.Length)
            LargePages.Resize(ref _bidirArgBuf, checked(top * 2));
        _bidirArgBuf[top] = e;
        _bidirArgTop = top + 1;
    }

    /// <summary>
    /// Checks <paramref name="term"/> against a bare expected type <paramref name="expectedType"/>
    /// (for declaration values and <c>let</c> bindings), avoiding binder re-abstraction and
    /// return-type materialisation when the shapes align.
    /// </summary>
    private void CheckTermAgainstBareType(ExprId term, ExprId expectedType, string mismatchMessage)
    {
        if (_inferCache.TryGetValue(term.Value, out ExprId cached))
        {
            InferCacheHits++;
            if (cached != expectedType && !IsDefEq(cached, expectedType))
                throw new TypeCheckException(mismatchMessage, _a, expectedType, cached);
            return;
        }

        if (TryKeptType(term, out cached))
        {
            if (cached != expectedType && !IsDefEq(cached, expectedType))
                throw new TypeCheckException(mismatchMessage, _a, expectedType, cached);
            return;
        }

        ExprKind k = _a.Kind(term);
        if (k == ExprKind.Lam && _a.Kind(expectedType) == ExprKind.ForallE)
        {
            if (!_verifiedTerms.Contains(term.Value))
            {
                CheckLamAgainstClosure(term, expectedType, default, -1, mismatchMessage);
                return;
            }
        }
        else if (k == ExprKind.App && _a.Kind(_a.AppHead(term)) == ExprKind.Const
                 && !_verifiedTerms.Contains(term.Value))
        {
            if (TryCheckConstAppAgainstDomain(term, expectedType, default, -1, mismatchMessage))
                return;
        }
        else if (k == ExprKind.LetE && !_verifiedTerms.Contains(term.Value))
        {
            CheckLetAgainstClosure(term, expectedType, default, -1, mismatchMessage);
            return;
        }

        ExprId inferred = Infer(term);
        if (inferred != expectedType && !IsDefEq(inferred, expectedType))
            throw new TypeCheckException(mismatchMessage, _a, expectedType, inferred);
    }

    /// <summary>
    /// Checks application argument <paramref name="arg"/> against the expected domain closure
    /// <c>(rawDom, prevArgs, lenv)</c>. For an uncached constant-headed application or lambda
    /// checked for the first time, checks its subterms recursively and compares its unmaterialised
    /// return-type closure directly against the expected domain closure.
    /// </summary>
    private void CheckArgAgainstDomain(
        ExprId arg,
        int argIndex,
        ExprId rawDom,
        ReadOnlySpan<ExprId> prevArgs,
        int lenv)
    {
        // Fast path: argument's type is already cached.
        if (_inferCache.TryGetValue(arg.Value, out ExprId cached))
        {
            InferCacheHits++;
            if (!MatchesUnderSubst(cached, rawDom, prevArgs, lenv))
            {
                ExprId expected = MaterializeAppType(rawDom, prevArgs, lenv);
                if (!ArgumentTypeMatches(arg, cached, expected))
                    throw new TypeCheckException($"Argument {argIndex} has the wrong type.", _a, expected, cached);
            }
            return;
        }

        if (TryKeptType(arg, out cached))
        {
            if (!MatchesUnderSubst(cached, rawDom, prevArgs, lenv))
            {
                ExprId expected = MaterializeAppType(rawDom, prevArgs, lenv);
                if (!ArgumentTypeMatches(arg, cached, expected))
                    throw new TypeCheckException($"Argument {argIndex} has the wrong type.", _a, expected, cached);
            }
            return;
        }

        // Already fully verified by an earlier bidirectional check in this run: compute its type
        // via InferOnly (without re-checking any of its subterms) and populate _inferCache.
        if (UseInferOnly && _verifiedTerms.Contains(arg.Value))
        {
            ExprId actualCached = InferOnly(arg);
            PrepareCacheInsert(ref _inferCache, ref _maxInferCacheEntries);
            _inferCache[arg.Value] = actualCached;
            RememberKeptType(arg, actualCached);
            if (!MatchesUnderSubst(actualCached, rawDom, prevArgs, lenv))
            {
                ExprId expected = MaterializeAppType(rawDom, prevArgs, lenv);
                if (!ArgumentTypeMatches(arg, actualCached, expected))
                    throw new TypeCheckException($"Argument {argIndex} has the wrong type.", _a, expected, actualCached);
            }
            return;
        }

        ExprKind argKind = _a.Kind(arg);
        if (argKind == ExprKind.App && _a.Kind(_a.AppHead(arg)) == ExprKind.Const)
        {
            if (TryCheckConstAppAgainstDomain(arg, rawDom, prevArgs, lenv, null, argIndex))
                return;
        }
        else if (argKind == ExprKind.Lam && _a.Kind(rawDom) == ExprKind.ForallE)
        {
            CheckLamAgainstClosure(arg, rawDom, prevArgs, lenv, null, argIndex);
            return;
        }
        else if (argKind == ExprKind.LetE)
        {
            CheckLetAgainstClosure(arg, rawDom, prevArgs, lenv, $"Argument {argIndex} has the wrong type.");
            return;
        }

        ExprId actual = Infer(arg);
        if (!MatchesUnderSubst(actual, rawDom, prevArgs, lenv))
        {
            ExprId expected = MaterializeAppType(rawDom, prevArgs, lenv);
            if (!ArgumentTypeMatches(arg, actual, expected))
                throw new TypeCheckException($"Argument {argIndex} has the wrong type.", _a, expected, actual);
        }
    }

    private void CheckLamAgainstClosure(
        ExprId lam,
        ExprId rawForall,
        ReadOnlySpan<ExprId> prevArgs,
        int lenv,
        string? mismatchMessage,
        int outerArgIndex = 0)
    {
        InferCoreCalls++;
        InferCacheMisses++;
        Burn();

        int savedBidirTop = _bidirArgTop;
        uint outerScope = _scopeTop;
        try
        {
            // Layout in _bidirArgBuf starting at savedBidirTop:
            //   [prevArgs (length P), local_0, local_1, ..., local_{k-1}]
            // so extArgs = _bidirArgBuf[savedBidirTop.._bidirArgTop] has outermost-first order
            // for rawForall's subterms, and locals = _bidirArgBuf[localStart.._bidirArgTop] has
            // outermost-first order for lam's subterms.
            int prevCount = prevArgs.Length;
            int needed = checked(savedBidirTop + prevCount);
            if (needed > _bidirArgBuf.Length)
                LargePages.Resize(ref _bidirArgBuf, Math.Max(needed, checked(_bidirArgBuf.Length * 2)));
            prevArgs.CopyTo(_bidirArgBuf.AsSpan(savedBidirTop, prevCount));
            _bidirArgTop = needed;
            int localStart = needed;

            // When rawForall is already bare and inert (no loose BVars to substitute from
            // prevArgs, no universe parameters to substitute from lenv), and every binder domain
            // plus the body's inferred type match rawForall syntactically under the freshly
            // opened locals, rawForall is alpha-equivalent to Infer(lam) and can be cached in
            // _inferCache directly so DAG-shared lambdas avoid redundant InferOnly re-traversals.
            bool expectedIsBareInert = (prevCount == 0 || _a.LooseBVars(rawForall) == 0)
                && (lenv < 0 || (_a.Flags(rawForall) & ExprTraits.HasLevelParam) == 0);
            bool exactType = expectedIsBareInert;

            ExprId curLam = lam;
            ExprId curForall = rawForall;
            while (_a.Kind(curLam) == ExprKind.Lam && _a.Kind(curForall) == ExprKind.ForallE)
            {
                ReadOnlySpan<ExprId> locals = _bidirArgBuf.AsSpan(localStart, _bidirArgTop - localStart);
                ExprId rawLamDom = _a.BindingDomain(curLam);
                ExprId dom = locals.IsEmpty || _a.LooseBVars(rawLamDom) == 0
                    ? rawLamDom
                    : MaterializeAppType(rawLamDom, locals, -1);
                EnsureSort(dom);

                ExprId rawExpDom = _a.BindingDomain(curForall);
                ReadOnlySpan<ExprId> extArgs = _bidirArgBuf.AsSpan(savedBidirTop, _bidirArgTop - savedBidirTop);
                if (!MatchesUnderSubst(dom, rawExpDom, extArgs, lenv))
                {
                    exactType = false;
                    ExprId expDom = MaterializeAppType(rawExpDom, extArgs, lenv);
                    if (!IsDefEq(dom, expDom))
                        throw new TypeCheckException(
                            mismatchMessage ?? $"Argument {outerArgIndex} has the wrong type.",
                            _a, expDom, dom);
                }

                PushBidirArg(PushScoped(dom));
                curLam = _a.BindingBody(curLam);
                curForall = _a.BindingBody(curForall);
            }

            ReadOnlySpan<ExprId> allLocals = _bidirArgBuf.AsSpan(localStart, _bidirArgTop - localStart);
            ExprId openedBody = _a.LooseBVars(curLam) == 0
                ? curLam
                : MaterializeAppType(curLam, allLocals, -1);
            ReadOnlySpan<ExprId> allExtArgs = _bidirArgBuf.AsSpan(savedBidirTop, _bidirArgTop - savedBidirTop);

            bool bodyExact = CheckBodyAgainstClosure(
                openedBody,
                curForall,
                allExtArgs,
                lenv,
                mismatchMessage ?? $"Argument {outerArgIndex} has the wrong type.");

            if (exactType && bodyExact)
            {
                PrepareCacheInsert(ref _inferCache, ref _maxInferCacheEntries);
                _inferCache[lam.Value] = rawForall;
                if (!_a.HasFVar(rawForall))
                    RememberKeptType(lam, rawForall);
            }
            else
            {
                _verifiedTerms.Add(lam.Value);
            }
        }
        finally
        {
            _scopeTop = outerScope;
            _bidirArgTop = savedBidirTop;
        }
    }

    private bool CheckBodyAgainstClosure(
        ExprId body,
        ExprId rawExpected,
        ReadOnlySpan<ExprId> extArgs,
        int lenv,
        string mismatchMessage)
    {
        if (_inferCache.TryGetValue(body.Value, out ExprId cached) || TryKeptType(body, out cached))
        {
            if (MatchesUnderSubst(cached, rawExpected, extArgs, lenv))
                return true;
            ExprId exp = MaterializeAppType(rawExpected, extArgs, lenv);
            if (!IsDefEq(cached, exp))
                throw new TypeCheckException(mismatchMessage, _a, exp, cached);
            return false;
        }

        if (UseInferOnly && _verifiedTerms.Contains(body.Value))
        {
            ExprId actualCached = InferOnly(body);
            PrepareCacheInsert(ref _inferCache, ref _maxInferCacheEntries);
            _inferCache[body.Value] = actualCached;
            RememberKeptType(body, actualCached);
            if (MatchesUnderSubst(actualCached, rawExpected, extArgs, lenv))
                return true;
            ExprId exp = MaterializeAppType(rawExpected, extArgs, lenv);
            if (!IsDefEq(actualCached, exp))
                throw new TypeCheckException(mismatchMessage, _a, exp, actualCached);
            return false;
        }

        ExprKind bodyKind = _a.Kind(body);
        if (bodyKind == ExprKind.App && _a.Kind(_a.AppHead(body)) == ExprKind.Const)
        {
            if (TryCheckConstAppAgainstDomain(body, rawExpected, extArgs, lenv, mismatchMessage))
                return _inferCache.TryGetValue(body.Value, out ExprId ct)
                    && MatchesUnderSubst(ct, rawExpected, extArgs, lenv);
        }
        else if (bodyKind == ExprKind.Lam && _a.Kind(rawExpected) == ExprKind.ForallE)
        {
            CheckLamAgainstClosure(body, rawExpected, extArgs, lenv, mismatchMessage);
            return _inferCache.TryGetValue(body.Value, out ExprId lt)
                && MatchesUnderSubst(lt, rawExpected, extArgs, lenv);
        }
        else if (bodyKind == ExprKind.LetE)
        {
            CheckLetAgainstClosure(body, rawExpected, extArgs, lenv, mismatchMessage);
            return false;
        }

        ExprId actual = Infer(body);
        if (MatchesUnderSubst(actual, rawExpected, extArgs, lenv))
            return true;
        ExprId exp2 = MaterializeAppType(rawExpected, extArgs, lenv);
        if (!IsDefEq(actual, exp2))
            throw new TypeCheckException(mismatchMessage, _a, exp2, actual);
        return false;
    }

    private void CheckLetAgainstClosure(
        ExprId e,
        ExprId rawExpected,
        ReadOnlySpan<ExprId> extArgs,
        int lenv,
        string mismatchMessage)
    {
        InferCoreCalls++;
        InferCacheMisses++;
        Burn();

        ExprId cur = e;
        if (_a.Kind(_a.LetBody(cur)) != ExprKind.LetE)
        {
            ExprId type = _a.LetType(cur);
            EnsureSort(type);
            ExprId val = _a.LetValue(cur);
            CheckTermAgainstBareType(val, type, "A let binding's value does not match its declared type.");
            CheckBodyAgainstClosure(
                Subst.Instantiate1(_a, _a.LetBody(cur), ForLetVariable(type, val, _a.LetBody(cur))),
                rawExpected, extArgs, lenv, mismatchMessage);
            _verifiedTerms.Add(e.Value);
            return;
        }

        var vals = new List<ExprId>();
        while (_a.Kind(cur) == ExprKind.LetE)
        {
            ExprId val = InstantiateRev(_a.LetValue(cur), vals);
            ExprId type = InstantiateRev(_a.LetType(cur), vals);
            EnsureSort(type);
            CheckTermAgainstBareType(val, type, "A let binding's value does not match its declared type.");
            cur = _a.LetBody(cur);
            vals.Add(ForLetVariable(type, val, cur));
        }

        CheckBodyAgainstClosure(InstantiateRev(cur, vals), rawExpected, extArgs, lenv, mismatchMessage);
        _verifiedTerms.Add(e.Value);
    }

    private bool TryCheckConstAppAgainstDomain(
        ExprId arg,
        ExprId expectedRawDom,
        ReadOnlySpan<ExprId> expectedPrevArgs,
        int expectedLEnv,
        string? mismatchMessage,
        int outerArgIndex = 0)
    {
        ExprId head = _a.AppHead(arg);
        NameId name = _a.ConstName(head);
        ConstantInfo? c = FindConstant(name);
        if (c is null) return false;

        bool expectedIsBareInert = (expectedPrevArgs.IsEmpty || _a.LooseBVars(expectedRawDom) == 0)
            && (expectedLEnv < 0 || (_a.Flags(expectedRawDom) & ExprTraits.HasLevelParam) == 0);

        // Non-proof applications (definitions, constructors, inductives, recursors) are frequently
        // shared and queried by InferOnly during IsDefEq; only check them bidirectionally when the
        // expected domain is already a bare arena id (which lets us populate _inferCache for free).
        if (c.Kind is not (ConstantKind.Theorem or ConstantKind.Axiom) && !expectedIsBareInert)
            return false;

        ReadOnlySpan<LevelId> us = _a.ConstLevels(head);
        if (us.Length != c.LevelParams.Length) return false;

        // Determine the type root and level environment without eagerly instantiating one-off types;
        // populate _constTypeCache on a second use so hot polymorphic constants run with lenv = -1.
        ExprId rootType;
        bool needLEnv = false;
        if (c.LevelParams.Length == 0)
        {
            rootType = c.Type;
        }
        else if (TryConstType(head, out ExprId cachedType)
                 || _scratchConstTypes.TryGetValue(head.Value, out cachedType))
        {
            rootType = cachedType;
        }
        else if (ShouldStayLazyForConstType(head))
        {
            rootType = c.Type;
            needLEnv = true;
        }
        else
        {
            rootType = ConstInstanceType(c, head);
        }

        // Check quickly that rootType has at least as many visible ForallE binders as arg has
        // arguments. Skip trivial return types (Sort/Const/BVar) unless we can cache for free:
        // materialising them is O(1) and keeps _inferCache hot for InferOnly.
        using Spine argSpine = SpineOf(arg);
        ExprId checkWalk = rootType;
        for (int k = 0; k < argSpine.Count; k++)
        {
            if (_a.Kind(checkWalk) != ExprKind.ForallE)
                return false;
            checkWalk = _a.BindingBody(checkWalk);
        }

        if (!expectedIsBareInert && _a.Kind(checkWalk) is ExprKind.Sort or ExprKind.Const or ExprKind.BVar)
            return false;

        InferCoreCalls++;
        InferCacheMisses++;
        Burn();

        int savedLEnvTop = _lEnvTop;
        int savedLArgTop = _lArgTop;
        try
        {
            int argLEnv = needLEnv ? PushLevelEnv(c.LevelParams, us, -1) : -1;
            ExprId cur = rootType;
            for (int j = 0; j < argSpine.Count; j++)
            {
                CheckArgAgainstDomain(argSpine[j], j, _a.BindingDomain(cur), argSpine.Slice(0, j), argLEnv);
                cur = _a.BindingBody(cur);
            }

            // Every argument and head check passed: `arg` itself is proven well-typed.
            _verifiedTerms.Add(arg.Value);

            ReadOnlySpan<ExprId> allArgs = argSpine.Slice(0, argSpine.Count);
            if (ClosuresEqual(cur, allArgs, argLEnv, expectedRawDom, expectedPrevArgs, expectedLEnv))
            {
                if (expectedIsBareInert)
                {
                    PrepareCacheInsert(ref _inferCache, ref _maxInferCacheEntries);
                    _inferCache[arg.Value] = expectedRawDom;
                    RememberKeptType(arg, expectedRawDom);
                }
                return true;
            }

            // Syntactic mismatch: materialise actual type (and cache it!), then compare via
            // full definitional equality.
            ExprId actual = MaterializeAppType(cur, allArgs, argLEnv);
            PrepareCacheInsert(ref _inferCache, ref _maxInferCacheEntries);
            _inferCache[arg.Value] = actual;
            RememberKeptType(arg, actual);

            ExprId expected = MaterializeAppType(expectedRawDom, expectedPrevArgs, expectedLEnv);
            bool ok = mismatchMessage is null
                ? ArgumentTypeMatches(arg, actual, expected)
                : IsDefEq(actual, expected);
            if (!ok)
                throw new TypeCheckException(
                    mismatchMessage ?? $"Argument {outerArgIndex} has the wrong type.",
                    _a, expected, actual);
            return true;
        }
        finally
        {
            _lEnvTop = savedLEnvTop;
            _lArgTop = savedLArgTop;
        }
    }

    /// <summary>
    /// Fast path for <see cref="IsProp"/> on a universally quantified or constant-headed
    /// proposition: checks whether the return sort of a well-typed type is visibly <c>Sort 0</c>
    /// without instantiating or checking domains of <c>ForallE</c> telescopes.
    /// </summary>
    private bool TryIsVisiblyProp(ExprId type, out bool isProp)
    {
        ExprId cur = type;
        while (_a.Kind(cur) == ExprKind.ForallE)
            cur = _a.BindingBody(cur);

        ExprId head = SpineHead(cur, out int argCount);
        if (_a.Kind(head) != ExprKind.Const)
        {
            isProp = false;
            return false;
        }

        ConstantInfo? c = FindConstant(_a.ConstName(head));
        if (c is null || _a.ConstLevels(head).Length != c.LevelParams.Length)
        {
            isProp = false;
            return false;
        }

        ExprId cType = c.Type;
        for (int i = 0; i < argCount; i++)
        {
            if (_a.Kind(cType) != ExprKind.ForallE)
            {
                isProp = false;
                return false;
            }
            cType = _a.BindingBody(cType);
        }

        if (_a.Kind(cType) == ExprKind.Sort)
        {
            LevelId lvl = _a.SortLevel(cType);
            if (_lv.IsZero(lvl))
            {
                isProp = true;
                return true;
            }
            if (!_lv.HasParam(lvl))
            {
                isProp = _lv.IsZero(_lv.Normalize(lvl, _levelStep));
                return true;
            }
        }

        isProp = false;
        return false;
    }

    /// <summary>
    /// Infers the type of an application <paramref name="e"/> without eagerly instantiating a
    /// polymorphic constant head's full type or materialising domains that match structurally.
    /// </summary>
    private ExprId InferApp(ExprId e, bool inferOnly)
    {
        using Spine spine = SpineOf(e);
        int i = 0;
        ExprId type;

        if (_a.Kind(spine.Head) == ExprKind.Const)
        {
            ExprId head = spine.Head;
            NameId name = _a.ConstName(head);
            ConstantInfo c = FindConstant(name)
                ?? throw new TypeCheckException($"Unknown constant #{name.Value}.");

            ReadOnlySpan<LevelId> us = _a.ConstLevels(head);
            if (us.Length != c.LevelParams.Length)
                throw new TypeCheckException(
                    $"Constant #{name.Value} takes {c.LevelParams.Length} universe parameters, given {us.Length}.");

            ExprId rootType;
            bool needLEnv = false;
            if (c.LevelParams.Length == 0)
            {
                rootType = c.Type;
            }
            else if (TryConstType(head, out ExprId cachedType)
                     || _scratchConstTypes.TryGetValue(head.Value, out cachedType))
            {
                rootType = cachedType;
            }
            else if (_a.Kind(c.Type) == ExprKind.ForallE && ShouldStayLazyForConstType(head))
            {
                rootType = c.Type;
                needLEnv = true;
            }
            else
            {
                rootType = ConstInstanceType(c, head);
            }

            if (_a.Kind(rootType) == ExprKind.ForallE)
            {
                int savedLEnvTop = _lEnvTop;
                int savedLArgTop = _lArgTop;
                try
                {
                    int lenv = needLEnv ? PushLevelEnv(c.LevelParams, us, -1) : -1;
                    ExprId cur = rootType;
                    while (i < spine.Count && _a.Kind(cur) == ExprKind.ForallE)
                    {
                        if (!inferOnly)
                            CheckArgAgainstDomain(spine[i], i, _a.BindingDomain(cur), spine.Slice(0, i), lenv);
                        cur = _a.BindingBody(cur);
                        i++;
                    }
                    type = MaterializeAppType(cur, spine.Slice(0, i), lenv);
                }
                finally
                {
                    _lEnvTop = savedLEnvTop;
                    _lArgTop = savedLArgTop;
                }
            }
            else
            {
                type = rootType;
            }
        }
        else
        {
            type = Infer(spine.Head, inferOnly);
        }

        while (i < spine.Count)
        {
            ExprId fnType = Whnf(type);
            if (_a.Kind(fnType) != ExprKind.ForallE)
                throw new TypeCheckException(
                    $"Applied a term of non-function type at argument {i}.");

            int startArg = i;
            ExprId cur = fnType;
            while (i < spine.Count && _a.Kind(cur) == ExprKind.ForallE)
            {
                if (!inferOnly)
                    CheckArgAgainstDomain(spine[i], i, _a.BindingDomain(cur), spine.Slice(startArg, i - startArg), -1);
                cur = _a.BindingBody(cur);
                i++;
            }

            type = MaterializeAppType(cur, spine.Slice(startArg, i - startArg), -1);
        }

        return type;
    }
}
