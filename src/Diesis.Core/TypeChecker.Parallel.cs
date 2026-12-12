using System;
using System.Collections.Generic;
using System.Threading;

namespace Diesis;

/// <summary>
/// A request to the checkers of several threads to stop: set once by whichever of them finds
/// that the run cannot be accepted, and read by all of them at every step.
/// </summary>
public sealed class CheckCancellation
{
    private int _requested;

    /// <summary>Whether a stop was requested.</summary>
    public bool Requested => Volatile.Read(ref _requested) != 0;

    /// <summary>Requests a stop. Returns true for the first caller only.</summary>
    public bool Request() => Interlocked.Exchange(ref _requested, 1) == 0;
}

// Checking declarations on several threads.
//
// The single-threaded check admits one declaration at a time, in file order, each checked
// against the environment the ones before it built. The parallel check does the same work in
// another order, and rests on one fact: the check of a declaration reads its own terms and
// the constants they name, directly or through those constants' own terms, and nothing else.
//
// 1. One thread goes through the file in order. Inductive types, quotient constants and the
//    built-ins are admitted in full, as always. Every other declaration is only registered
//    (Register): entered into the environment with what its record states, unchecked.
// 2. The arena and the environment are frozen. Each worker thread gets a fork of the checker
//    (Fork): the frozen arena and environment and what was derived from inductive types,
//    shared and read by all; a scratch arena, a copy of the level table and every cache of its
//    own. Nothing a worker writes is visible to another thread.
// 3. Each registered declaration is checked by one worker (CheckRegistered): the same checks
//    AddDeclaration makes, and first that its terms name only constants declared before it.
//
// If every check passes, then by induction in file order the single-threaded check accepts
// the file too: when it reaches a declaration, the declarations before it are all admitted
// with the same records as were registered, the declaration names only those, so its check
// reads the same things and answers the same. The converse holds for the same reason. A
// parallel run therefore only ever concludes "accepted"; on anything else the caller checks
// the file again single-threaded, whose verdict and report are the reference.
public sealed partial class TypeChecker
{
    private CheckCancellation? _cancellation;

    /// <summary>Whether this checker is a fork, which checks registered declarations only.</summary>
    private readonly bool _isFork;

    /// <summary>
    /// The order of the declaration a fork is checking. A constant with this order or a
    /// greater one is the declaration itself or comes after it in the file, and does not
    /// exist for its check. No bound for a checker that is not a fork: its environment holds
    /// only what was admitted before.
    /// </summary>
    private int _visibleBelow = int.MaxValue;

    /// <summary>
    /// The constant of this name, as the declaration being checked may see it: absent when it
    /// was declared at or after that declaration's place in the file.
    /// </summary>
    private ConstantInfo? FindConstant(NameId name)
    {
        ConstantInfo? c = _env.Find(name);
        return c is null || c.Order < _visibleBelow ? c : null;
    }

    /// <summary>
    /// Sets a fork to the place in the file of the declaration with the given order: later
    /// constants do not exist, and a built-in is trusted only if it was admitted before.
    /// </summary>
    private void ViewAsOf(int order)
    {
        _visibleBelow = order;
        bool changed = false;
        for (int b = 0; b < BuiltinCount; b++)
        {
            bool trusted = _validatedAt[b] <= order;
            if (_validated[b] == trusted) continue;
            _validated[b] = trusted;
            changed = true;
        }

        if (changed) RefreshTrustedBuiltins();
    }

    /// <summary>
    /// Enters a declaration into the environment without checking it, for
    /// <see cref="CheckRegistered"/> to check later, on any thread.
    /// </summary>
    /// <remarks>
    /// Nothing is trusted because of this: the caller must not report the file as accepted
    /// unless <see cref="CheckRegistered"/> passed for every constant registered. A built-in
    /// cannot be registered, because the kernel computes with a built-in only once its
    /// declaration was checked to be Lean's, and that check belongs to admitting it in full.
    /// </remarks>
    public ConstantInfo Register(
        ConstantKind kind,
        NameId name,
        NameId[] levelParams,
        ExprId type,
        ExprId? value,
        ReducibilityKind reducibility = ReducibilityKind.Regular,
        uint? hintHeight = null)
    {
        ArgumentNullException.ThrowIfNull(levelParams);
        if (kind is not (ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque or ConstantKind.Axiom))
            throw new ArgumentOutOfRangeException(nameof(kind), kind,
                "Only definitions, theorems, opaque constants and axioms can be registered for a later check.");
        if (IsReservedName(name))
            throw new InvalidOperationException($"Name #{name.Value} is a built-in's and must be checked as it is admitted.");
        if (_env.Contains(name))
            throw new TypeCheckException($"Constant #{name.Value} is already declared.");

        uint height = HeightFor(kind, reducibility, type, value, hintHeight);
        var info = new ConstantInfo(kind, name, levelParams, type, value, reducibility, height);
        _env.Add(info);
        InvalidateEnvironmentCaches();
        return info;
    }

    /// <summary>
    /// Checks a registered declaration: everything <see cref="AddDeclaration"/> checks, and
    /// that its terms name only constants declared before it. Throws as
    /// <see cref="AddDeclaration"/> does; returns when the declaration is valid.
    /// </summary>
    /// <remarks>
    /// <para>
    /// The environment already holds the declarations after this one, and this one itself.
    /// <see cref="RequireDeclaredBefore"/> is what keeps them out of its check: a declaration
    /// that names itself or a later one is refused here, as it is in file order, where the
    /// name is not yet known. The constants reached through earlier ones need no test of their
    /// own: an earlier declaration passes the same test for what it names, or the run is not
    /// accepted.
    /// </para>
    /// <para>
    /// The test reads the terms and never a cache, so a type or an equality kept from another
    /// declaration (<see cref="_keptTypes"/>) cannot answer for a name it would have refused.
    /// </para>
    /// </remarks>
    public void CheckRegistered(ConstantInfo info)
    {
        ArgumentNullException.ThrowIfNull(info);
        if (!_isFork)
            throw new InvalidOperationException("Only a fork checks registered declarations.");
        if (!ReferenceEquals(_env.Find(info.Name), info))
            throw new InvalidOperationException($"Constant #{info.Name.Value} is not registered in this environment.");

        ViewAsOf(info.Order);
        ResetFuel(FuelPerDeclaration);
        CheckNoDuplicateLevelParams(info.LevelParams);
        CheckLevelParamsDeclared(info.LevelParams, info.Type);
        if (info.Value is { } declaredValue)
            CheckLevelParamsDeclared(info.LevelParams, declaredValue);

        RequireDeclaredBefore(info.Order, info.Type);
        if (info.Value is { } namedValue)
            RequireDeclaredBefore(info.Order, namedValue);

        ExprArena.ArenaMark mark = _a.Mark();
        long aTotal = GC.GetAllocatedBytesForCurrentThread();
        try
        {
            CheckTypeAndValue(info.Kind, info.Name, info.Type, info.Value);
            RecordAcceptedWork(info.Name);
        }
        finally
        {
            long aR = GC.GetAllocatedBytesForCurrentThread();
            DiscardAllTermCaches();
            _a.RollbackTo(mark);
            AllocRollback += GC.GetAllocatedBytesForCurrentThread() - aR;
            AllocAddDeclaration += GC.GetAllocatedBytesForCurrentThread() - aTotal;
        }
    }

    private TraversalMemo _referenceSeen = new();
    private Stack<ExprId> _referenceStack = new();

    /// <summary>
    /// Requires every constant a term names to have been admitted before the given order: the
    /// constants themselves, the structures of projections, and for a literal the built-ins
    /// that give it its type and its expansion, which the kernel finds by name without the
    /// term naming them.
    /// </summary>
    internal void RequireDeclaredBefore(int order, ExprId root)
    {
        if (_referenceSeen.Slots > LevelSubstMemoRetainedSlots) _referenceSeen = new TraversalMemo();
        _referenceSeen.Clear();
        if (_referenceStack.EnsureCapacity(0) > LevelSubstMemoRetainedSlots) _referenceStack = new Stack<ExprId>();
        Stack<ExprId> stack = _referenceStack;
        stack.Clear();

        stack.Push(root);
        while (stack.Count > 0)
        {
            ExprId e = stack.Pop();
            if (_referenceSeen.TryGetValue(e, 0, out _)) continue;
            _referenceSeen.Set(e, 0, e);

            switch (_a.Kind(e))
            {
                case ExprKind.Const:
                    RequireEarlier(order, _a.ConstName(e));
                    break;
                case ExprKind.Lit:
                    if (_a.Literal(e).Kind == LiteralKind.Nat)
                    {
                        RequireEarlier(order, NatName);
                    }
                    else
                    {
                        // A string literal is typed and expanded through all of these.
                        RequireEarlier(order, NatName);
                        RequireEarlier(order, StringName);
                        RequireEarlier(order, _str?.CharOfNat ?? NameId.Anonymous);
                        RequireEarlier(order, _str?.StringOfList ?? NameId.Anonymous);
                    }
                    break;
                case ExprKind.App:
                    stack.Push(_a.AppFn(e));
                    stack.Push(_a.AppArg(e));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    stack.Push(_a.BindingDomain(e));
                    stack.Push(_a.BindingBody(e));
                    break;
                case ExprKind.LetE:
                    stack.Push(_a.LetType(e));
                    stack.Push(_a.LetValue(e));
                    stack.Push(_a.LetBody(e));
                    break;
                case ExprKind.Proj:
                    RequireEarlier(order, _a.ProjStruct(e));
                    stack.Push(_a.ProjExpr(e));
                    break;
            }
        }
    }

    private void RequireEarlier(int order, NameId name)
    {
        // An anonymous name is that of a built-in not yet admitted: no constant at all.
        ConstantInfo? c = name.IsAnonymous ? null : _env.Find(name);
        if (c is null || c.Order >= order)
            throw new TypeCheckException($"Unknown constant #{name.Value}.");
    }

    /// <summary>
    /// A checker for another thread: the same environment and the same knowledge of inductive
    /// types, quotients and built-ins, all of it shared and only read; the given arena, which
    /// must be a fork of this checker's (<see cref="ExprArena.Fork"/>); and caches, local
    /// context and counters of its own.
    /// </summary>
    /// <remarks>
    /// The fork can only check registered declarations (<see cref="CheckRegistered"/>). It
    /// cannot admit anything: the environment is frozen for as long as forks are in use, and
    /// the tables it shares with this checker are written only by admissions. The caller
    /// freezes the environment and the arena before the first fork and uses this checker
    /// again only after the last thread using a fork has ended.
    /// </remarks>
    public TypeChecker Fork(ExprArena arena, CheckCancellation? cancellation = null)
    {
        ArgumentNullException.ThrowIfNull(arena);
        if (!arena.IsFork || !_a.IsFrozen || !_env.IsFrozen)
            throw new InvalidOperationException(
                "A checker is forked onto a fork of its arena, with the arena and the environment frozen.");
        if (_resourceBudget is not null)
            throw new InvalidOperationException(
                "A checker with a resource budget cannot be forked: the budget is not shared between threads.");
        if (_openAdmissions != 0)
            throw new InvalidOperationException("A checker cannot be forked while an admission is open.");
        return new TypeChecker(this, arena, cancellation);
    }

    private TypeChecker(TypeChecker parent, ExprArena arena, CheckCancellation? cancellation)
    {
        _env = parent._env;
        _a = arena;
        _lv = arena.Levels;
        _resourceBudget = null;
        _fuel = parent.FuelPerDeclaration;
        _levelStep = BurnLevel;
        _cancellation = cancellation;

        // Shared, and only read while forks are in use: each is written by admissions alone.
        _ctorMeta = parent._ctorMeta;
        _recMeta = parent._recMeta;
        _inductives = parent._inductives;
        _structures = parent._structures;
        _reservedNames = parent._reservedNames;
        _builtinNames = parent._builtinNames;
        _validatedAt = parent._validatedAt;

        // Which built-ins are trusted is the fork's own, set for each declaration it checks
        // (ViewAsOf). Until then none is.
        _isFork = true;
        _visibleBelow = 0;
        if (_builtinNames is not null) RefreshTrustedBuiltins();
        _quotMk = parent._quotMk;
        _quotLift = parent._quotLift;
        _quotInd = parent._quotInd;

        EagerReduce = parent.EagerReduce;
        MotiveUniverse = parent.MotiveUniverse;
        MaxNatBytes = parent.MaxNatBytes;
        FuelPerDeclaration = parent.FuelPerDeclaration;
        MaxTraverseStepsPerDeclaration = parent.MaxTraverseStepsPerDeclaration;
        CacheEntryLimit = parent.CacheEntryLimit;
        EarlyArgumentSteps = parent.EarlyArgumentSteps;
        UseInferOnly = parent.UseInferOnly;
        UseWhnfCoreCache = parent.UseWhnfCoreCache;
        UseConstLevelCache = parent.UseConstLevelCache;
    }

    /// <summary>
    /// Adds the work a fork did to this checker's counters, for a report of the whole run:
    /// sums for the counts, the greater for the depths, and the two largest for the accepted
    /// declarations with the most traversal work.
    /// </summary>
    public void AddCounters(TypeChecker fork)
    {
        ArgumentNullException.ThrowIfNull(fork);

        CacheEvictions += fork.CacheEvictions;
        _maxWhnfCacheEntries = Math.Max(_maxWhnfCacheEntries, fork._maxWhnfCacheEntries);
        _maxInferCacheEntries = Math.Max(_maxInferCacheEntries, fork._maxInferCacheEntries);
        _maxDefEqCacheEntries = Math.Max(_maxDefEqCacheEntries, fork._maxDefEqCacheEntries);
        _maxConstLevelCacheEntries = Math.Max(_maxConstLevelCacheEntries, fork._maxConstLevelCacheEntries);
        FuelBurned += fork.FuelBurned;
        LevelSteps += fork.LevelSteps;
        MaxWhnfDepthSeen = Math.Max(MaxWhnfDepthSeen, fork.MaxWhnfDepthSeen);
        MaxDefEqDepthSeen = Math.Max(MaxDefEqDepthSeen, fork.MaxDefEqDepthSeen);
        WhnfCoreCacheHits += fork.WhnfCoreCacheHits;
        WhnfCoreCacheMisses += fork.WhnfCoreCacheMisses;
        LevelInstantiationHits += fork.LevelInstantiationHits;
        LevelInstantiationCalls += fork.LevelInstantiationCalls;
        LevelInstantiationSteps += fork.LevelInstantiationSteps;
        LevelInstantiationIdentities += fork.LevelInstantiationIdentities;
        ConstTypeCacheHits += fork.ConstTypeCacheHits;
        KeptTypeHits += fork.KeptTypeHits;
        KeptEqualityHits += fork.KeptEqualityHits;
        InferOnlyCacheHits += fork.InferOnlyCacheHits;
        InferOnlyCacheMisses += fork.InferOnlyCacheMisses;
        AllocEnsureSort += fork.AllocEnsureSort;
        AllocInfer += fork.AllocInfer;
        AllocIsDefEq += fork.AllocIsDefEq;
        AllocHeight += fork.AllocHeight;
        AllocRollback += fork.AllocRollback;
        AllocTail += fork.AllocTail;
        AllocAddDeclaration += fork.AllocAddDeclaration;
        SpineOfCalls += fork.SpineOfCalls;
        SpineOfArgs += fork.SpineOfArgs;
        InferCoreCalls += fork.InferCoreCalls;
        WhnfCoreCalls += fork.WhnfCoreCalls;
        IsDefEqCoreCalls += fork.IsDefEqCoreCalls;
        WhnfCacheHits += fork.WhnfCacheHits;
        WhnfCacheMisses += fork.WhnfCacheMisses;
        DefEqCacheHits += fork.DefEqCacheHits;
        DefEqCacheMisses += fork.DefEqCacheMisses;
        InferCacheHits += fork.InferCacheHits;
        InferCacheMisses += fork.InferCacheMisses;
        ProofIrrelevanceChecks += fork.ProofIrrelevanceChecks;
        SameHeadArgumentChecks += fork.SameHeadArgumentChecks;
        SameHeadArgumentsEqual += fork.SameHeadArgumentsEqual;
        SameHeadArgumentsAbandoned += fork.SameHeadArgumentsAbandoned;

        NoteAcceptedWork(fork.MaxTraverseStepsAccepted, fork.MaxTraverseStepsAcceptedName);
        NoteAcceptedWork(fork.SecondTraverseStepsAccepted, fork.SecondTraverseStepsAcceptedName);
    }
}
