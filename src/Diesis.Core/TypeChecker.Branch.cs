// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis;

// Checking further declarations against a base that stays as it is.
//
// A base is what a checker has admitted, frozen for good once every check has passed
// (Close). A branch is a checker of its own on top of it (Branch): an environment, terms,
// levels and tables of what is known about inductive types that begin with everything of the
// base and are written nowhere but in the branch. So a branch admits declarations as the
// checker that made the base would have, had the file gone on with them, and when it is
// dropped nothing is left of it. That does not rest on undoing anything: there is no path on
// which a branch writes to its base, with four exceptions that hold no judgment. A constant
// keeps facts about its own type and value as they are written (ConstantInfo), plans compiled
// from loaded terms are shared by all forks of the array they are in (SharedCode), the levels
// and terms note that they were branched, and a branch that ends leaves a block of terms to the
// next one, which writes it before it reads it (_blocksOfBranches of the terms).
internal sealed partial class TypeChecker
{
    /// <summary>For a branch, the checker of its base.</summary>
    private readonly TypeChecker? _branchOf;

    private bool _closed;

    /// <summary>Whether <see cref="Close"/> was called: this checker is the base of branches.</summary>
    public bool IsClosed => _closed;

    /// <summary>
    /// Ends the admissions of this checker for good, so that branches can be made of it
    /// (<see cref="Branch"/>), and gives back what only a further check would need.
    /// </summary>
    /// <exception cref="InvalidOperationException">
    /// Something was registered and not checked, an admission is open, the built-ins were never
    /// reserved, or the checker is a fork, a branch or has a limited budget.
    /// </exception>
    public void Close()
    {
        if (_closed) return;
        if (_isFork || _branchOf is not null)
            throw new InvalidOperationException("Only the checker that admitted a whole base can be closed.");
        if (_openAdmissions != 0 || _readableState != StateChecked)
            throw new InvalidOperationException("A checker cannot be closed while an admission is open.");
        if (_resourceBudget is not null)
            throw new InvalidOperationException("A checker with a resource budget cannot be closed: the budget is not shared between threads.");
        if (_builtinNames is null)
            throw new InvalidOperationException("A checker is closed only once the names of the built-ins are reserved.");
        if (UncheckedCount != 0 || _repeatsAside.Count != 0 || _aheadOfChecks.Count != 0)
            throw new InvalidOperationException("Not every declaration of the base was checked.");
        // The count above says it, and this is the record it counts.
        if (_checkState is { } states && states.AsSpan().ContainsAnyExcept(StateChecked))
            throw new InvalidOperationException("Not every declaration of the base was checked.");

        if (_runIdle) EndRun();
        ViewEverything();
        DiscardAllTermCaches();
        DropKeptCaches();
        ReleaseIdleCheckers();
        _a.DropShapeNumbers();
        _env.Freeze();
        _a.Freeze();
        _closed = true;
    }

    /// <summary>
    /// A checker that admits declarations on top of everything this one has admitted, and leaves
    /// no trace here.
    /// </summary>
    /// <param name="cancellation">A request to stop that its checks obey.</param>
    /// <remarks>
    /// Any thread may ask, and several branches may be in use at once, each by one thread.
    /// This checker must be closed.
    /// </remarks>
    public TypeChecker Branch(CheckCancellation? cancellation = null)
    {
        if (!_closed)
            throw new InvalidOperationException("Only a closed checker can be branched.");
        return new TypeChecker(this, cancellation);
    }

    /// <summary>
    /// Ends a branch. It checks nothing after this, no term of it can be read, and part
    /// of its memory goes to the next branch.
    /// </summary>
    public void EndBranch()
    {
        if (_branchOf is null) throw new InvalidOperationException("This checker is no branch.");
        ReleaseIdleCheckers();
        _a.EndBranch();
    }

    private TypeChecker(TypeChecker below, CheckCancellation? cancellation)
    {
        _branchOf = below;
        _env = below._env.Branch();
        _a = below._a.Branch(below._lv.Fork());
        _env.NoteChecker(_a);
        _lv = _a.Levels;
        Subst.ResourceBudget = null;
        _levelStep = BurnLevel;
        _stop = _cancellation = cancellation;

        // What the base knows is read through these and never written.
        _ctorMeta = new(below._ctorMeta);
        _recMeta = new(below._recMeta);
        _inductives = new(below._inductives);
        _structures = new(below._structures);
        _ctorPages = below._ctorPages;
        _recPages = below._recPages;
        _structPages = below._structPages;
        _quotMk = below._quotMk;
        _quotLift = below._quotLift;
        _quotInd = below._quotInd;

        // The names of the built-ins are the base's and are reserved once. Which of them have
        // been admitted can go on here.
        _builtinNames = below._builtinNames;
        _reservedNames = below._reservedNames;
        _validatedAt = (int[])below._validatedAt.Clone();
        for (int b = 0; b < BuiltinCount; b++) _validated[b] = _validatedAt[b] != int.MaxValue;
        _reservedMaxRaw = below._reservedMaxRaw;
        _currentBuiltinsMask = below._currentBuiltinsMask;
        RefreshTrustedBuiltins();

        EagerReduce = below.EagerReduce;
        MotiveUniverse = NameId.None;
        MaxNatBytes = below.MaxNatBytes;
        FuelPerDeclaration = below.FuelPerDeclaration;
        MaxTraverseStepsPerDeclaration = below.MaxTraverseStepsPerDeclaration;
        CacheEntryLimit = below.CacheEntryLimit;
        EarlyArgumentSteps = below.EarlyArgumentSteps;
        UseInferOnly = below.UseInferOnly;
        MaskProofArguments = below.MaskProofArguments;
        UseWhnfCoreCache = below.UseWhnfCoreCache;
        UseConstLevelCache = below.UseConstLevelCache;
        PolyCacheThreshold = below.PolyCacheThreshold;
        UseScopedLocals = below.UseScopedLocals;
        UseValueChecker = below.UseValueChecker;
        UseClosedBoolMachine = below.UseClosedBoolMachine;
        ValueSessionBudget = below.ValueSessionBudget;
        _fuel = FuelPerDeclaration;
    }

    /// <summary>
    /// The page of a table that this branch may write. The first write copies the directory and
    /// the page: until then both are the base's.
    /// </summary>
    private static T[] OwnPage<T>(ref T[]?[] pages, T[]?[] below, int page)
    {
        if (ReferenceEquals(pages, below)) pages = (T[]?[])below.Clone();
        T[]? at = pages[page];
        if (at is null) at = new T[MetaPageSize];
        else if (ReferenceEquals(at, below[page])) at = (T[])at.Clone();
        pages[page] = at;
        return at;
    }
}
