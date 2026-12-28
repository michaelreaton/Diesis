// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
#if DIESIS_V5
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
#endif
using System.Threading;

namespace Diesis;

/// <summary>
/// A request to the checkers of several threads to stop: set once by whichever of them finds
/// that the run cannot be accepted, and read by all of them at every step.
/// </summary>
public sealed class CheckCancellation
{
    private int _requested;
    private readonly long _until = long.MaxValue;
    private readonly CheckCancellation? _outer;

    /// <summary>A request that only a thread makes.</summary>
    /// <param name="outer">Another request that asks for the same stop.</param>
    public CheckCancellation(CheckCancellation? outer = null)
    {
        _outer = outer;
        MayComeByItself = outer is not null;
    }

    /// <summary>A request that also comes by itself after this many milliseconds.</summary>
    internal CheckCancellation(long milliseconds, CheckCancellation? outer = null) : this(outer)
    {
        _until = Environment.TickCount64 + milliseconds;
        MayComeByItself = true;
    }

    /// <summary>Whether a stop was requested.</summary>
    public bool Requested
        => Volatile.Read(ref _requested) != 0 || (_until != long.MaxValue && Environment.TickCount64 >= _until)
            || _outer is { Requested: true };

    /// <summary>Whether a thread has requested a stop here.</summary>
    internal bool RequestedByThread => Volatile.Read(ref _requested) != 0;

    /// <summary>Whether a stop can also come from the clock or from another request.</summary>
    internal bool MayComeByItself { get; }

    /// <summary>Requests a stop. Returns true for the first caller only.</summary>
    public bool Request() => Interlocked.Exchange(ref _requested, 1) == 0;
}

#if DIESIS_V5
/// <summary>
/// A check on a fork took more steps than it was given (<see cref="TypeChecker.TryCheckRegistered"/>).
/// It says nothing about the declaration.
/// </summary>
internal sealed class CheckPostponedException() : Exception("The check was put off until the others of its round are finished.");
#endif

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
// 2. Before anything is admitted in full, the registered declarations it can read are checked
//    (ScheduleCone names them): an admission never runs against a declaration that has not
//    been checked, and the lookup of a constant refuses one that has not (FindConstant).
//    The exception is an admission ahead of these checks (BeginAdmissionAhead). It is an
//    attempt of limited time, and it holds only if every declaration it could read passes its
//    own check later, as everything a fork finds does. Until then it is a debt: the next round
//    that is checked before an admission takes all that those ahead can read with it.
// 3. For a round of checks the arena and the environment are frozen. Each worker thread gets a
//    fork of the checker (Fork): the frozen arena, levels and environment and what was derived
//    from inductive types, shared and read by all; the terms and levels it makes and every
//    cache, its own. Nothing a worker writes is visible to another thread, and a fork checks
//    nothing once the environment was thawed.
// 4. Each registered declaration is checked once (CheckRegistered), by a worker or, between
//    rounds, by the first thread: the same checks AddDeclaration makes, and first that its
//    terms name only constants declared before it.
//
// If every check passes, then by induction in file order the single-threaded check accepts
// the file too: when it reaches a declaration, the declarations before it are all admitted
// with the same records as were registered, the declaration names only those, so its check
// reads the same things and answers the same. That holds for what was admitted ahead of the
// checks too: it was admitted in its place in the file, against the records of the
// declarations before it and nothing later. The converse holds for the same reason. A
// parallel run therefore only ever concludes "accepted"; on anything else the caller checks
// the file again single-threaded, whose verdict and report are the reference.
public sealed partial class TypeChecker
{
    private CheckCancellation? _cancellation;

    /// <summary>The request every check of this checker obeys, if the caller gave one.</summary>
    private CheckCancellation? _stop;

    /// <summary>
    /// Lets another thread end what this checker is doing. Once the request is made, the running
    /// check and every later one throw <see cref="OperationCanceledException"/>, which is no
    /// verdict on any declaration.
    /// </summary>
    /// <remarks>For the checker that admits, before its first declaration.</remarks>
    public void StopWhen(CheckCancellation request)
    {
        ArgumentNullException.ThrowIfNull(request);
        if (_isFork || _cancellation is not null)
            throw new InvalidOperationException("Only the checker that admits is given a request to stop, once and before it begins.");
        _stop = _cancellation = request;
    }

    /// <summary>Whether this checker is a fork, which checks registered declarations only.</summary>
    private readonly bool _isFork;

    /// <summary>Whether this checker is a fork: it reads a frozen environment and arena.</summary>
    internal bool IsFork => _isFork;

    /// <summary>For a fork, which freeze of the environment it was made in (<see cref="Env.Freezes"/>),
    /// or -1 once its empty storage has been given to a later fork.</summary>
    private long _forkedInFreeze;

    /// <summary>Whether a fork has given up its empty storage to a later fork and may no longer be used.</summary>
    private bool _spent;

    /// <summary>For a fork, the checker it was forked from.</summary>
    private readonly TypeChecker? _forkOf;

    /// <summary>Order and trusted-builtin mask of the last accepted declaration checked by this fork.</summary>
    private int _lastForkOrder = -1;
    private uint _lastForkBuiltinsMask;

    /// <summary>
    /// The order of the declaration a fork is checking. A constant with this order or a
    /// greater one is the declaration itself or comes after it in the file, and does not
    /// exist for its check. No bound for a checker that is not a fork: its environment holds
    /// only what was admitted before.
    /// </summary>
    private int _visibleBelow = int.MaxValue;

    /// <summary>A constant that was admitted in full, or registered and since checked.</summary>
    private const byte StateChecked = 0;

    /// <summary>A registered constant whose check has been asked for and may be running.</summary>
    private const byte StateScheduled = 1;

    /// <summary>A registered constant whose check has not been asked for.</summary>
    private const byte StatePending = 2;

    /// <summary>
    /// For each constant, by its order, how far its check has come: one of the three states
    /// above. Null on a checker that never registered anything, where every constant in the
    /// environment was checked as it was admitted. A constant past the end was admitted in
    /// full.
    /// </summary>
    /// <remarks>
    /// Written by the checker that registers, on its own thread and only while no fork is in
    /// use; the forks of a round share the array and only read it.
    /// </remarks>
    private byte[]? _checkState;

    /// <summary>
    /// The least advanced state of a constant this checker may read: only checked ones for the
    /// checker that admits, and for a fork also the ones scheduled with the declaration it is
    /// checking.
    /// </summary>
    private byte _readableState = StateChecked;

    /// <summary>The terms of what was admitted ahead of the checks of what they can read, since
    /// those were last scheduled.</summary>
    private readonly List<ExprId> _aheadOfChecks = [];

    /// <summary>
    /// Until <see cref="EndAdmissionAhead"/>, lets the checker that admits read declarations
    /// that are registered and not yet checked, to admit in full what has these terms: an
    /// inductive family, a quotient constant or a built-in.
    /// </summary>
    /// <remarks>
    /// <para>
    /// The admission does what it would do on one thread: the environment holds the records
    /// before it in the file, the same ones. What it finds is worth nothing unless each
    /// of them is valid. That is decided by their own checks, all of which must pass before the
    /// caller reports the file as accepted.
    /// </para>
    /// <para>
    /// Against a declaration that is not valid an admission need not end. So it is stopped
    /// after the given time. The caller withdraws an attempt that did not succeed, for whatever
    /// reason, and begins again after <see cref="ScheduleCone"/>, which decides.
    /// </para>
    /// <para>
    /// A later check on this thread could meet what was admitted and has no such limit. The terms
    /// are therefore kept, and the next <see cref="ScheduleCone"/> starts from them as well:
    /// all they can read is checked first, in file order, before whatever names what was admitted.
    /// </para>
    /// </remarks>
    public void BeginAdmissionAhead(ReadOnlySpan<ExprId> terms, long milliseconds)
    {
        if (_isFork || _openAdmissions != 0 || !ReferenceEquals(_cancellation, _stop))
            throw new InvalidOperationException("Only the checker that admits does so ahead of the checks, one admission at a time.");
        ArgumentOutOfRangeException.ThrowIfNegative(milliseconds);
        if (_runIdle) EndRun();
        _aheadOfChecks.AddRange(terms);
        _cancellation = new CheckCancellation(milliseconds, _stop);
        _readableState = StatePending;
    }

    /// <summary>Ends what <see cref="BeginAdmissionAhead"/> began, however the admission went.</summary>
    public void EndAdmissionAhead()
    {
        if (_isFork) throw new InvalidOperationException("A fork admits nothing.");
        _readableState = StateChecked;
        _cancellation = _stop;
    }

    /// <summary>Whether something is being admitted ahead of the checks of what it can read.</summary>
    private bool AdmitsAhead => !_isFork && _readableState == StatePending;

#if DIESIS_V5
    // On a fork, the place from which on every built-in admitted so far is trusted, and
    // whether it last looked from there. None is admitted while forks are in use. On the
    // checker that admits, where one may be at any time, no place but the end of all.
    private readonly int _builtinsBefore = int.MaxValue;
    private bool _trustsAll;

    // No fewer than the constants in StatePending. Each one made pending adds one, and only
    // the step from pending to scheduled takes one away.
    private int _pendingAtMost;

    // What a fork's value checker is given to refuse unscheduled constants with. Nothing when
    // there are none: the environment is frozen, so none is registered while the fork is used.
    private readonly bool _nothingPending;
#endif

    /// <summary>How many registered constants have not been checked yet.</summary>
    public int UncheckedCount { get; private set; }

    /// <summary>
    /// The constant of this name, as the declaration being checked may see it: absent when it
    /// was declared at or after that declaration's place in the file.
    /// </summary>
    /// <remarks>
    /// Every read of a constant's type or value by reduction, inference and comparison comes
    /// through here, so this is where a registered declaration that has not been checked is
    /// kept from being used. The checker that admits reads only checked constants: whatever
    /// it admits in full is checked against valid declarations and nothing else, as it is on
    /// one thread. A fork reads those and the declarations scheduled in its own round, which
    /// other threads may still be checking (see <see cref="CheckRegistered"/>). Reading any
    /// other constant is refused with an exception that is not a verdict: the caller gives up
    /// the check on several threads.
    /// </remarks>
    private ConstantInfo? FindConstant(NameId name)
    {
        ConstantInfo? c = _env.Find(name);
        if (c is null || c.Order >= _visibleBelow)
        {
            // What was concluded from a constant's absence stops holding when it is declared,
            // so a declaration that asked about one keeps none of its terms (see OpenRun).
            _absentRead = true;
            return null;
        }
        if (_checkState is { } state && (uint)c.Order < (uint)state.Length && state[c.Order] > _readableState)
            ThrowUnreadable(name);
        return c;
    }

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowUnreadable(NameId name)
        => throw new InvalidOperationException(
            $"Constant #{name.Value} is registered and has not been checked, and a check was about to read it.");

    /// <summary>
    /// Sets a checker that is not a fork back to seeing the whole environment and trusting
    /// every built-in that was admitted.
    /// </summary>
    private void ViewEverything()
    {
        _visibleBelow = int.MaxValue;
        bool changed = false;
        for (int b = 0; b < BuiltinCount; b++)
        {
            bool trusted = _validatedAt[b] != int.MaxValue;
            if (_validated[b] == trusted) continue;
            _validated[b] = trusted;
            changed = true;
        }

        if (changed) RefreshTrustedBuiltins();
    }

    /// <summary>
    /// Sets a fork to the place in the file of the declaration with the given order: later
    /// constants do not exist, and a built-in is trusted only if it was admitted before.
    /// </summary>
    private void ViewAsOf(int order)
    {
        _visibleBelow = order;
#if DIESIS_V5
        // Most of a file lies after the last built-in, where a fork's view is that of the
        // declaration before.
        bool all = _isFork && order >= _builtinsBefore;
        if (all && _trustsAll) return;
        _trustsAll = all;
#endif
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

    internal uint BuiltinsMaskAsOf(int order)
    {
#if DIESIS_V5
        if (order >= _builtinsBefore) return _currentBuiltinsMask;
#endif
        uint mask = 0;
        for (int b = 0; b < BuiltinCount; b++)
            if (_validatedAt[b] != int.MaxValue && _validatedAt[b] <= order) mask |= 1u << b;
        return mask;
    }

    /// <summary>
    /// Closes any open fork run and rolls back its scratch before the parent arena and environment
    /// are thawed at the end of a parallel round.
    /// </summary>
    public void FinishFork()
    {
        if (_isFork && _runIdle) EndRun();
        _valueChecker?.TrimIfOversized();
#if DIESIS_V5
        _directChecker?.TrimIfOversized();
#endif
    }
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
        uint? hintHeight = null,
        bool awaited = false)
    {
        ArgumentNullException.ThrowIfNull(levelParams);
        if (_runIdle) EndRun();
        if (kind is not (ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque or ConstantKind.Axiom))
            throw new ArgumentOutOfRangeException(nameof(kind), kind,
                "Only definitions, theorems, opaque constants and axioms can be registered for a later check.");
        if (IsReservedName(name))
            throw new InvalidOperationException($"Name #{name.Value} is a built-in's and must be checked as it is admitted.");
        if (_openAdmissions != 0)
            throw new InvalidOperationException("A declaration is registered for a later check only between admissions.");
        if (_env.Contains(name))
            throw new TypeCheckException($"Constant #{name.Value} is already declared.");

        // Refused here and not at its check: from here on another thread's check may read the
        // declaration, and unfold it, before its own check has run.
        RefuseFreeVariables(type, value);

        uint height = HeightFor(kind, reducibility, type, value, hintHeight);
        var info = new ConstantInfo(kind, name, levelParams, type, value, reducibility, height);
        _env.Add(info);
        InvalidateEnvironmentCaches();

        // The terms of the file are all older than this, and none of them is ever rolled
        // back: the walk for what an admission reads remembers the ones it has been over,
        // until a withdrawal from the environment makes it forget them.
        if (_coneWalked is null && _coneWalkedInBranch is null)
        {
            // A branch reads few terms of a large base, so it has a set and not a bit for each.
            _coneTerms = _a.End;
            if (_branchOf is null) _coneWalked = new ulong[((long)_a.End + 63) / 64];
            else _coneWalkedInBranch = [];
        }

        if (_checkState is null || info.Order >= _checkState.Length)
            Array.Resize(ref _checkState, Math.Max(checked((info.Order + 1) * 2), 1024));
        _checkState[info.Order] = StatePending;
#if DIESIS_V5
        _pendingAtMost++;
#endif
        _registered.Add(info);
        if (awaited) _awaited.Add(info);
        UncheckedCount++;
        return info;
    }

    /// <summary>
    /// Makes room for a file of this many declarations and names before the first is registered.
    /// A file with more of either is checked the same way; its lists grow on the way.
    /// </summary>
    public void MakeRoomToRegister(int declarations, int names)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(declarations);
        ArgumentOutOfRangeException.ThrowIfNegative(names);
        _env.MakeRoom(names);
        _registered.EnsureCapacity(declarations);
        // A family has several constants. Each constant has a name of its own.
        int constants = (int)Math.Min(names, 2L * declarations);
        if (constants > (_checkState?.Length ?? 0)) Array.Resize(ref _checkState, constants);
    }

    /// <summary>Every declaration registered, in the order registered, which is file order.</summary>
    private readonly List<ConstantInfo> _registered = [];

    /// <summary>How many of <see cref="_registered"/>, from the first, are known to be
    /// scheduled or checked: <see cref="ScheduleRest"/> starts looking after them.</summary>
    private int _registeredScheduledUpTo;

    /// <summary>The declarations registered since the last admission that some admission can
    /// reach (<see cref="AdmissionCone"/>), in file order.</summary>
    private readonly List<ConstantInfo> _awaited = [];

    /// <summary>For each term of the file, by id, whether <see cref="ScheduleCone"/> has
    /// been over it since the last withdrawal from the environment.</summary>
    private ulong[]? _coneWalked;

    /// <summary>The same in a branch, by the ids of the terms it has been over.</summary>
    private HashSet<uint>? _coneWalkedInBranch;

    /// <summary>How many terms there were at the first registration. None of them is ever
    /// rolled back; the id of a later one can come to stand for another term.</summary>
    private long _coneTerms;

    private uint[] _coneWaiting = new uint[256];

    /// <summary>
    /// The registered declarations that a check of the given terms can read and that have not
    /// been checked or scheduled: the ones the terms name, the ones those name in their types
    /// and values, and so on. They are marked scheduled and returned in file order. The caller
    /// must have every one of them checked (<see cref="CheckRegistered"/>, on this checker or
    /// on forks followed by <see cref="ConfirmChecked"/>) before it admits what the terms
    /// belong to.
    /// </summary>
    /// <remarks>
    /// <para>
    /// A check reads its own terms, the constants they name, and through those constants'
    /// types and values the constants those name; nothing else. So this is everything an
    /// admission can reach, and usually more than it does read. It does not have to be exact
    /// for the admission to be safe: a registered declaration that was missed is refused when
    /// it is read (<see cref="FindConstant"/>).
    /// </para>
    /// <para>
    /// A term of the file is walked once in the whole run. When it was walked, every
    /// registered constant under it was scheduled, and it is checked before the caller goes
    /// on; a constant that was not yet declared then can only be named by a declaration that
    /// is not valid. A withdrawal from the environment frees names to be registered again,
    /// so after one every term is walked afresh.
    /// </para>
    /// <para>
    /// The declarations registered as awaited come first, all of them, also those that this
    /// admission does not reach. Which ones are awaited decides the order of the checks only.
    /// </para>
    /// </remarks>
    public List<ConstantInfo> ScheduleCone(ReadOnlySpan<ExprId> roots)
    {
        if (_isFork)
            throw new InvalidOperationException("A fork schedules nothing.");
        if (AdmitsAhead)
            throw new InvalidOperationException("Nothing is scheduled during an admission ahead of the checks.");
        if (_runIdle) EndRun();
#if DIESIS_V5
        _setRepeatsAside = false;
#endif

        var found = new List<ConstantInfo>();
        if (_checkState is null || UncheckedCount == 0) return found;

        // What was admitted ahead rests on declarations that are still to be checked.
        if (_aheadOfChecks.Count != 0)
        {
            _aheadOfChecks.AddRange(roots);
            roots = System.Runtime.InteropServices.CollectionsMarshal.AsSpan(_aheadOfChecks);
        }

        // All that some admission waits for goes before this one, needed by it or not. So the
        // checker that admits goes through places in the file that only ascend, and what it
        // has found stays good from one declaration to the next.
        foreach (ConstantInfo c in _awaited)
            if (Pending(c.Name) is { } due) found.Add(due);
        _awaited.Clear();
        int awaited = found.Count;

        ulong[] walked = _coneWalked ?? [];
        HashSet<uint>? walkedInBranch = _coneWalkedInBranch, walkedAbove = null;
        long walkedLimit = walkedInBranch is null ? (long)walked.Length * 64 : _coneTerms;
        // The terms still to be walked, from the first.
        uint[] waiting = _coneWaiting;
        if (waiting.Length < roots.Length) waiting = new uint[2 * roots.Length];
        int count = 0;
        foreach (ExprId root in roots) waiting[count++] = root.Value;
        _aheadOfChecks.Clear();

        while (count > 0)
        {
            uint id = waiting[--count];
            // One part of a term is walked at once and the others wait.
            while (true)
            {
                if (id < walkedLimit && walkedInBranch is not null)
                {
                    if (!walkedInBranch.Add(id)) break;
                }
                else if (id < walkedLimit)
                {
                    ref ulong word = ref walked[id >> 6];
                    ulong bit = 1UL << (int)(id & 63);
                    if ((word & bit) != 0) break;
                    word |= bit;
                }
                else if (!(walkedAbove ??= []).Add(id))
                {
                    break;
                }

                // No term adds more than two.
                if (count + 2 > waiting.Length) Array.Resize(ref waiting, 2 * waiting.Length);
                ref readonly Node node = ref _a[new ExprId(id)];
                if (node.Tag is ExprKind.App or ExprKind.Lam or ExprKind.ForallE)
                {
                    id = node.A;
                    waiting[count++] = node.B;
                }
                else if (node.Tag == ExprKind.LetE)
                {
                    id = node.A;
                    waiting[count++] = node.B;
                    waiting[count++] = node.C;
                }
                else if (node.Tag is ExprKind.Const or ExprKind.Proj)
                {
                    if (Pending(new NameId((int)node.A)) is { } named)
                    {
                        found.Add(named);
                        waiting[count++] = named.Type.Value;
                        if (named.Value is { } value) waiting[count++] = value.Value;
                    }
                    if (node.Tag == ExprKind.Const) break;
                    id = node.C;
                }
                else
                {
                    break;
                }
            }
        }

        // One large declaration does not keep its storage for the rest of the run.
        _coneWaiting = waiting.Length <= LevelSubstMemoRetainedSlots ? waiting : new uint[256];
        if (found.Count != awaited) found.Sort(static (x, y) => x.Order.CompareTo(y.Order));
#if DIESIS_V5
        if (found.Count != 0) _sharedChecks?.Prepare(_a, _env, found);
#endif
        return found;
    }

    // Marks as scheduled the declaration of that name, if it is waiting for its check.
    private ConstantInfo? Pending(NameId name)
    {
        ConstantInfo? c = name.IsNone ? null : _env.Find(name);
        if (c is null || c.Order >= _checkState!.Length || _checkState[c.Order] != StatePending) return null;
        _checkState[c.Order] = StateScheduled;
#if DIESIS_V5
        _pendingAtMost--;
#endif
        return c;
    }

    /// <summary>
    /// Marks as scheduled, and returns in file order, every registered declaration that has
    /// not been checked or scheduled: for the last round, which checks whatever no admission
    /// needed.
    /// </summary>
    /// <param name="releaseCheckers">
    /// Whether to drop the checkers of values at once. False when this checker checks at
    /// least the start of the round itself (see <see cref="ReleaseIdleCheckers"/>).
    /// </param>
    public List<ConstantInfo> ScheduleRest(bool releaseCheckers = true)
    {
#if DIESIS_V5
        _setRepeatsAside = false;
#endif
        return ScheduleAllThatIsLeft(releaseCheckers);
    }

    private List<ConstantInfo> ScheduleAllThatIsLeft(bool releaseCheckers)
    {
        if (_isFork)
            throw new InvalidOperationException("A fork schedules nothing.");
        if (_runIdle) EndRun();

        // Nearly all that were registered are still waiting where that is a large file.
        var found = new List<ConstantInfo>(Math.Min(UncheckedCount, _registered.Count - _registeredScheduledUpTo));
        for (int i = _registeredScheduledUpTo; i < _registered.Count; i++)
        {
            ConstantInfo c = _registered[i];
            if (_checkState![c.Order] != StatePending) continue;
            _checkState[c.Order] = StateScheduled;
#if DIESIS_V5
            _pendingAtMost--;
#endif
            found.Add(c);
        }

        _registeredScheduledUpTo = _registered.Count;
#if DIESIS_V5
        if (found.Count != 0 && !_setRepeatsAside) _sharedChecks?.Prepare(_a, _env, found);
#endif
        if (releaseCheckers && found.Count > 0) ReleaseIdleCheckers();
        return found;
    }

    /// <summary>
    /// <see cref="ScheduleRest(bool)"/> for a round that forks check from its start. Those with the type and value of an earlier one are scheduled too, but set
    /// aside: they are not in the list, and <see cref="ConfirmRepeats"/> settles them once
    /// everything in it has passed.
    /// </summary>
    /// <remarks>
    /// The conditions of a repeat are those of <c>FindCheckedTerms</c>. Whether the earlier one
    /// passes is not known here, and nothing rests on it before <see cref="ConfirmRepeats"/>.
    /// As the round is without repeats, its forks do not look for any. This checker reads
    /// confirmed declarations only and would refuse one set aside, so it can check none of them.
    /// </remarks>
    /// <param name="releaseCheckers">As for <see cref="ScheduleRest(bool)"/>.</param>
    /// <param name="onThreads">Runs the work on several threads and returns when all have ended it. Each sees
    /// what was written before, and this one then sees what they wrote. The round does not depend on it.</param>
    /// <param name="scheduled">Called once from this thread, when all that is written of the environment, the terms and the
    /// registered declarations until the forks are made is written.</param>
    public List<ConstantInfo> ScheduleRestWithoutRepeats(
        bool releaseCheckers = true, Action<Action<int>>? onThreads = null, Action? scheduled = null)
    {
        _repeatsAside.Clear();
#if DIESIS_V5
        if (!_isFork && MayAnswerRepeats)
        {
            _setRepeatsAside = true;
            List<ConstantInfo> all = ScheduleAllThatIsLeft(releaseCheckers);
            scheduled?.Invoke();
            // A file writes the terms of a declaration right before it. So most values are later
            // terms than all before them, and repeat none: those ascend, and are found again by
            // halving. The others, by their place among all registered, may be repeats.
            int registered = _registered.Count, highest = 0, next = 0;
            uint[] ascending = LargePages.NewArray<uint>(registered);
            int[] ascendingAt = LargePages.NewArray<int>(registered);
            var maybe = new List<(int Place, int Here)>();
            for (int i = 0; i < registered && next < all.Count; i++)
            {
                ConstantInfo c = _registered[i];
                int here = ReferenceEquals(c, all[next]) ? next++ : -1;
                if (c.Value is not { } value) continue;
                if (highest != 0 && value.Value <= ascending[highest - 1])
                {
                    maybe.Add((i, here));
                    continue;
                }
                ascending[highest] = value.Value;
                ascendingAt[highest++] = i;
            }

            // Of those that ascend at most one has the value. It was registered earlier, as all
            // later ones have higher values. Nothing is written here but originals, each place once.
            var originals = new ConstantInfo?[maybe.Count];
            const int together = 1 << 10;
            int taken = 0;
            void AmongAscending(int worker)
            {
                for (int from; (from = System.Threading.Interlocked.Add(ref taken, together) - together) < originals.Length;)
                    for (int k = from; k < Math.Min(from + together, originals.Length); k++)
                    {
                        ConstantInfo c = _registered[maybe[k].Place];
                        uint value = c.Value.GetValueOrDefault().Value;
                        // The first that is not below it. The highest of all is not.
                        int at = 0;
                        for (int end = highest - 1; at < end;)
                        {
                            int middle = (int)((uint)(at + end) >> 1);
                            if (ascending[middle] < value) at = middle + 1;
                            else end = middle;
                        }
                        if (ascending[at] == value && _registered[ascendingAt[at]] is var known && IsRepeat(c, known)) originals[k] = known;
                    }
            }
            if (onThreads is null || originals.Length <= together) AmongAscending(0);
            else onThreads(AmongAscending);

            // The rest by type and value, of those with both the last.
            var others = new Dictionary<(uint Type, uint Value), ConstantInfo>();
            int kept = 0, upTo = 0;
            Span<ConstantInfo> round = System.Runtime.InteropServices.CollectionsMarshal.AsSpan(all);
            for (int k = 0; k < originals.Length; k++)
            {
                ConstantInfo c = _registered[maybe[k].Place];
                if (originals[k] is not { } original)
                {
                    (uint, uint) terms = (c.Type.Value, c.Value.GetValueOrDefault().Value);
                    if (!others.TryGetValue(terms, out original!) || !IsRepeat(c, original))
                    {
                        others[terms] = c;
                        continue;
                    }
                }
                if (maybe[k].Here is >= 0 and int here)
                {
                    _repeatsAside.Add((c, original));
                    round[upTo..here].CopyTo(round[kept..]);
                    kept += here - upTo;
                    upTo = here + 1;
                }
            }
            round[upTo..].CopyTo(round[kept..]);
            all.RemoveRange(kept + round.Length - upTo, upTo - kept);
            return all;
        }
#endif
        return ScheduleRest(releaseCheckers);
    }

    /// <summary>
    /// Records that the declarations set aside are valid, after <see cref="ConfirmChecked"/>
    /// recorded it of all the others of their round: each asks what an earlier one asked, which
    /// has passed.
    /// </summary>
    public void ConfirmRepeats()
    {
        if (_runIdle) EndRun();
        if (_isFork || _a.IsFrozen || _env.IsFrozen)
            throw new InvalidOperationException(
                "Checks are confirmed on the checker that registered, once no fork is in use.");
        foreach ((ConstantInfo repeat, ConstantInfo original) in _repeatsAside)
        {
            if (!IsRepeat(repeat, original)
                || !ReferenceEquals(_env.Find(repeat.Name), repeat) || !ReferenceEquals(_env.Find(original.Name), original)
                || _checkState![original.Order] != StateChecked || _checkState[repeat.Order] != StateScheduled)
                throw new InvalidOperationException($"Constant #{repeat.Name.Value} repeats no declaration that was checked.");
            _checkState[repeat.Order] = StateChecked;
            UncheckedCount--;
#if DIESIS_V5
            RepeatedDeclarations++;
#endif
        }

        _repeatsAside.Clear();
    }

    // Another kind asks other questions, other parameters declare other universes, and a later
    // place in the file sees all that an earlier one saw.
    private static bool IsRepeat(ConstantInfo c, ConstantInfo earlier)
        => earlier.Order < c.Order && earlier.Kind == c.Kind && earlier.Type == c.Type
            && c.Value is not null && earlier.Value == c.Value
            && earlier.LevelParams.AsSpan().SequenceEqual(c.LevelParams);

    private readonly List<(ConstantInfo Repeat, ConstantInfo Original)> _repeatsAside = [];

#if DIESIS_V5
    // Whether the declarations scheduled last are without repeats. A fork has it from its parent.
    private bool _setRepeatsAside;
#endif

    /// <summary>
    /// Drops the idle value checkers of this checker, for when all admissions are finished
    /// and forks check the rest (counters are already transferred eagerly). They hold
    /// nothing but storage and what a session remembers: a later check makes new ones.
    /// </summary>
    public void ReleaseIdleCheckers()
    {
        if (_isFork)
            throw new InvalidOperationException("The checkers of a fork go with its storage to the next one.");
        if (_runIdle) EndRun();
#if DIESIS_V5
        _valueChecker?.Abandon();
        _valueChecker = null;
        _directChecker?.Abandon();
        _directChecker = null;
#endif
    }

    /// <summary>
    /// Records that forks of this checker checked the given scheduled declarations, every
    /// one of them, and that each check passed. Only then may this checker read them.
    /// </summary>
    /// <remarks>
    /// The forks cannot record it themselves: they share the record and only read it. This
    /// is the caller's statement, and the caller is the one that reports the file as accepted
    /// on the strength of the same checks.
    /// </remarks>
    public void ConfirmChecked(IReadOnlyList<ConstantInfo> checkedByForks)
    {
        ArgumentNullException.ThrowIfNull(checkedByForks);
        if (_runIdle) EndRun();
        if (_isFork || _a.IsFrozen || _env.IsFrozen)
            throw new InvalidOperationException(
                "Checks are confirmed on the checker that registered, once no fork is in use.");
        // A round is a list, and asking one for each element through the interface costs more
        // than what is done with it.
        if (checkedByForks is List<ConstantInfo> round)
            foreach (ConstantInfo c in System.Runtime.InteropServices.CollectionsMarshal.AsSpan(round)) ConfirmOne(c);
        else
            foreach (ConstantInfo c in checkedByForks) ConfirmOne(c);
    }

    private void ConfirmOne(ConstantInfo c)
    {
        byte[]? state = _checkState;
        if (state is null || (uint)c.Order >= (uint)state.Length
            || state[c.Order] != StateScheduled || !ReferenceEquals(_env.Find(c.Name), c))
            throw new InvalidOperationException($"Constant #{c.Name.Value} was not scheduled for a check.");
        state[c.Order] = StateChecked;
        UncheckedCount--;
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
    /// name is not yet known. The value kernel does not walk the terms first: it refuses such a
    /// name when it reads the constant (<c>ValueChecker.FindConstant</c>), and its sessions keep
    /// a judgment only for declarations that may see all it read. The constants reached through earlier ones need no test of their
    /// own: an earlier declaration passes the same test for what it names, or the run is not
    /// accepted.
    /// </para>
    /// <para>
    /// The test reads the terms and never a cache, so a type or an equality kept from another
    /// declaration (<see cref="_keptTypes"/>) cannot answer for a name it would have refused.
    /// </para>
    /// <para>
    /// The declaration must have been scheduled (<see cref="ScheduleCone"/>,
    /// <see cref="ScheduleRest"/>). On the checker that registered it, the check reads only
    /// declarations already checked, and passing it makes the declaration one of them. On a
    /// fork it may also read the declarations scheduled with it, which other threads may be
    /// checking at that moment or may have found invalid. Nothing is concluded from a check
    /// that read an invalid declaration, since the round then fails as a whole. Such a check
    /// is stopped by the invalid declaration's own: the earliest invalid declaration of a
    /// round is checked against valid ones only, as every check on one thread is, and its
    /// failure stops the other threads at their next step (<see cref="CheckCancellation"/>).
    /// </para>
    /// </remarks>
    public void CheckRegistered(ConstantInfo info)
    {
        ArgumentNullException.ThrowIfNull(info);
        if (!_isFork && _runIdle) EndRun();
        if (!ReferenceEquals(_env.Find(info.Name), info))
            throw new InvalidOperationException($"Constant #{info.Name.Value} is not registered in this environment.");
        if (_checkState is not { } state || info.Order >= state.Length || state[info.Order] != StateScheduled)
            throw new InvalidOperationException($"Constant #{info.Name.Value} was not scheduled for a check.");

        if (_isFork)
        {
            // A fork is of the environment as it was frozen for its round. After a thaw the
            // environment, the arena and the tables the fork shares may all have changed.
            if (!_env.IsFrozen || _env.Freezes != _forkedInFreeze)
                throw new InvalidOperationException(
                    "A fork checks declarations only while the environment stays frozen as it was when the fork was made.");
            CheckRegisteredAsOfItsPlace(info);
            return;
        }

        // On the checker that admits, between rounds. What it keeps from one declaration to
        // the next was found with the whole environment in view and is true of an
        // environment that only grows; this declaration is checked at an earlier place, so
        // none of it is carried into the check. Afterwards the checker sees everything again.
        if (_openAdmissions != 0 || _a.IsFrozen)
            throw new InvalidOperationException(
                "The checker that admits checks a registered declaration only between admissions and rounds.");
        DropKeptCaches();
        try
        {
            CheckRegisteredAsOfItsPlace(info);
        }
        finally
        {
            ViewEverything();
            DropKeptCaches();
        }

        _checkState![info.Order] = StateChecked;
        UncheckedCount--;
    }

#if DIESIS_V5
    /// <summary>
    /// <see cref="CheckRegistered"/> on a fork, for a round that is not in file order. False when the check
    /// took more than this many steps: then nothing is known about the declaration, and the
    /// caller must have it checked again without a limit.
    /// </summary>
    /// <remarks>
    /// Out of file order a fork can meet an invalid declaration before anybody has checked it,
    /// and against that one a check need not end. The limit is what ends it.
    /// </remarks>
    /// <param name="info">The declaration.</param>
    /// <param name="steps">The steps it may take.</param>
    /// <param name="anyPlace">Whether what was found for declarations further on in the file may be
    /// used. Only after <see cref="NamesOnlyEarlierConstants"/> of the checker this is a fork of.</param>
    public bool TryCheckRegistered(ConstantInfo info, long steps, bool anyPlace = false)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(steps);
        if (!_isFork || !UseValueChecker || _cancellation is null)
            throw new InvalidOperationException("Only a check of values on a fork that can be stopped can be put off.");
        ValueChecker checker = GetValueChecker();
        checker.StepsBeforePostponed = steps;
        checker.AnyPlace = anyPlace;
        try
        {
            CheckRegistered(info);
            return true;
        }
        catch (CheckPostponedException)
        {
            return false;
        }
        finally
        {
            checker.StepsBeforePostponed = long.MaxValue;
            checker.AnyPlace = false;
        }
    }

    /// <summary>
    /// Whether every registered declaration comes after all constants that its terms name, those
    /// that lead there through other declarations included. Read off the terms, without a cache.
    /// False also when it cannot be told this way.
    /// </summary>
    /// <remarks>
    /// The parts of a term have lower ids than the term. So a declaration names nothing that is not
    /// named by a term up to the last one of its own, and all of those are looked at: more
    /// than it needs, and right for a file that writes the terms of a declaration just before it.
    /// What it names was declared before it, and if that was registered the same holds for it. If it was
    /// admitted in full, that was done while no later constant existed.
    /// </remarks>
    public bool NamesOnlyEarlierConstants()
    {
        if (_isFork) throw new InvalidOperationException("A fork registers nothing.");
        int registered = _registered.Count;
        bool earlier = ReadNamesOnlyEarlier();
        Volatile.Write(ref _earlierOf, earlier ? registered : -1);
        return earlier;
    }

    // How many declarations were registered when all of them were found to name earlier constants
    // only, or -1. A fork takes no other word for it, as nothing it keeps says what it has read. One
    // that sees a constant declared since was registered since, so the number tells that too.
    private int _earlierOf = -1;

    /// <summary>Whether <see cref="NamesOnlyEarlierConstants"/> was found for all that is registered now
    /// by the checker that this one is a fork of.</summary>
    internal bool NamesOnlyEarlier
        => _forkOf is { } parent && Volatile.Read(ref parent._earlierOf) == parent._registered.Count;

    private bool ReadNamesOnlyEarlier()
    {
        uint covered = _a.NamingTerms(out ReadOnlySpan<uint> firstConstants, out ReadOnlySpan<uint> projections);
        if (covered != 0) return NamesOnlyEarlierConstants(firstConstants, projections, covered);
        ReadOnlySpan<Node> terms = MemoryMarshal.Cast<TermUnit, Node>(_a.LoadedNodes);
        int latest = -1, seen = 0;
        foreach (ConstantInfo c in _registered)
        {
            uint last = Math.Max(c.Type.Value, c.Value.GetValueOrDefault().Value);
            if (last >= (uint)_a.End) return false;
            last = TermNodes.Before(last);
            int loaded = (int)Math.Min(last + 1, (uint)terms.Length);
            if (loaded > seen)
            {
                if (!LatestNamed(terms[seen..loaded], ref latest)) return false;
                seen = loaded;
            }
            // The few that were made after the file was read.
            for (; seen <= (int)last; seen++)
                if (_a[TermNodes.Nth((uint)seen)] is { Tag: ExprKind.Const or ExprKind.Proj } named && !RaiseTo(in named, ref latest)) return false;
            if (latest >= c.Order) return false;
        }

        return true;
    }

    // The same from what the arena noted while it was loaded. Of all constants with one name the
    // first is looked at the earliest, so the others say nothing more.
    private bool NamesOnlyEarlierConstants(ReadOnlySpan<uint> firstConstants, ReadOnlySpan<uint> projections, uint covered)
    {
        // How many terms were looked at by the time a declaration was, by the declaration's place, and
        // then by any declaration up to that place. A constant may be named only past those.
        var reach = new uint[_registered.Count == 0 ? 0 : _env.NextOrder];
        uint looked = 0;
        foreach (ConstantInfo c in _registered)
        {
            uint last = Math.Max(c.Type.Value, c.Value.GetValueOrDefault().Value);
            if (last >= (uint)_a.End || (uint)c.Order >= (uint)reach.Length) return false;
            looked = Math.Max(looked, last + 1);
            reach[c.Order] = looked;
        }
        for (int i = 1; i < reach.Length; i++) reach[i] = Math.Max(reach[i], reach[i - 1]);

        for (int name = 0; name < firstConstants.Length; name++)
        {
            // Most names are no constant's.
            int zeros = firstConstants[name..].IndexOfAnyExcept(0u);
            if (zeros < 0) break;
            name += zeros;
            if (!NamedLateEnough(firstConstants[name] - 1, (uint)name, reach, looked)) return false;
        }
        foreach (uint id in projections)
            if (!NamedLateEnough(id, _a[new ExprId(id)].A, reach, looked)) return false;
        // The few that were made after the file was read.
        for (uint id = covered; id < looked; id += TermNodes.Step)
            if (_a[new ExprId(id)] is { Tag: ExprKind.Const or ExprKind.Proj } named && !NamedLateEnough(id, named.A, reach, looked)) return false;
        return true;
    }

    // Whether no declaration up to the constant with this name was looked at together with this
    // term, which names it. False if there is no such constant and any declaration was.
    private bool NamedLateEnough(uint id, uint name, uint[] reach, uint looked)
    {
        if (id >= looked) return true;
        if (_env.Find(new NameId((int)name)) is not { } c) return false;
        return (uint)c.Order >= (uint)reach.Length ? c.Order < 0 : reach[c.Order] <= id;
    }

    // Raises the place to that of the latest constant these terms name themselves. False if one
    // is not declared.
    internal bool LatestNamed(ReadOnlySpan<Node> terms, ref int latest)
    {
        int i = 0;
        if (Avx2.IsSupported && BitConverter.IsLittleEndian)
        {
            // Four terms are three vectors, and their first words, with the kind in the low byte, lie in
            // different even lanes: that of term t in lane 6t mod 8. The next four go into the odd ones.
            var low = Vector256.Create(0xFFu);
            var constant = Vector256.Create((uint)ExprKind.Const);
            var projection = Vector256.Create((uint)ExprKind.Proj);
            for (; i <= terms.Length - 8; i += 8)
            {
                ReadOnlySpan<uint> words = System.Runtime.InteropServices.MemoryMarshal.Cast<Node, uint>(terms.Slice(i, 8));
                Vector256<uint> later = FirstWordsOfFour(words[24..]);
                Vector256<uint> kinds = Avx2.Blend(FirstWordsOfFour(words), (later.AsUInt64() << 32).AsUInt32(), 0b1010_1010);
                kinds &= low;
                uint found = (Vector256.Equals(kinds, constant) | Vector256.Equals(kinds, projection)).ExtractMostSignificantBits();
                for (; found != 0; found &= found - 1)
                    if (!RaiseTo(terms[i + TermOfLane(System.Numerics.BitOperations.TrailingZeroCount(found))], ref latest)) return false;
            }
        }

        for (; i < terms.Length; i++)
            if (terms[i].Tag is ExprKind.Const or ExprKind.Proj && !RaiseTo(in terms[i], ref latest)) return false;
        return true;
    }

    // In the even lanes. What is in the others belongs to no kind.
    private static Vector256<uint> FirstWordsOfFour(ReadOnlySpan<uint> words)
        => Avx2.Blend(Avx2.Blend(Vector256.Create(words[..8]), Vector256.Create(words.Slice(8, 8)), 0b0001_0000), Vector256.Create(words.Slice(16, 8)), 0b0000_0100);

    // Lanes 0, 2, 4 and 6 hold the terms 0, 3, 2 and 1, and the lane after each the term four later.
    private static int TermOfLane(int lane) => (-(lane >> 1) & 3) + (lane & 1) * 4;

    private bool RaiseTo(in Node named, ref int latest)
    {
        if (_env.Find(new NameId((int)named.A)) is not { } c) return false;
        if (c.Order > latest) latest = c.Order;
        return true;
    }

    /// <summary>The place in the file from which on every built-in admitted so far is trusted.</summary>
    public int AllBuiltinsFrom
    {
        get
        {
            int last = 0;
            foreach (int at in _validatedAt)
                if (at != int.MaxValue) last = Math.Max(last, at);
            return last;
        }
    }
#endif

    private void CheckRegisteredAsOfItsPlace(ConstantInfo info)
    {
        if (UseValueChecker)
        {
            if (_runIdle) EndRun();
#if DIESIS_V5
            int place = -1;
            long seen = 0;
            SharedChecks? shared = _sharedChecks;
            if (!_setRepeatsAside && info.Value is { } stated && (shared is null
                ? FindCheckedTerms(info.Kind, info.LevelParams, info.Type, stated, info.Order, out place) is not null
                : MayAnswerRepeats && shared.Find(_env, info, stated, _checkState!, _readableState, out place, out seen)))
            {
                RepeatedDeclarations++;
                _valueTraverseSteps = 0;
                _lastUsedValueChecker = true;
                return;
            }
#endif
            ViewAsOf(info.Order);
            ValueChecker vc = GetValueChecker();
            long prevFuel = vc.FuelBurned;
            long prevRuns = vc.RunsOfDeclarations;
            long prevCont = vc.DeclarationsContinuingARun;
            ValueCheckerDeclarationsChecked++;
            if (!_isFork) RecordThreadValueCheckerOperations(1);
            try
            {
                vc.CheckDeclaration(
                    info.Kind, info.Name, info.LevelParams, info.Type, info.Value,
                    order: info.Order,
                    visibleBelow: info.Order,
                    builtinsMask: BuiltinsMaskAsOf(info.Order),
#if DIESIS_V5
                    checkState: _nothingPending ? null : _checkState,
#else
                    checkState: _checkState,
#endif
                    readableState: _readableState,
                    cancellation: _cancellation,
                    resourceBudget: _resourceBudget,
                    nat: _nat,
                    str: _str,
                    natName: NatName,
                    stringName: StringName);
            }
#if DIESIS_V5
            catch
            {
                ForgetCheckedTerms();
                shared?.Fail();
                throw;
            }
#endif
            finally
            {
                _valueTraverseSteps = vc.TraverseStepsThisDeclaration;
                _lastUsedValueChecker = true;
                FuelBurned += vc.FuelBurned - prevFuel;
                RunsOfDeclarations += vc.RunsOfDeclarations - prevRuns;
                DeclarationsContinuingARun += vc.DeclarationsContinuingARun - prevCont;
            }
#if DIESIS_V5
            if (place >= 0)
            {
                if (shared is null) EnterCheckedTerms(place, info.Name, info.LevelParams, info.Type, info.Value.GetValueOrDefault());
                else shared.Enter(place, seen, info, info.LevelParams);
            }
#endif
            RecordAcceptedWork(info.Name);
            return;
        }

        if (!_isFork)
        {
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
            _classicDepth++;
            try
            {
                CheckTypeAndValue(info.Kind, info.Name, info.Type, info.Value);
                RecordAcceptedWork(info.Name);
            }
            finally
            {
                _classicDepth--;
                long aR = GC.GetAllocatedBytesForCurrentThread();
                DiscardAllTermCaches();
                _a.RollbackTo(mark);
                AllocRollback += GC.GetAllocatedBytesForCurrentThread() - aR;
                AllocAddDeclaration += GC.GetAllocatedBytesForCurrentThread() - aTotal;
            }
            return;
        }

        uint builtinsMask = BuiltinsMaskAsOf(info.Order);
        bool orderAdvances = info.Order > _lastForkOrder && builtinsMask == _lastForkBuiltinsMask;
        bool canContinue = _runIdle && ForkRunTerms > 0 && RollbackScratchPerDeclaration
            && orderAdvances && ArenaIsAsTheRunLeftIt();

        if (!canContinue)
        {
            if (_runIdle) EndRun();
            if (!orderAdvances && _lastForkOrder >= 0) DropKeptCaches();
        }

        ViewAsOf(info.Order);
        ResetFuel(FuelPerDeclaration);
        try
        {
            CheckNoDuplicateLevelParams(info.LevelParams);
            CheckLevelParamsDeclared(info.LevelParams, info.Type);
            if (info.Value is { } declaredValue)
                CheckLevelParamsDeclared(info.LevelParams, declaredValue);

            RequireDeclaredBefore(info.Order, info.Type);
            if (info.Value is { } namedValue)
                RequireDeclaredBefore(info.Order, namedValue);
        }
        catch
        {
            if (_runIdle) EndRun();
            throw;
        }

        _absentRead = false;
        ExprArena.ArenaMark forkMark;
        if (canContinue)
        {
            _runIdle = false;
            _inRun = true;
            // Isolate negative definitional-equality entries and early-argument step budgets per
            // declaration, matching InvalidateEnvironmentCaches on the single-threaded run path.
            _declaration++;
            EmptySet(ref _argumentFailures);
            _earlyStepsSpent = 0;
            DeclarationsContinuingARun++;
            forkMark = _runMark;
        }
        else
        {
            bool mayKeep = ForkRunTerms > 0 && RollbackScratchPerDeclaration;
            if (mayKeep) DiscardAllTermCaches();
            forkMark = _a.Mark();
            _inRun = mayKeep;
            if (mayKeep) RunsOfDeclarations++;
        }

        bool keep = false;
        long forkAllocTotal = GC.GetAllocatedBytesForCurrentThread();
        _classicDepth++;
        try
        {
            CheckTypeAndValue(info.Kind, info.Name, info.Type, info.Value);
            RecordAcceptedWork(info.Name);
            _lastForkOrder = info.Order;
            _lastForkBuiltinsMask = builtinsMask;
            keep = _inRun && !_absentRead && _a.Count - forkMark.Nodes <= ForkRunTerms;
        }
        finally
        {
            _classicDepth--;
            _inRun = false;
            long aR = GC.GetAllocatedBytesForCurrentThread();
            if (keep)
            {
                LeaveRunIdle(forkMark);
            }
            else
            {
                DiscardAllTermCaches();
                _a.RollbackTo(forkMark);
                AllocRollback += GC.GetAllocatedBytesForCurrentThread() - aR;
            }
            AllocAddDeclaration += GC.GetAllocatedBytesForCurrentThread() - forkAllocTotal;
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
        _referenceSeen.EmptyAndTrim(LevelSubstMemoRetainedSlots);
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
                        RequireEarlier(order, _str?.CharOfNat ?? NameId.None);
                        RequireEarlier(order, _str?.StringOfList ?? NameId.None);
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
        ConstantInfo? c = name.IsNone ? null : _env.Find(name);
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
    public TypeChecker Fork(ExprArena arena, CheckCancellation? cancellation = null, TypeChecker? spent = null)
    {
        ArgumentNullException.ThrowIfNull(arena);
        if (_runIdle) EndRun();
        if (!arena.IsFork || !_a.IsFrozen || !_env.IsFrozen)
            throw new InvalidOperationException(
                "A checker is forked onto a fork of its arena, with the arena and the environment frozen.");
        if (_resourceBudget is not null)
            throw new InvalidOperationException(
                "A checker with a resource budget cannot be forked: the budget is not shared between threads.");
        if (_openAdmissions != 0)
            throw new InvalidOperationException("A checker cannot be forked while an admission is open.");
        // What is taken from a spent fork is not only empty storage: its value checker comes
        // with the environment it was made for and with what a session found there. A fork of
        // another checker would go on answering from that other environment.
        if (spent is not null && (!spent._isFork || spent._spent || !ReferenceEquals(spent._forkOf, this)))
            throw new ArgumentException(
                "Only a fork of this checker that has not already given up its storage can be reused.",
                nameof(spent));
        var fork = new TypeChecker(this, arena, cancellation);
        if (spent is not null) fork.TakeStorageOf(spent);
        return fork;
    }

    /// <summary>
    /// Clears and takes the empty backing arrays and memo containers of a finished fork from an
    /// earlier round so repeated rounds do not reallocate Gen 2 dictionaries, sets and stacks.
    /// Zero cached answers cross rounds, and the spent fork is permanently disabled.
    /// </summary>
    private void TakeStorageOf(TypeChecker spent)
    {
        spent.FinishFork();
        spent.DiscardAllTermCaches();
        spent.DropKeptCaches();

        for (int i = 0; i < spent._levelCheckCache.Length; i++)
        {
            ref LevelCheckSlot slot = ref spent._levelCheckCache[i];
            if (slot.SeenLevels.Count > LevelSubstMemoRetainedSlots) slot.SeenLevels = [];
            else slot.SeenLevels.Clear();
            slot.Params = null;
            slot.Epoch = -1;
        }
        if (spent._levelCheckStack.EnsureCapacity(0) > LevelSubstMemoRetainedSlots) spent._levelCheckStack = new Stack<ExprId>();
        else spent._levelCheckStack.Clear();
        if (spent._levelCheckLevelStack.EnsureCapacity(0) > LevelSubstMemoRetainedSlots) spent._levelCheckLevelStack = new Stack<LevelId>();
        else spent._levelCheckLevelStack.Clear();
        spent._referenceSeen.EmptyAndTrim(LevelSubstMemoRetainedSlots);
        if (spent._referenceStack.EnsureCapacity(0) > LevelSubstMemoRetainedSlots) spent._referenceStack = new Stack<ExprId>();
        else spent._referenceStack.Clear();
        spent._revArgs.Clear();
        if (spent._revArgs.Capacity > LocalContextTrimThreshold)
            spent._revArgs.Capacity = LocalContextRetentionLimit;

        _inferCache = spent._inferCache; spent._inferCache = [];
        _whnfCache = spent._whnfCache; spent._whnfCache = [];
        _whnfCoreCache = spent._whnfCoreCache; spent._whnfCoreCache = [];
        _defEqCache = spent._defEqCache; spent._defEqCache = [];
        _inferOnlyCache = spent._inferOnlyCache; spent._inferOnlyCache = [];
        _constLevelCache = spent._constLevelCache; spent._constLevelCache = [];
        _scratchConstTypes = spent._scratchConstTypes; spent._scratchConstTypes = [];
        _scopedLocals = spent._scopedLocals; spent._scopedLocals = [];
        _constTypeCache = spent._constTypeCache; spent._constTypeCache = [];
        _keptTypes = spent._keptTypes; spent._keptTypes = [];
        _keptEqualities = spent._keptEqualities; spent._keptEqualities = [];

        _argumentFailures = spent._argumentFailures; spent._argumentFailures = [];
        _unfoldHits = spent._unfoldHits; spent._unfoldHits = [];
        _projSeenOnce = spent._projSeenOnce; spent._projSeenOnce = [];
        _verifiedTerms = spent._verifiedTerms; spent._verifiedTerms = [];
        _constTypeHits = spent._constTypeHits; spent._constTypeHits = [];

        _fvarTypes = spent._fvarTypes; spent._fvarTypes = [];
        _revArgs = spent._revArgs; spent._revArgs = [];
        _spineStack = spent._spineStack; spent._spineStack = [];

        _levelSubstMemo = spent._levelSubstMemo; spent._levelSubstMemo = new TraversalMemo();
        _levelCheckCache = spent._levelCheckCache; spent._levelCheckCache = NewLevelCheckCache();
        _levelCheckNextSlot = 0;
        _levelCheckSeen = spent._levelCheckSeen; spent._levelCheckSeen = new TraversalMemo();
        _levelCheckGeneration = 0;
        _levelCheckStack = spent._levelCheckStack; spent._levelCheckStack = new Stack<ExprId>();
        _levelCheckLevelStack = spent._levelCheckLevelStack; spent._levelCheckLevelStack = new Stack<LevelId>();
        _referenceSeen = spent._referenceSeen; spent._referenceSeen = new TraversalMemo();
        _referenceStack = spent._referenceStack; spent._referenceStack = new Stack<ExprId>();

        _argStack = spent._argStack; spent._argStack = [];
        _envFrames = spent._envFrames; spent._envFrames = [];
        _envVals = spent._envVals; spent._envVals = [];
        _lEnvs = spent._lEnvs; spent._lEnvs = [];
        _lArgs = spent._lArgs; spent._lArgs = [];
        _iotaScratch = spent._iotaScratch; spent._iotaScratch = [];
        _matchStack = spent._matchStack; spent._matchStack = [];
        _bidirArgBuf = spent._bidirArgBuf; spent._bidirArgBuf = [];

        _keptEpoch = _a.Epoch;
        _keptTop = 0;

        if (spent._valueChecker is { } spentVc)
        {
            spent._valueChecker = null;
#if DIESIS_V5
            if (spent.ShortRounds != ShortRounds)
            {
                // Its tables have the size for the other kind of round. A new checker is made
                // when the first declaration asks for one.
                spentVc.Abandon();
            }
            else
#endif
            if (_lv.ReusedForkLevelsFrom(spent._lv))
            {
                spentVc.RebindForNextRound(this, _a, _lv);
                spentVc.SessionValueBudget = ValueSessionBudget;
                _valueChecker = spentVc;
            }
            else
            {
                ValueStore reused = spentVc.DetachStore();
                _valueChecker = new ValueChecker(this, _env, _a, _lv, reused)
                {
                    SessionValueBudget = ValueSessionBudget,
                };
            }
        }

        spent._spent = true;
        spent._forkedInFreeze = -1;
    }

    private TypeChecker(TypeChecker parent, ExprArena arena, CheckCancellation? cancellation)
    {
        _forkOf = parent;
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
        _ctorPages = parent._ctorPages;
        _recPages = parent._recPages;
        _inductives = parent._inductives;
        _structures = parent._structures;
        _structPages = parent._structPages;
        _reservedNames = parent._reservedNames;
        _builtinNames = parent._builtinNames;
        _validatedAt = parent._validatedAt;
#if DIESIS_V5
        _reservedMaxRaw = parent._reservedMaxRaw;
        _currentBuiltinsMask = parent._currentBuiltinsMask;
        _sharedChecks = parent._sharedChecks;
        _setRepeatsAside = parent._setRepeatsAside;
        _nothingPending = parent._pendingAtMost == 0;
        _builtinsBefore = 0;
        foreach (int at in parent._validatedAt)
            if (at != int.MaxValue) _builtinsBefore = Math.Max(_builtinsBefore, at);
#endif

        // Which built-ins are trusted is the fork's own, set for each declaration it checks
        // (ViewAsOf). Until then none is.
        _isFork = true;
        _forkedInFreeze = _env.Freezes;
        _visibleBelow = 0;

        // The record of what was checked is the parent's, read here and never written; a fork
        // may also read what was scheduled with the declaration it checks.
        _checkState = parent._checkState;
        _readableState = StateScheduled;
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
        MaskProofArguments = parent.MaskProofArguments;
        UseWhnfCoreCache = parent.UseWhnfCoreCache;
        UseConstLevelCache = parent.UseConstLevelCache;
        PolyCacheThreshold = parent.PolyCacheThreshold;
        UseScopedLocals = parent.UseScopedLocals;
        ForkRunTerms = parent.ForkRunTerms;
#if DIESIS_V5
        ValueRoom = parent.ValueRoom;
        ShortRounds = parent.ShortRounds;
        MakingRoomForTesting = parent.MakingRoomForTesting;
#endif
        UseValueChecker = parent.UseValueChecker;
        UseClosedBoolMachine = parent.UseClosedBoolMachine;
        ValueSessionBudget = parent.ForkRunTerms > 0
            ? Math.Max(1, parent.ForkRunTerms / 8)
            : (parent.ValueSessionBudget == 0 ? 0 : Math.Max(1, parent.ValueSessionBudget / 8));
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
        ScopedLocalReuses += fork.ScopedLocalReuses;
        RunsOfDeclarations += fork.RunsOfDeclarations;
        DeclarationsContinuingARun += fork.DeclarationsContinuingARun;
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
        ValueCheckerDeclarationsChecked += fork.ValueCheckerDeclarationsChecked;
#if DIESIS_V5
        RepeatedDeclarations += fork.RepeatedDeclarations;
#endif
        ValueCheckerDirectCalls += fork.ValueCheckerDirectCalls;
        if (!_isFork) RecordThreadValueCheckerOperations(fork.ValueCheckerOperations);
        SameHeadArgumentsEqual += fork.SameHeadArgumentsEqual;
        SameHeadArgumentsAbandoned += fork.SameHeadArgumentsAbandoned;
        ProofArgumentsNotCompared += fork.ProofArgumentsNotCompared;

        NoteAcceptedWork(fork.MaxTraverseStepsAccepted, fork.MaxTraverseStepsAcceptedName);
        NoteAcceptedWork(fork.SecondTraverseStepsAccepted, fork.SecondTraverseStepsAcceptedName);
    }
}
