// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;

namespace Diesis;

/// <summary>
/// Definitional equality, in the order of rules of Lean's own kernel.
/// </summary>
/// <remarks>
/// The procedure is not complete and its answers depend on the order in which it tries
/// things: which side is unfolded first decides whether a comparison ends in a few steps or
/// starts a computation that does not end. The order here follows <c>is_def_eq_core</c> and
/// <c>lazy_delta_reduction</c> of Lean 4.36, so that a file Lean checks quickly asks this
/// kernel the same questions in the same sequence.
/// </remarks>
internal sealed partial class TypeChecker
{
    /// <summary>An answer that may also be "not decided by this rule".</summary>
    private enum Verdict : byte
    {
        Unknown = 0,
        Equal = 1,
        Different = 2,
    }

    private static Verdict Decided(bool equal) => equal ? Verdict.Equal : Verdict.Different;

    /// <summary>
    /// The name of <c>eagerReduce</c>. An argument of that form asks for arithmetic on numerals
    /// to be computed while its type is compared, free variables or not.
    /// </summary>
    public NameId EagerReduce { get; set; } = NameId.Anonymous;

    private bool _eagerReduce;

    /// <summary>
    /// Pairs of applications whose arguments were compared to the end and not found equal, in
    /// this declaration: where two applications of one definition are first met
    /// (<see cref="SameDefinitionApplied"/>) or during lazy unfolding. Being here only spares
    /// a pair the same comparison again; it is never read as "different".
    /// </summary>
    private HashSet<(uint, uint)> _argumentFailures = [];

    // For b >= 2, b^n has at least n+1 bits. This can disprove a
    // comparison even when the exponent is too large for native reduction.
    private bool PowerExceedsLiteral(ExprId power, ExprId other)
    {
        if (_a.Kind(power) != ExprKind.App) return false;
        ExprId fn = _a.AppFn(power);
        return _a.Kind(fn) == ExprKind.App && IsConstant(_a.AppFn(fn), _nat!.Pow)
            && TryNatValue(_a.AppArg(power), out BigInteger exponent) && exponent > uint.MaxValue
            && TryNatValue(_a.AppArg(fn), out BigInteger radix) && radix > 1
            && TryNatValue(other, out BigInteger literal) && exponent >= literal.GetBitLength();
    }

    private bool IsDefEqBody(ExprId t, ExprId s)
    {
        Verdict quick = QuickIsDefEq(t, s);
        if (quick != Verdict.Unknown) return quick == Verdict.Equal;
        if (LeanProfile.Renovated && _nat is { Pow.IsNone: false }
            && (PowerExceedsLiteral(t, s) || PowerExceedsLiteral(s, t))) return false;

        if (SameDefinitionApplied(t, s) && ArgumentsEqualWithinSteps(t, s))
            return true;

        // Proofs by reflection end in `decide p = true`. A closed left side is evaluated
        // outright, which is far cheaper than unfolding it lazily against `true`.
        if (_nat is not null && (!_a.HasFVar(t) || _eagerReduce) && IsConstant(s, _nat.BoolTrue)
            && IsConstant(Whnf(t), _nat.BoolTrue))
            return true;

        if (LeanProfile.EarlyProofIrrelevance)
        {
            Verdict early = IsDefEqProofIrrelevant(t, s);
            if (early != Verdict.Unknown) return early == Verdict.Equal;
        }

        // No delta, and projections reduced only as far as that goes without delta: for
        // `a.i =?= b.i` comparing `a` with `b` first often avoids unfolding either.
        ExprId tn = WhnfCore(t, cheapProj: true);
        ExprId sn = WhnfCore(s, cheapProj: true);

        if (tn != t || sn != s)
        {
            quick = QuickIsDefEq(tn, sn);
            if (quick != Verdict.Unknown) return quick == Verdict.Equal;
        }

        if (!LeanProfile.EarlyProofIrrelevance)
        {
            Verdict irrelevant = IsDefEqProofIrrelevant(tn, sn);
            if (irrelevant != Verdict.Unknown) return irrelevant == Verdict.Equal;
        }

        Verdict lazy = LazyDeltaReduction(ref tn, ref sn);
        if (lazy != Verdict.Unknown) return lazy == Verdict.Equal;

        // Both heads are now stuck: nothing at either can be unfolded.
        if (_a.Kind(tn) == ExprKind.Const && _a.Kind(sn) == ExprKind.Const
            && _a.ConstName(tn) == _a.ConstName(sn)
            && LevelsEquiv(_a.ConstLevels(tn), _a.ConstLevels(sn)))
            return true;

        if (_a.Kind(tn) == ExprKind.Proj && _a.Kind(sn) == ExprKind.Proj
            && _a.ProjStruct(tn) == _a.ProjStruct(sn)
            && _a.ProjIndex(tn) == _a.ProjIndex(sn))
        {
            ExprId tc = _a.ProjExpr(tn);
            ExprId sc = _a.ProjExpr(sn);
            if (LazyDeltaProjReduction(ref tc, ref sc, _a.ProjStruct(tn), _a.ProjIndex(tn)))
                return true;
        }

        // Again, this time reducing projections with full normalisation of what they project.
        ExprId tnn = WhnfCore(tn);
        ExprId snn = WhnfCore(sn);
        if (tnn != tn || snn != sn)
            return IsDefEqCore(tnn, snn);

        if (IsDefEqApp(tn, sn)) return true;

        if (TryEtaExpansion(tn, sn) || TryEtaExpansion(sn, tn)) return true;

        if (LeanProfile.Renovated && (TryPartialRecursor(tn, sn) || TryPartialRecursor(sn, tn))) return true;
        if (TryEtaStruct(tn, sn) || TryEtaStruct(sn, tn)) return true;

        Verdict text = TryStringLitExpansion(tn, sn);
        if (text == Verdict.Unknown) text = TryStringLitExpansion(sn, tn);
        if (text != Verdict.Unknown) return text == Verdict.Equal;

        return IsDefEqUnitLike(tn, sn);
    }

    /// <summary>
    /// Whether two terms apply the very same definition or theorem, at the same universe
    /// levels, to the same number of arguments.
    /// </summary>
    /// <remarks>
    /// <para>
    /// For such a pair the arguments are compared before anything else is tried
    /// (<see cref="IsDefEqBody"/>). If they are equal one by one the terms are equal, by
    /// congruence, which is the rule <see cref="IsDefEqApp"/> applies last of all and which
    /// asks nothing of the terms beyond what it compares; so an answer of "equal" found this
    /// way is one the comparison could have reached anyway, and this only changes the order
    /// in which the rules are tried. If the arguments are not found equal, or the comparison
    /// takes more steps than the declaration has left for such comparisons
    /// (<see cref="EarlyArgumentSteps"/>), nothing is concluded and the comparison goes on as
    /// it would have.
    /// </para>
    /// <para>
    /// Lean's kernel makes this comparison too, but later and for fewer heads: after reducing
    /// both sides and after the proof-irrelevance test, and only for two applications of a
    /// definition of ordinary reducibility that it is about to unfold. Two things make the
    /// earlier place much cheaper on a library of mathematics. A comparison of two proofs,
    /// <c>thm a b =?= thm a' b'</c>, otherwise goes to the proof-irrelevance test, which
    /// instantiates the statement of the theorem twice and compares the two statements; and
    /// two applications of a reducible definition, <c>HAdd.hAdd α α α i x y</c> say, are
    /// otherwise both unfolded and their instances reduced before any argument is looked at.
    /// On the first 100,000 declarations of Mathlib, 113 s of 335 s of checking went to the
    /// proof-irrelevance test on 459,063 pairs of proofs, 458,292 of them equal.
    /// </para>
    /// <para>
    /// The head must be the same node, which for a constant means the same name and the same
    /// list of universe levels, and it must be a constant with a value this checker may
    /// unfold. Other equal heads (a local variable, a constructor, an axiom, a recursor) are
    /// left to the usual order: for those the arguments are compared in the end anyway unless
    /// an earlier rule settles the pair, and comparing them first was measured to cost more
    /// than it saved (one declaration of the prefix went from under 2 s to 11.9 s).
    /// </para>
    /// <para>
    /// The same comparison before reduction is in several checkers of the Lean Kernel Arena
    /// (nano-lean, sokonanoda, alien and others), each under a budget of steps of its own
    /// design.
    /// </para>
    /// </remarks>
    private bool SameDefinitionApplied(ExprId t, ExprId s)
    {
        if (_a.Kind(t) != ExprKind.App || _a.Kind(s) != ExprKind.App) return false;
        if (!_a.SameLeaf(_a.AppHead(t), _a.AppHead(s))) return false;
        if (DeltaTarget(t) is null) return false;

        while (_a.Kind(t) == ExprKind.App && _a.Kind(s) == ExprKind.App)
        {
            t = _a.AppFn(t);
            s = _a.AppFn(s);
        }

        return _a.Kind(t) != ExprKind.App && _a.Kind(s) != ExprKind.App;
    }

    /// <summary>
    /// How many steps one declaration may spend on comparisons of arguments made ahead of the
    /// usual order of rules (<see cref="SameDefinitionApplied"/>) that do not end in "equal".
    /// When they are spent, no more are made in that declaration, which from there on is
    /// checked with the rules in Lean's order.
    /// </summary>
    /// <remarks>
    /// <para>
    /// This is not a limit on what can be checked: it chooses between two routes to the same
    /// answer, and a comparison given up is made again by the rules in their usual order,
    /// with no ceiling. It is needed because the early route can be far the longer one. A
    /// reducible definition may throw most of an argument away, and comparing two large
    /// arguments that differ means unfolding everything in them before giving up, which
    /// Lean's order, unfolding the definition first, never starts. Without an allowance one
    /// declaration of con-leche (<c>ConLeche.defeqProjPair_shift</c>) took 294 s and ran out
    /// of stack, against under a second in Lean's order.
    /// </para>
    /// <para>
    /// The allowance is for the declaration and not for each comparison. An allowance for
    /// each comparison was tried first: a hard comparison that many others lead to is then
    /// started afresh and given up each time, and one declaration of cslib
    /// (<c>LinearMap.lTensor_tensor</c>) went from under 2 s to 55 s. With one allowance for
    /// the declaration, the early comparisons that settle nothing add at most the allowance
    /// to a declaration.
    /// </para>
    /// <para>
    /// An early comparison is also given up if the checker's recursion runs out of stack
    /// inside it, for the same reason: the usual order may not go as deep, and a comparison
    /// made only to save work must not be what stops a declaration.
    /// </para>
    /// <para>
    /// The value was measured, not reasoned out, and other values are defensible: on the
    /// first 100,000 declarations of Mathlib the steps taken fell from 2,048 to 131,072 and
    /// were level from there to 1,048,576. The measurements are in docs/performance.md, with
    /// those of an allowance in proportion to the declaration's other work, which needs no
    /// number and was slower. Zero makes no early comparison at all: the rules in Lean's
    /// order and nothing else.
    /// </para>
    /// </remarks>
    public long EarlyArgumentSteps { get; set; } = DefaultEarlyArgumentSteps;

    /// <inheritdoc cref="EarlyArgumentSteps"/>
    public const long DefaultEarlyArgumentSteps = 131_072;

    /// <summary>
    /// Steps this declaration has spent in early comparisons that did not end in "equal".
    /// </summary>
    private long _earlyStepsSpent;

    /// <summary>
    /// The count of steps (<see cref="FuelBurned"/>) past which the early comparison now
    /// running is given up; <see cref="long.MaxValue"/> when none is running.
    /// </summary>
    private long _earlyDeadline = long.MaxValue;

    /// <summary>Thrown by <see cref="Burn"/> to give up an early comparison of arguments.</summary>
    private sealed class EarlyComparisonAbandoned : Exception
    {
        public static readonly EarlyComparisonAbandoned Instance = new();

        private EarlyComparisonAbandoned()
            : base("An early comparison of arguments was given up; the usual order of rules decides.")
        {
        }
    }

    /// <summary>
    /// Compares the arguments of two applications of the same definition, within what is left
    /// of the declaration's allowance. True only when every pair was found equal.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Giving up is an exception thrown where steps are counted (<see cref="Burn"/>), when
    /// the steps or the stack run out, and caught here, by the outermost early comparison:
    /// one started inside another runs under the outer one's allowance and is given up with
    /// it. Nothing the exception passes on the way is left half done: the memos are written
    /// only when a comparison, reduction or inference has returned; the depth counters, the
    /// eager mode and the spine stack are restored by <c>finally</c> and <c>using</c>; and
    /// the local variables made under binders are never reused within a declaration.
    /// </para>
    /// <para>
    /// A pair whose arguments were compared to the end and not found equal is remembered, so
    /// that lazy unfolding does not compare them again; that is the comparison it would have
    /// made. A pair whose comparison was given up is not remembered: nothing was learnt about
    /// its arguments, and lazy unfolding makes its own comparison where Lean's does.
    /// </para>
    /// </remarks>
    private bool ArgumentsEqualWithinSteps(ExprId t, ExprId s)
    {
        (uint, uint) pair = OrderedPair(t, s);
        if (_argumentFailures.Contains(pair)) return false;

        if (_earlyDeadline != long.MaxValue)
        {
            // Inside another early comparison, and under its allowance.
            SameHeadArgumentChecks++;
            if (IsDefEqArgs(t, s))
            {
                SameHeadArgumentsEqual++;
                return true;
            }

            _argumentFailures.Add(pair);
            return false;
        }

        long left = EarlyArgumentSteps - _earlyStepsSpent;
        if (left <= 0) return false;

        SameHeadArgumentChecks++;
        long start = FuelBurned;
        _earlyDeadline = start > long.MaxValue - left ? long.MaxValue - 1 : start + left;

        bool equal;
        bool finished = true;
        try
        {
            equal = IsDefEqArgs(t, s);
        }
        catch (EarlyComparisonAbandoned)
        {
            SameHeadArgumentsAbandoned++;
            equal = false;
            finished = false;
        }
        finally
        {
            _earlyDeadline = long.MaxValue;
        }

        if (equal)
        {
            SameHeadArgumentsEqual++;
            return true;
        }

        _earlyStepsSpent += FuelBurned - start;
        if (finished) _argumentFailures.Add(pair);
        return false;
    }

    private bool IsConstant(ExprId e, NameId name)
        => _a.Kind(e) == ExprKind.Const && _a.ConstName(e) == name;

    /// <summary>The cases settled by looking at the two terms and no further.</summary>
    private Verdict QuickIsDefEq(ExprId t, ExprId s)
    {
        if (t == s) return Verdict.Equal;

        ExprKind kind = _a.Kind(t);
        if (kind != _a.Kind(s)) return Verdict.Unknown;

        return kind switch
        {
            ExprKind.Lam or ExprKind.ForallE => Decided(IsDefEqBinder(t, s)),
            ExprKind.Sort => Decided(_lv.Equiv(_a.SortLevel(t), _a.SortLevel(s), _levelStep)),
            ExprKind.Lit => Decided(LiteralsEqual(_a.Literal(t), _a.Literal(s))),
            _ => Verdict.Unknown,
        };
    }

    /// <summary>Any two proofs of the same proposition are equal.</summary>
    private Verdict IsDefEqProofIrrelevant(ExprId t, ExprId s)
    {
        ProofIrrelevanceChecks++;

        ExprId tType;
        try { tType = InferOnly(t); }
        catch (TypeCheckException) { return Verdict.Unknown; }

        if (!IsProp(tType)) return Verdict.Unknown;

        ExprId sType;
        try { sType = InferOnly(s); }
        catch (TypeCheckException) { return Verdict.Unknown; }

        return Decided(IsDefEq(tType, sType));
    }

    /// <summary>
    /// Unfolds definitions on either side, one step at a time, until the comparison is settled
    /// or neither head can be unfolded.
    /// </summary>
    private Verdict LazyDeltaReduction(ref ExprId tn, ref ExprId sn)
    {
        while (true)
        {
            Burn();

            Verdict offset = IsDefEqOffsetNat(tn, sn);
            if (offset != Verdict.Unknown) return offset;

            // Arithmetic is computed here only on closed terms. On an open term the operands
            // cannot both become numerals, and finding that out means normalising them.
            if (_nat is not null && ((!_a.HasFVar(tn) && !_a.HasFVar(sn)) || _eagerReduce))
            {
                if (TryNatOp(tn, out ExprId tv)) return Decided(IsDefEqCore(tv, sn));
                if (TryNatOp(sn, out ExprId sv)) return Decided(IsDefEqCore(tn, sv));
            }

            Verdict step = LazyDeltaReductionStep(ref tn, ref sn, out bool stuck);
            if (step != Verdict.Unknown) return step;
            if (stuck) return Verdict.Unknown;
        }
    }

    /// <summary>
    /// One step: unfold the side that should go first, then look for an easy answer.
    /// </summary>
    /// <param name="stuck">Set when neither head is a definition, so no step was taken.</param>
    private Verdict LazyDeltaReductionStep(ref ExprId tn, ref ExprId sn, out bool stuck)
    {
        stuck = false;

        ConstantInfo? dt = DeltaTarget(tn);
        ConstantInfo? ds = DeltaTarget(sn);

        if (dt is null && ds is null)
        {
            stuck = true;
            return Verdict.Unknown;
        }

        if (dt is not null && ds is null)
        {
            Verdict offset = CompareNatSums(tn, sn, dt);
            if (offset != Verdict.Unknown) return offset;
            // `expensive =?= inst.1 a`: reducing the projection is nearly always the cheaper
            // way forward than unfolding the other side again and again.
            if (TryUnfoldProjApp(sn, out ExprId sNew)) sn = sNew;
            else tn = WhnfCoreUnfoldedChain(dt, tn, null, sn);
        }
        else if (dt is null && ds is not null)
        {
            Verdict offset = CompareNatSums(tn, sn, ds);
            if (offset != Verdict.Unknown) return offset;
            if (TryUnfoldProjApp(tn, out ExprId tNew)) tn = tNew;
            else sn = WhnfCoreUnfoldedChain(ds, sn, null, tn);
        }
        else
        {
            int order = CompareHints(dt!, ds!);
            if (order < 0)
            {
                tn = WhnfCoreUnfoldedChain(dt!, tn, ds!, sn);
            }
            else if (order > 0)
            {
                sn = WhnfCoreUnfoldedChain(ds!, sn, dt!, tn);
            }
            else
            {
                // The same definition on both sides: equal arguments settle it without
                // unfolding anything.
                if (ReferenceEquals(dt, ds) && HintOf(dt!) == ReducibilityKind.Regular
                    && _a.Kind(tn) == ExprKind.App && _a.Kind(sn) == ExprKind.App)
                {
                    (uint, uint) pair = OrderedPair(tn, sn);
                    if (!_argumentFailures.Contains(pair))
                    {
                        if (LevelsEquiv(_a.ConstLevels(_a.AppHead(tn)), _a.ConstLevels(_a.AppHead(sn)))
                            && IsDefEqArgs(tn, sn))
                            return Verdict.Equal;

                        _argumentFailures.Add(pair);
                    }

                    Verdict offset = CompareNatSums(tn, sn, dt!);
                    if (offset != Verdict.Unknown) return offset;
                }

                tn = UnfoldAndReduce(dt!, tn);
                sn = UnfoldAndReduce(ds!, sn);
            }
        }

        return QuickIsDefEq(tn, sn);
    }

    private static (uint, uint) OrderedPair(ExprId a, ExprId b)
        => a.Value <= b.Value ? (a.Value, b.Value) : (b.Value, a.Value);

    /// <summary>The definition at the head of a term, when delta can unfold it.</summary>
    private ConstantInfo? DeltaTarget(ExprId e)
    {
        ExprId head = _a.AppHead(e);
        if (_a.Kind(head) != ExprKind.Const) return null;

        ConstantInfo? info = FindConstant(_a.ConstName(head));
        if (info is null || !info.IsDeltaCandidate) return null;
        return _a.ConstLevels(head).Length == info.LevelParams.Length ? info : null;
    }

    private ExprId UnfoldAndReduce(ConstantInfo definition, ExprId e)
    {
        if (_a.Kind(e) != ExprKind.App)
        {
            ExprId value = InstantiateConstLevels(definition, e);
            return WhnfCore(value, cheapProj: true);
        }

        return WhnfCoreUnfoldedChain(definition, e, null, default, allowChain: false);
    }

    /// <summary>A projection applied to arguments, when reducing it makes progress.</summary>
    private bool TryUnfoldProjApp(ExprId e, out ExprId reduced)
    {
        reduced = default;
        if (_a.Kind(_a.AppHead(e)) != ExprKind.Proj) return false;

        reduced = WhnfCore(e);
        return reduced != e;
    }

    /// <summary>
    /// The hint that orders unfolding. Only a definition carries one; a theorem counts as
    /// opaque, which puts it last.
    /// </summary>
    private static ReducibilityKind HintOf(ConstantInfo info)
        => info.Kind == ConstantKind.Definition ? info.Reducibility : ReducibilityKind.Opaque;

    /// <summary>
    /// Negative to unfold the first, positive to unfold the second, zero to unfold both.
    /// </summary>
    private static int CompareHints(ConstantInfo first, ConstantInfo second)
    {
        ReducibilityKind h1 = HintOf(first), h2 = HintOf(second);

        if (h1 == h2)
        {
            if (h1 != ReducibilityKind.Regular || first.Height == second.Height) return 0;
            return first.Height > second.Height ? -1 : 1;
        }

        if (h1 == ReducibilityKind.Opaque) return 1;
        if (h2 == ReducibilityKind.Opaque) return -1;
        return h1 == ReducibilityKind.Abbrev ? -1 : 1;
    }

    /// <summary>
    /// Compares arguments from the last to the first, heads not included. The callers have
    /// found the two heads to be the same constant at equivalent universe levels, so an
    /// argument that is a proof by the constant's own type is not compared
    /// (<see cref="ProofArgumentMask"/>).
    /// </summary>
    private bool IsDefEqArgs(ExprId t, ExprId s)
    {
        ulong mask = 0;
        int position = 0;
        if (_proofArgumentsMasked)
        {
            ExprId head = SpineHead(t, out position);
            mask = ProofArgumentMaskOf(head, _a.AppHead(s));
        }

        while (_a.Kind(t) == ExprKind.App && _a.Kind(s) == ExprKind.App)
        {
            position--;
            ExprId ta = _a.AppArg(t), sa = _a.AppArg(s);
            if (ta != sa)
            {
                if ((uint)position < 64 && ((mask >> position) & 1) != 0) ProofArgumentsNotCompared++;
                else if (!IsDefEq(ta, sa)) return false;
            }

            t = _a.AppFn(t);
            s = _a.AppFn(s);
        }

        return _a.Kind(t) != ExprKind.App && _a.Kind(s) != ExprKind.App;
    }

    /// <summary>Two applications with equal heads and equal arguments.</summary>
    private bool IsDefEqApp(ExprId t, ExprId s)
    {
        if (_a.Kind(t) != ExprKind.App || _a.Kind(s) != ExprKind.App) return false;

        using Spine ts = SpineOf(t);
        using Spine ss = SpineOf(s);
        if (ts.Count != ss.Count) return false;
        if (!IsDefEq(ts.Head, ss.Head)) return false;

        ulong mask = _proofArgumentsMasked ? ProofArgumentMaskOf(ts.Head, ss.Head) : 0;
        for (int i = 0; i < ts.Count; i++)
        {
            if (ts[i] == ss[i]) continue;
            if (i < 64 && ((mask >> i) & 1) != 0) ProofArgumentsNotCompared++;
            else if (!(LeanProfile.ProofMajorsAsWritten ? IsDefEq(ts[i], ss[i]) : IsDefEqBelowStuck(ts.Head, i, ts[i], ss[i]))) return false;
        }

        return true;
    }

    // An argument of two stuck calls. To see that the recursor is stuck Lean has read the projections in its major argument, and it
    // compares what they come to: (f p).1 and (f q).1 are equal, but not if only one of the two records computes.
    private bool IsDefEqBelowStuck(ExprId head, int position, ExprId t, ExprId s)
    {
        if ((_a.Kind(_a.AppHead(t)) == ExprKind.Proj || _a.Kind(_a.AppHead(s)) == ExprKind.Proj) && _a.Kind(head) == ExprKind.Const
            && FindRecursor(_a.ConstName(head)) is { } recursor && recursor.MajorPosition == position)
        {
            t = WhnfCore(t);
            s = WhnfCore(s);
        }
        return IsDefEq(t, s);
    }

    // ---- arguments that are proofs ---------------------------------------

    /// <summary>
    /// Whether an argument that is a proof by its constant's declared type is left out of a
    /// comparison of two applications of that constant. On only while a declaration's own
    /// type and value are checked (<see cref="CheckTypeAndValue"/>).
    /// </summary>
    private bool _proofArgumentsMasked;

    /// <summary>
    /// The switch for <see cref="ProofArgumentMask"/>. On by default; off, every argument is
    /// compared, as Lean does.
    /// </summary>
    public bool MaskProofArguments { get; set; } = true;

    /// <summary>
    /// Whether the declaration checked now leaves proofs uncompared: the switch is on, and no
    /// constant can take data out of a proof (<see cref="Env.LooksIntoProofs"/>).
    /// </summary>
    internal bool LeavesProofsUncompared => MaskProofArguments && !_env.LooksIntoProofs;

    // Whether two types that both equal a third can fail to be found equal themselves (ValueChecker.TypesNeedNotChain).
    private bool TypesNeedNotChain => !LeanProfile.Renovated || _env.LooksIntoProofs;

    // What stands for the variable of a let in its body. The variable has the type that is written and
    // unfolds to its value. The value will do if it has that very type. Otherwise (fun y : A => y) v has it.
    private ExprId ForLetVariable(ExprId type, ExprId value, ExprId body)
    {
        if (!TypesNeedNotChain || !_a.UsesBVar0(body)) return value;
        try
        {
            if (InferOnly(value) == type) return value;
        }
        catch (TypeCheckException) { }
        return _a.App(_a.Lam(NameId.Anonymous, type, _a.BVar(0)), value);
    }

    /// <summary>Pairs of differing arguments left uncompared because they are proofs.</summary>
    public long ProofArgumentsNotCompared { get; internal set; }

    /// <summary>The masks found so far, by constant. Emptied when a constant is withdrawn.</summary>
    private Dictionary<int, ulong> _proofArgumentMasks = [];

    /// <summary>
    /// The mask for two heads that are the same constant, and zero for any other pair.
    /// </summary>
    private ulong ProofArgumentMaskOf(ExprId head, ExprId otherHead)
    {
        if (_a.Kind(head) != ExprKind.Const || _a.Kind(otherHead) != ExprKind.Const) return 0;
        NameId name = _a.ConstName(head);
        if (name != _a.ConstName(otherHead)) return 0;

        if (_proofArgumentMasks.TryGetValue(name.Value, out ulong known)) return known;

        ConstantInfo? c = FindConstant(name);
        if (c is null) return 0;

        ulong mask = ProofArgumentMask(c.Type);
        _proofArgumentMasks[name.Value] = mask;
        return mask;
    }

    /// <summary>
    /// Which of a constant's first 64 arguments are proofs whatever they are applied to: bit
    /// <i>k</i> is set when the type's <i>k</i>-th binder, as written, has a domain that is
    /// visibly a proposition (<see cref="IsVisiblyAProposition"/>).
    /// </summary>
    /// <remarks>
    /// <para>
    /// Two applications <c>c a₁ … aₙ</c> and <c>c b₁ … bₙ</c> of one constant at equivalent
    /// universe levels, both well typed, are compared without comparing the pairs at the
    /// set positions. If every other pair is equal, so are these: going from the left, the
    /// arguments before position <i>k</i> are equal (compared, or equal by this same
    /// argument), so the two instances of the <i>k</i>-th domain are equal, and they are one
    /// proposition; <c>aₖ</c> and <c>bₖ</c> are then two proofs of it, which proof
    /// irrelevance makes equal. The conclusion is the one the proof-irrelevance rule gives
    /// for each such pair, without inferring the two types and comparing them.
    /// </para>
    /// <para>
    /// The test is syntactic and one-sided. A position is marked only when the domain as
    /// written in the constant's checked type is a proposition under every instantiation;
    /// anything else, and every position past the binders that are written, is compared as
    /// before.
    /// </para>
    /// </remarks>
    internal ulong ProofArgumentMask(ExprId type)
    {
        ulong mask = 0;
        ExprId cur = type;
        for (int k = 0; k < 64 && _a.Kind(cur) == ExprKind.ForallE; k++)
        {
            if (IsVisiblyAProposition(_a.BindingDomain(cur), type, k)) mask |= 1UL << k;
            cur = _a.BindingBody(cur);
        }

        return mask;
    }

    /// <summary>
    /// Whether <paramref name="domain"/>, the domain of binder <paramref name="outerCount"/>
    /// of the telescope <paramref name="telescope"/>, is <c>∀ xs, h ys</c> where <c>h ys</c>
    /// is a proposition by the declared type of <c>h</c> alone: <c>h</c> is a constant or a
    /// variable bound by an earlier binder (of the telescope or among <c>xs</c>), its type as
    /// written is exactly as many binders as there are <c>ys</c> followed by <c>Prop</c>.
    /// </summary>
    private bool IsVisiblyAProposition(ExprId domain, ExprId telescope, int outerCount)
    {
        ExprId body = domain;
        int inner = 0;
        while (_a.Kind(body) == ExprKind.ForallE)
        {
            body = _a.BindingBody(body);
            inner++;
        }

        ExprId head = SpineHead(body, out int argCount);
        switch (_a.Kind(head))
        {
            case ExprKind.Const:
            {
                ConstantInfo? c = FindConstant(_a.ConstName(head));
                ReadOnlySpan<LevelId> levels = _a.ConstLevels(head);
                return c is not null && levels.Length == c.LevelParams.Length
                       && EndsInPropAfter(c.Type, argCount, c.LevelParams, levels);
            }

            case ExprKind.BVar:
            {
                long index = _a.BVarIndex(head);
                ExprId binders;
                long position;
                if (index < inner)
                {
                    // Bound among xs: the binder `inner - 1 - index` of the domain itself.
                    binders = domain;
                    position = inner - 1 - index;
                }
                else
                {
                    // Bound by an earlier binder of the telescope.
                    binders = telescope;
                    position = outerCount - 1 - (index - inner);
                    if (position < 0) return false;
                }

                for (long i = 0; i < position; i++) binders = _a.BindingBody(binders);
                return EndsInPropAfter(_a.BindingDomain(binders), argCount, default, default);
            }

            default:
                return false;
        }
    }

    /// <summary>
    /// Whether a type as written is exactly <paramref name="binders"/> binders and then
    /// <c>Sort 0</c>, once <paramref name="parameters"/> stand for <paramref name="levels"/>.
    /// </summary>
    /// <remarks>
    /// The levels matter for wrappers such as <c>autoParam.{u} (α : Sort u) … : Sort u</c>.
    /// Applied at universe zero they are propositions, and structure fields use them
    /// for most of their laws.
    /// </remarks>
    private bool EndsInPropAfter(
        ExprId type, int binders, ReadOnlySpan<NameId> parameters, ReadOnlySpan<LevelId> levels)
    {
        for (int i = 0; i < binders; i++)
        {
            if (_a.Kind(type) != ExprKind.ForallE) return false;
            type = _a.BindingBody(type);
        }

        if (_a.Kind(type) != ExprKind.Sort) return false;
        LevelId level = _a.SortLevel(type);
        // imax u v is zero exactly when v is. Everything not decided here is left unmarked.
        while (_lv.Kind(level) == LevelKind.IMax) level = _lv.ChildB(level);
        if (_lv.Kind(level) == LevelKind.Param)
        {
            int at = parameters.IndexOf(_lv.ParamName(level));
            return at >= 0 && _lv.IsZero(levels[at]);
        }

        return _lv.IsZero(level);
    }

    // ---- numerals --------------------------------------------------------

    private bool IsNatZero(ExprId e)
    {
        if (IsConstant(e, _nat!.Zero)) return true;
        if (_a.Kind(e) != ExprKind.Lit) return false;

        LiteralValue lit = _a.Literal(e);
        return lit.Kind == LiteralKind.Nat && (lit.IsBig ? lit.AsBigInteger().IsZero : lit.Small == 0);
    }

    /// <summary>The predecessor of a term that is visibly a successor.</summary>
    private bool TryNatPredecessor(ExprId e, out ExprId predecessor)
    {
        predecessor = default;

        if (_a.Kind(e) == ExprKind.Lit)
        {
            LiteralValue lit = _a.Literal(e);
            if (lit.Kind != LiteralKind.Nat) return false;

            if (!lit.IsBig)
            {
                if (lit.Small == 0) return false;
                predecessor = _a.NatLit(lit.Small - 1);
                return true;
            }

            BigInteger value = lit.AsBigInteger();
            if (value.IsZero) return false;
            predecessor = _a.NatLit(value - 1);
            return true;
        }

        if (_a.Kind(e) == ExprKind.App && IsConstant(_a.AppFn(e), _nat!.Succ))
        {
            predecessor = _a.AppArg(e);
            return true;
        }

        return false;
    }

    /// <summary>
    /// Zero against zero, and successor against successor, where a numeral counts as both.
    /// </summary>
    private Verdict IsDefEqOffsetNat(ExprId t, ExprId s)
    {
        if (_nat is null) return Verdict.Unknown;

        if (IsNatZero(t) && IsNatZero(s)) return Verdict.Equal;

        if (TryNatPredecessor(t, out ExprId tp) && TryNatPredecessor(s, out ExprId sp))
            return Decided(IsDefEqCore(tp, sp));

        return Verdict.Unknown;
    }

    /// <summary>
    /// Compares two sums before <c>Nat.add</c> is unfolded, taking off all the successors both
    /// sides have at once.
    /// </summary>
    /// <remarks>
    /// By the zero and successor rules of the admitted <c>Nat.add</c>, <c>x + k</c> is <c>k</c>
    /// successors on <c>x</c>. <see cref="IsDefEqOffsetNat"/> would take them off one at a time,
    /// each time through the whole recursion, and reach this same verdict, so it is final both
    /// ways.
    /// </remarks>
    private Verdict CompareNatSums(ExprId t, ExprId s, ConstantInfo unfolded)
    {
        if (_nat is null || _nat.Add.IsNone || unfolded.Name != _nat.Add
            || !TryNatSum(t, out ExprId? tBase, out BigInteger tCount)
            || !TryNatSum(s, out ExprId? sBase, out BigInteger sCount))
            return Verdict.Unknown;

        // Two numerals are arithmetic, which the caller computes on closed terms or in eager
        // mode only, as Lean does.
        if ((tBase is not { } t0 || TryNatValue(t0, out _)) && (sBase is not { } s0 || TryNatValue(s0, out _)))
            return Verdict.Unknown;

        BigInteger common = BigInteger.Min(tCount, sCount);
        // With nothing in common only a sum with zero can still take a step.
        if (common.IsZero && !(tCount.IsZero && tBase is not null) && !(sCount.IsZero && sBase is not null))
            return Verdict.Unknown;
        // Unfolding the sum shows a recursion in progress as it stands. A smaller sum would
        // only meet it one successor further down.
        if ((tCount > common && IsRecursionInProgress(sBase)) || (sCount > common && IsRecursionInProgress(tBase)))
            return Verdict.Unknown;
        return Decided(IsDefEqCore(NatSum(tBase, tCount - common), NatSum(sBase, sCount - common)));
    }

    /// <summary>
    /// Whether a term is a recursor call or a projection from a record of recursive results,
    /// which is what unfolding a recursive sum leaves.
    /// </summary>
    private bool IsRecursionInProgress(ExprId? e)
    {
        if (e is not { } term) return false;
        ExprId head = _a.AppHead(term);
        return _a.Kind(head) == ExprKind.Proj
            || (_a.Kind(head) == ExprKind.Const && FindRecursor(_a.ConstName(head)) is not null);
    }

    /// <summary>
    /// Reads a numeral, a successor, or a sum whose second operand is a numeral as a count of
    /// successors on a base. A numeral has no base.
    /// </summary>
    private bool TryNatSum(ExprId e, out ExprId? baseTerm, out BigInteger count)
    {
        baseTerm = null;
        if (TryNatValue(e, out count)) return true;
        if (_a.Kind(e) != ExprKind.App) return false;

        ExprId fn = _a.AppFn(e);
        if (IsConstant(fn, _nat!.Succ))
        {
            baseTerm = _a.AppArg(e);
            count = BigInteger.One;
            return true;
        }

        if (_a.Kind(fn) != ExprKind.App || !IsConstant(_a.AppFn(fn), _nat.Add)) return false;
        baseTerm = _a.AppArg(fn);
        return TryNatValue(Whnf(_a.AppArg(e)), out count);
    }

    private ExprId NatSum(ExprId? baseTerm, BigInteger count)
    {
        if (baseTerm is not { } term) return _a.NatLit(count);
        return count.IsZero ? term
            : _a.App(_a.App(_a.Const(_nat!.Add, ReadOnlySpan<LevelId>.Empty), term), _a.NatLit(count));
    }

    // ---- projections -----------------------------------------------------

    /// <summary>
    /// <c>t.i =?= s.i</c>: unfold the two projected terms lazily, and compare the fields
    /// themselves once both have become constructor applications.
    /// </summary>
    private bool LazyDeltaProjReduction(ref ExprId tn, ref ExprId sn, NameId structName, uint index)
    {
        while (true)
        {
            Burn();

            Verdict step = LazyDeltaReductionStep(ref tn, ref sn, out bool stuck);
            if (step == Verdict.Equal) return true;
            if (step == Verdict.Unknown && !stuck) continue;

            if (TryConstructorField(tn, structName, index, out ExprId tf)
                && TryConstructorField(sn, structName, index, out ExprId sf))
                return IsDefEqCore(tf, sf);

            return IsDefEqCore(tn, sn);
        }
    }

    /// <summary>
    /// Field <paramref name="index"/> of a saturated constructor application of the structure
    /// <paramref name="structName"/>, as Lean's <c>reduce_proj_core</c>.
    /// </summary>
    private bool TryConstructorField(ExprId e, NameId structName, uint index, out ExprId field)
    {
        field = default;

        // A string literal is a `String.mk` application in disguise. Without this, projecting
        // its field — which is how `String.toByteArray` reduces — is stuck on a normal form.
        // Reduced again afterwards because `String.mk` is a definition over the real
        // constructor, not the constructor itself.
        if (TryExpandStrLit(e, out ExprId asConstructor)) e = Whnf(asConstructor);

        // Head first, arguments only once the head is known to be the right constructor.
        ExprId head = SpineHead(e, out int argCount);
        if (_a.Kind(head) != ExprKind.Const) return false;

        // A constructor of another type is not projected: the index means a field of
        // `structName` only. Only an ill-typed projection gets here.
        ConstructorMeta? meta = FindConstructor(_a.ConstName(head));
        if (meta is null || meta.InductiveName != structName
            || argCount != meta.NumParams + meta.NumFields || index >= meta.NumFields)
            return false;

        using Spine spine = SpineOf(e);
        field = spine[(int)(meta.NumParams + index)];
        return true;
    }

    // ---- eta -------------------------------------------------------------

    /// <summary><c>fun x => b</c> against a term of function type, which is expanded.</summary>
    private bool TryEtaExpansion(ExprId t, ExprId s)
    {
        if (_a.Kind(t) != ExprKind.Lam || _a.Kind(s) == ExprKind.Lam) return false;
        return TryEtaExpand(s, out ExprId expanded) && IsDefEq(t, expanded);
    }

    /// <summary>
    /// <c>t =?= mk a₁ … aₙ</c> for a structure without recursion: the types agree and each
    /// <c>t.i</c> equals <c>aᵢ</c>.
    /// </summary>
    /// <remarks>
    /// Never reached for proofs: proof irrelevance has already answered for them, one way or
    /// the other.
    /// </remarks>
    private bool TryEtaStruct(ExprId t, ExprId s)
    {
        ExprId head = SpineHead(s, out int argCount);
        if (_a.Kind(head) != ExprKind.Const) return false;

        ConstructorMeta? meta = FindConstructor(_a.ConstName(head));
        if (meta is null) return false;
        uint arity = meta.NumParams + meta.NumFields;
        if (argCount > arity || (argCount < arity && !LeanProfile.PartialStructureEta)) return false;
        if (!TryEtaStructureConstructor(meta.InductiveName, out NameId sole) || sole != meta.Name)
            return false;

        ExprId type;
        try
        {
            ExprId otherType = InferOnly(t);
            type = InferOnly(s);
            if (!IsDefEq(otherType, type)) return false;
        }
        catch (TypeCheckException) { return false; }

        if (argCount == arity) return FieldsEqual(t, s, meta);

        // Lean 4.37 compares a partial constructor at the same fresh arguments as its
        // counterpart. Check the function types first, even when there are no fields.
        uint outerScope = _scopeTop;
        try
        {
            for (; argCount < arity; argCount++)
            {
                if (_a.Kind(type) != ExprKind.ForallE) return false;
                ExprId local = PushScoped(_a.BindingDomain(type));
                t = _a.App(t, local);
                s = _a.App(s, local);
                type = Subst.Instantiate1(_a, _a.BindingBody(type), local);
            }
            return FieldsEqual(t, s, meta);
        }
        finally { _scopeTop = outerScope; }
    }

    private bool FieldsEqual(ExprId t, ExprId s, ConstructorMeta meta)
    {
        using Spine spine = SpineOf(s);
        for (uint i = 0; i < meta.NumFields; i++)
        {
            ExprId projection = _a.Proj(meta.InductiveName, i, t);
            if (!IsDefEq(projection, spine[(int)(meta.NumParams + i)])) return false;
        }

        return true;
    }

    /// <summary>A string literal against <c>String.ofList …</c>, which the literal is expanded to.</summary>
    private Verdict TryStringLitExpansion(ExprId t, ExprId s)
    {
        if (_str is null || _a.Kind(s) != ExprKind.App || !IsConstant(_a.AppFn(s), _str.StringOfList))
            return Verdict.Unknown;
        if (!TryExpandStrLit(t, out ExprId expanded)) return Verdict.Unknown;

        return Decided(IsDefEqCore(Whnf(expanded), s));
    }
}
