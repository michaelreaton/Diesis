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
public sealed partial class TypeChecker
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

    /// <summary>Pairs whose arguments were compared and found different during lazy unfolding.</summary>
    private HashSet<(uint, uint)> _argumentFailures = [];

    private bool IsDefEqBody(ExprId t, ExprId s)
    {
        Verdict quick = QuickIsDefEq(t, s);
        if (quick != Verdict.Unknown) return quick == Verdict.Equal;

        // Proofs by reflection end in `decide p = true`. A closed left side is evaluated
        // outright, which is far cheaper than unfolding it lazily against `true`.
        if (_nat is not null && (!_a.HasFVar(t) || _eagerReduce) && IsConstant(s, _nat.BoolTrue)
            && IsConstant(Whnf(t), _nat.BoolTrue))
            return true;

        // No delta, and projections reduced only as far as that goes without delta: for
        // `a.i =?= b.i` comparing `a` with `b` first often avoids unfolding either.
        ExprId tn = WhnfCore(t, cheapProj: true);
        ExprId sn = WhnfCore(s, cheapProj: true);

        if (tn != t || sn != s)
        {
            quick = QuickIsDefEq(tn, sn);
            if (quick != Verdict.Unknown) return quick == Verdict.Equal;
        }

        Verdict irrelevant = IsDefEqProofIrrelevant(tn, sn);
        if (irrelevant != Verdict.Unknown) return irrelevant == Verdict.Equal;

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

        if (TryEtaStruct(tn, sn) || TryEtaStruct(sn, tn)) return true;

        Verdict text = TryStringLitExpansion(tn, sn);
        if (text == Verdict.Unknown) text = TryStringLitExpansion(sn, tn);
        if (text != Verdict.Unknown) return text == Verdict.Equal;

        return IsDefEqUnitLike(tn, sn);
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
            // `expensive =?= inst.1 a`: reducing the projection is nearly always the cheaper
            // way forward than unfolding the other side again and again.
            if (TryUnfoldProjApp(sn, out ExprId sNew)) sn = sNew;
            else tn = UnfoldAndReduce(dt, tn);
        }
        else if (dt is null && ds is not null)
        {
            if (TryUnfoldProjApp(tn, out ExprId tNew)) tn = tNew;
            else sn = UnfoldAndReduce(ds, sn);
        }
        else
        {
            int order = CompareHints(dt!, ds!);
            if (order < 0)
            {
                tn = UnfoldAndReduce(dt!, tn);
            }
            else if (order > 0)
            {
                sn = UnfoldAndReduce(ds!, sn);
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
                        if (LevelsEquiv(_a.ConstLevels(HeadOf(tn)), _a.ConstLevels(HeadOf(sn)))
                            && IsDefEqArgs(tn, sn))
                            return Verdict.Equal;

                        _argumentFailures.Add(pair);
                    }
                }

                tn = UnfoldAndReduce(dt!, tn);
                sn = UnfoldAndReduce(ds!, sn);
            }
        }

        return QuickIsDefEq(tn, sn);
    }

    private static (uint, uint) OrderedPair(ExprId a, ExprId b)
        => a.Value <= b.Value ? (a.Value, b.Value) : (b.Value, a.Value);

    private ExprId HeadOf(ExprId e)
    {
        while (_a.Kind(e) == ExprKind.App) e = _a.AppFn(e);
        return e;
    }

    /// <summary>The definition at the head of a term, when delta can unfold it.</summary>
    private ConstantInfo? DeltaTarget(ExprId e)
    {
        ExprId head = HeadOf(e);
        if (_a.Kind(head) != ExprKind.Const) return null;

        ConstantInfo? info = _env.Find(_a.ConstName(head));
        if (info is null || !info.IsDeltaCandidate) return null;
        return _a.ConstLevels(head).Length == info.LevelParams.Length ? info : null;
    }

    private ExprId UnfoldAndReduce(ConstantInfo definition, ExprId e)
    {
        using Spine spine = SpineOf(e);
        ExprId value = InstantiateConstLevels(definition, spine.Head);
        return WhnfCore(Rebuild(value, in spine, 0), cheapProj: true);
    }

    /// <summary>A projection applied to arguments, when reducing it makes progress.</summary>
    private bool TryUnfoldProjApp(ExprId e, out ExprId reduced)
    {
        reduced = default;
        if (_a.Kind(HeadOf(e)) != ExprKind.Proj) return false;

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

    /// <summary>Compares arguments from the last to the first, heads not included.</summary>
    private bool IsDefEqArgs(ExprId t, ExprId s)
    {
        while (_a.Kind(t) == ExprKind.App && _a.Kind(s) == ExprKind.App)
        {
            if (!IsDefEq(_a.AppArg(t), _a.AppArg(s))) return false;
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

        for (int i = 0; i < ts.Count; i++)
            if (!IsDefEq(ts[i], ss[i])) return false;
        return true;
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
        if (meta is null || argCount != meta.NumParams + meta.NumFields) return false;
        if (!TryEtaStructureConstructor(meta.InductiveName, out NameId sole) || sole != meta.Name)
            return false;

        try
        {
            if (!IsDefEq(InferOnly(t), InferOnly(s))) return false;
        }
        catch (TypeCheckException) { return false; }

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
