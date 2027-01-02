// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;

namespace Diesis.Ref;

/// <summary>
/// A deliberately naive kernel, for cross-checking the fast one.
/// </summary>
/// <remarks>
/// <para>
/// Every optimization in <see cref="TypeChecker"/> is a place a bug can hide: memoized
/// results that outlive their environment, a lazy-delta heuristic that unfolds the wrong
/// side, accelerated arithmetic standing in for a definition. None of those can be caught by
/// checking a library, because a library exercises the fast paths <em>by definition</em> —
/// if the memo is wrong, the wrong answer is simply what you get.
/// </para>
/// <para>
/// So this implementation has none of them. No caches. No lazy delta: both sides are
/// normalized fully before being compared. No literal acceleration: numerals become
/// constructors. Roughly a tenth the length and far slower, and its only job is to disagree.
/// </para>
/// <para>
/// What it shares with the fast kernel is term storage and the metadata derived from
/// inductive declarations — those are data, not strategy, and duplicating them would test
/// the copy rather than the kernel. What it cannot catch is a shared misunderstanding of the
/// type theory: same authors, same reading of the same documents. Only comparison with
/// genuinely independent implementations can.
/// </para>
/// </remarks>
internal sealed class RefChecker(Env env, ExprArena arena, TypeChecker metadata)
{
    private readonly Env _env = env ?? throw new ArgumentNullException(nameof(env));
    private readonly ExprArena _a = arena ?? throw new ArgumentNullException(nameof(arena));
    private readonly LevelArena _lv = arena.Levels;
    private readonly TypeChecker _meta = metadata ?? throw new ArgumentNullException(nameof(metadata));

    private readonly List<ExprId> _fvarTypes = [];
    private long _fuel = TypeChecker.NoLimit;
    private Action? _levelStep;
    private Action LevelStep => _levelStep ??= BurnLevel;

    /// <summary>
    /// Starts the step count afresh. There is no ceiling unless one is given, as in the fast
    /// kernel (<see cref="TypeChecker.NoLimit"/>); a caller that wants a question cut short
    /// passes the number of steps it is willing to spend.
    /// </summary>
    public void ResetFuel(long fuel = TypeChecker.NoLimit)
    {
        _fuel = fuel;
        Steps = 0;
    }

    /// <summary>The steps taken since the step count was last started afresh.</summary>
    public long Steps { get; private set; }

    private void Burn()
    {
        // Everything here recurses on the thread's stack; see the same check in the fast kernel.
        if (!System.Runtime.CompilerServices.RuntimeHelpers.TryEnsureSufficientExecutionStack())
            throw new BudgetExceededException("The reference kernel ran out of stack space.");

        Steps++;
        if (--_fuel < 0) throw new BudgetExceededException("The reference kernel reached the step ceiling it was given.");
    }

    /// <summary>Charged for each step of universe level work, against the same ceiling.</summary>
    private void BurnLevel()
    {
        Steps++;
        if (--_fuel < 0) throw new BudgetExceededException("The reference kernel reached the step ceiling it was given.");
    }

    private ExprId PushLocal(ExprId type)
    {
        var id = (uint)_fvarTypes.Count;
        _fvarTypes.Add(type);
        return _a.FVar(id);
    }

    // ---- reduction -------------------------------------------------------

    private (ExprId Head, List<ExprId> Args) Spine(ExprId e)
    {
        var args = new List<ExprId>();
        while (_a.Kind(e) == ExprKind.App) { args.Add(_a.AppArg(e)); e = _a.AppFn(e); }
        args.Reverse();
        return (e, args);
    }

    private ExprId Apply(ExprId f, List<ExprId> args, int from = 0)
    {
        for (int i = from; i < args.Count; i++) f = _a.App(f, args[i]);
        return f;
    }

    /// <summary>Weak head normal form, recomputed from scratch every time.</summary>
    public ExprId Whnf(ExprId e)
    {
        while (true)
        {
            Burn();

            (ExprId head, List<ExprId> args) = Spine(e);

            // A let is unfolded whether it is the whole term or the head of an application, as
            // in Lean's whnf_core: `(let x := v; f) a` is `f[v/x] a`.
            if (_a.Kind(head) == ExprKind.LetE)
            {
                e = Apply(Subst.Instantiate1(_a, _a.LetBody(head), _a.LetValue(head)), args);
                continue;
            }

            if (_a.Kind(head) == ExprKind.Lam && args.Count > 0)
            {
                e = Apply(Subst.Instantiate1(_a, _a.BindingBody(head), args[0]), args, 1);
                continue;
            }

            // A projection may stand alone or head a spine; both reduce.
            if (_a.Kind(head) == ExprKind.Proj && TryProj(head, out ExprId field))
            {
                e = Apply(field, args);
                continue;
            }

            if (TryIota(e, out ExprId iota)) { e = iota; continue; }
            if (TryQuot(e, out ExprId q)) { e = q; continue; }

            if (_a.Kind(head) == ExprKind.Const)
            {
                ConstantInfo? c = _env.Find(_a.ConstName(head));
                if (c is not null && c.IsDeltaCandidate && c.Value is { } value
                    && _a.ConstLevels(head).Length == c.LevelParams.Length)
                {
                    e = Apply(InstantiateLevels(value, c.LevelParams, _a.ConstLevels(head)), args);
                    continue;
                }
            }

            return e;
        }
    }

    private bool TryProj(ExprId e, out ExprId result)
    {
        result = default;
        if (_a.Kind(e) != ExprKind.Proj) return false;

        (ExprId head, List<ExprId> args) = Spine(Whnf(_a.ProjExpr(e)));
        if (_a.Kind(head) != ExprKind.Const) return false;

        ConstructorMeta? meta = _meta.FindConstructor(_a.ConstName(head));
        if (meta is null || args.Count != meta.NumParams + meta.NumFields) return false;

        uint index = _a.ProjIndex(e);
        if (index >= meta.NumFields) return false;

        result = args[(int)(meta.NumParams + index)];
        return true;
    }

    /// <summary>Contracts beta redexes and lets at the head, and nothing else.</summary>
    private ExprId HeadBeta(ExprId e)
    {
        while (true)
        {
            (ExprId head, List<ExprId> args) = Spine(e);
            if (_a.Kind(head) == ExprKind.LetE)
                e = Apply(Subst.Instantiate1(_a, _a.LetBody(head), _a.LetValue(head)), args);
            else if (_a.Kind(head) == ExprKind.Lam && args.Count > 0)
                e = Apply(Subst.Instantiate1(_a, _a.BindingBody(head), args[0]), args, 1);
            else return e;
        }
    }

    private bool TryIota(ExprId e, out ExprId result)
    {
        result = default;

        (ExprId head, List<ExprId> args) = Spine(e);
        if (_a.Kind(head) != ExprKind.Const) return false;

        RecursorMeta? rec = _meta.FindRecursor(_a.ConstName(head));
        if (rec is null || args.Count < rec.Arity || (LeanProfile.Renovated && rec.RuleRightHandSides.Length == 0)) return false;
        if (_env.Find(rec.Name) is not { } recInfo || _a.ConstLevels(head).Length != recInfo.LevelParams.Length)
            return false;

        if (rec.ConstantMinorArity > 0)
        {
            ExprId minor = args[rec.MajorPosition - 1];
            int remaining = rec.ConstantMinorArity;
            while (remaining > 0 && _a.Kind(minor) == ExprKind.Lam)
            {
                minor = _a.BindingBody(minor);
                remaining--;
            }
            if (remaining == 0 && _a.LooseBVars(minor) == 0)
            {
                result = Apply(minor, args, rec.Arity);
                return true;
            }
        }

        // From Lean 4.37 on a proof stays as it is written: only a constructor that stands there,
        // K and eta give it one.
        ExprId major = args[rec.MajorPosition];
        major = LeanProfile.ProofMajorsAsWritten && IsProofOf(major, out _) ? HeadBeta(major) : Whnf(major);

        // No literal acceleration: a numeral is expanded to constructors instead.
        if (_a.Kind(major) == ExprKind.Lit)
        {
            LiteralValue lit = _a.Literal(major);
            if (lit.Kind != LiteralKind.Nat) return false;
            if (!TryNatLitToConstructor(lit.AsBigInteger(), out ExprId unary)) return false;
            major = unary;
        }

        // K-like reduction. A rule of the theory rather than an optimization, so the naive
        // kernel needs it too: for a subsingleton, every inhabitant is definitionally the
        // constructor whether or not it is written as one.
        if (rec.IsK && rec.CtorNames.Length == 1 && rec.CtorFieldCounts[0] == 0)
        {
            (ExprId mh, List<ExprId> _) = Spine(major);
            bool alreadyCtor = _a.Kind(mh) == ExprKind.Const
                            && _meta.FindConstructor(_a.ConstName(mh)) is not null;

            if (!alreadyCtor)
            {
                try
                {
                    (ExprId th, List<ExprId> targs) = Spine(Whnf(Infer(args[rec.MajorPosition])));
                    if (_a.Kind(th) == ExprKind.Const && _a.ConstName(th) == rec.InductiveName
                        && targs.Count >= rec.NumParams)
                    {
                        ExprId canonical = _a.Const(rec.CtorNames[0], _a.ConstLevels(th));
                        for (int i = 0; i < rec.NumParams; i++) canonical = _a.App(canonical, targs[i]);
                        if (IsDefEq(Infer(canonical), Whnf(Infer(args[rec.MajorPosition]))))
                            major = Whnf(canonical);
                    }
                }
                catch (TypeCheckException) { }
            }
        }

        // Structure eta on the major premise: a value of a single-constructor type is its own
        // reassembly, so a recursor applied to an opaque one must still compute.
        {
            (ExprId mh2, List<ExprId> _3) = Spine(major);
            bool isCtorApp = _a.Kind(mh2) == ExprKind.Const
                          && _meta.FindConstructor(_a.ConstName(mh2)) is not null;

            if (!isCtorApp && _meta.TryEtaStructureConstructor(rec.InductiveName, out NameId sole)
                && _meta.FindConstructor(sole) is { } sm)
            {
                try
                {
                    ExprId majorType = Whnf(Infer(major));
                    (ExprId th3, List<ExprId> ta3) = Spine(majorType);
                    // A recursor with one more universe than its type eliminates into every sort, so
                    // all fields of a proposition are proofs. Lean takes such a proof apart from 4.37 on.
                    bool everySort = _env.Find(rec.InductiveName) is { } type
                        && recInfo.LevelParams.Length > type.LevelParams.Length;
                    bool takesProofs = _meta.FindInductive(rec.InductiveName)?.Features is { } features
                        ? features.Eta
                        : LeanProfile.ProofMajorsAsWritten && everySort;
                    if (_a.Kind(th3) == ExprKind.Const && _a.ConstName(th3) == rec.InductiveName
                        && ta3.Count >= sm.NumParams
                        && (takesProofs || !IsProposition(majorType)))
                    {
                        ExprId rebuilt = _a.Const(sole, _a.ConstLevels(th3));
                        for (int i = 0; i < sm.NumParams; i++) rebuilt = _a.App(rebuilt, ta3[i]);
                        for (uint i = 0; i < sm.NumFields; i++)
                            rebuilt = _a.App(rebuilt, _a.Proj(rec.InductiveName, i, major));
                        major = Whnf(rebuilt);
                    }
                }
                catch (TypeCheckException) { }
            }
        }

        (ExprId ctorHead, List<ExprId> ctorArgs) = Spine(major);
        if (_a.Kind(ctorHead) != ExprKind.Const) return false;

        ConstructorMeta? ctor = _meta.FindConstructor(_a.ConstName(ctorHead));
        if (ctor is null || ctor.InductiveName != rec.InductiveName) return false;
        if (ctorArgs.Count != ctor.NumParams + ctor.NumFields) return false;

        var fields = ctorArgs.GetRange((int)ctor.NumParams, (int)ctor.NumFields);

        MutualRecursorCase? mutualCase = null;
        if (rec.MutualCases is { } mutualCases && !mutualCases.TryGetValue(ctor.Name.Value, out mutualCase))
            return false;

        int minorOffset = mutualCase is null ? (int)ctor.Cidx : (int)mutualCase.MinorIndex;
        ExprId reduct = Apply(args[(int)(rec.NumParams + rec.NumMotives) + minorOffset], fields);

        int prefix = (int)(rec.NumParams + rec.NumMotives + rec.NumMinors);
        var prefixArgs = args.GetRange(0, prefix);

        int[] recursiveFields = mutualCase is null ? rec.RecursiveFields[ctor.Cidx] : mutualCase.FieldIndices;
        for (int recursiveIndex = 0; recursiveIndex < recursiveFields.Length; recursiveIndex++)
        {
            int fi = recursiveFields[recursiveIndex];
            ExprId field = fields[fi];
            ExprId fieldType = Infer(field);

            var ys = new List<(ExprId FVar, ExprId Domain, NameId Name, BinderInfo Info)>();
            ExprId cur = Whnf(fieldType);
            while (_a.Kind(cur) == ExprKind.ForallE)
            {
                ExprId dom = _a.BindingDomain(cur);
                ExprId fv = PushLocal(dom);
                ys.Add((fv, dom, _a.BinderName(cur), _a.Binder(cur)));
                cur = Whnf(Subst.Instantiate1(_a, _a.BindingBody(cur), fv));
            }

            (ExprId indHead, List<ExprId> indArgs) = Spine(cur);
            NameId targetRecursor = mutualCase is null ? rec.Name : mutualCase.TargetRecursors[recursiveIndex];
            RecursorMeta? target = _meta.FindRecursor(targetRecursor);
            if (target is null
                || _a.Kind(indHead) != ExprKind.Const
                || _a.ConstName(indHead) != target.InductiveName)
                return false;

            int targetTypeParameters = (int)target.MajorTypeParameterCount;
            if (indArgs.Count < targetTypeParameters) return false;
            var indices = indArgs.GetRange(
                targetTypeParameters, indArgs.Count - targetTypeParameters);

            ExprId applied = field;
            foreach ((ExprId fv, _, _, _) in ys) applied = _a.App(applied, fv);

            ExprId recursiveHead = targetRecursor == rec.Name
                ? head
                : _a.Const(targetRecursor, _a.ConstLevels(head));
            ExprId call = Apply(Apply(Apply(recursiveHead, prefixArgs), indices), [applied]);

            for (int i = ys.Count - 1; i >= 0; i--)
            {
                call = Subst.Abstract(_a, call, [_a.FVarId(ys[i].FVar)]);
                call = _a.Lam(ys[i].Name, ys[i].Domain, call, ys[i].Info);
            }

            reduct = _a.App(reduct, call);
        }

        result = Apply(reduct, args, rec.Arity);
        return true;
    }

    private bool TryQuot(ExprId e, out ExprId result)
    {
        result = default;
        (ExprId head, List<ExprId> args) = Spine(e);
        if (_a.Kind(head) != ExprKind.Const) return false;

        (int major, int fun) = _meta.QuotPositions(_a.ConstName(head));
        if (major < 0 || args.Count < major + 1) return false;

        (ExprId mkHead, List<ExprId> mkArgs) = Spine(Whnf(args[major]));
        if (_a.Kind(mkHead) != ExprKind.Const || !_meta.IsQuotMk(_a.ConstName(mkHead))) return false;
        if (mkArgs.Count != 3) return false;

        result = Apply(_a.App(args[fun], mkArgs[2]), args, major + 1);
        return true;
    }

    /// <summary>
    /// A numeral as a constructor application, one constructor at a time: <c>0</c> is
    /// <c>Nat.zero</c> and <c>n + 1</c> is <c>Nat.succ n</c> with <c>n</c> still a numeral.
    /// </summary>
    /// <remarks>
    /// This is what a numeral means, and it is how Lean's kernel turns one into a constructor
    /// (<c>nat_lit_to_constructor</c>). Expanding only the outermost constructor makes the cost
    /// proportional to how far a computation actually looks into the number, so no bound is
    /// needed; until 10 December 2026 the whole numeral was expanded and anything above 4,096 was
    /// refused.
    /// </remarks>
    private bool TryNatLitToConstructor(BigInteger n, out ExprId result)
    {
        result = default;
        if (!_meta.TryNatConstructors(out NameId zero, out NameId succ)) return false;

        result = n.IsZero
            ? _a.Const(zero, ReadOnlySpan<LevelId>.Empty)
            : _a.App(_a.Const(succ, ReadOnlySpan<LevelId>.Empty), _a.NatLit(n - 1));
        return true;
    }

    private ExprId InstantiateLevels(ExprId e, NameId[] ps, ReadOnlySpan<LevelId> args)
    {
        if (ps.Length == 0) return e;
        if ((_a.Flags(e) & ExprTraits.HasLevelParam) == 0) return e;
        Burn();

        switch (_a.Kind(e))
        {
            case ExprKind.Sort:
                return _a.Sort(_lv.InstantiateParams(_a.SortLevel(e), ps, args));
            case ExprKind.Const:
            {
                ReadOnlySpan<LevelId> us = _a.ConstLevels(e);
                var mapped = new LevelId[us.Length];
                for (int i = 0; i < us.Length; i++) mapped[i] = _lv.InstantiateParams(us[i], ps, args);
                return _a.Const(_a.ConstName(e), mapped);
            }
            case ExprKind.App:
                return _a.App(InstantiateLevels(_a.AppFn(e), ps, args), InstantiateLevels(_a.AppArg(e), ps, args));
            case ExprKind.Lam:
                return _a.Lam(_a.BinderName(e), InstantiateLevels(_a.BindingDomain(e), ps, args),
                    InstantiateLevels(_a.BindingBody(e), ps, args), _a.Binder(e));
            case ExprKind.ForallE:
                return _a.Forall(_a.BinderName(e), InstantiateLevels(_a.BindingDomain(e), ps, args),
                    InstantiateLevels(_a.BindingBody(e), ps, args), _a.Binder(e));
            case ExprKind.LetE:
                return _a.Let(_a.BinderName(e), InstantiateLevels(_a.LetType(e), ps, args),
                    InstantiateLevels(_a.LetValue(e), ps, args), InstantiateLevels(_a.LetBody(e), ps, args));
            case ExprKind.Proj:
                return _a.Proj(_a.ProjStruct(e), _a.ProjIndex(e), InstantiateLevels(_a.ProjExpr(e), ps, args));
            default:
                return e;
        }
    }

    // ---- definitional equality -------------------------------------------

    /// <summary>
    /// Normalizes both sides fully, then compares. No memo, and no lazy delta.
    /// </summary>
    public bool IsDefEq(ExprId x, ExprId y)
    {
        Burn();
        if (x == y) return true;

        ExprId nx = Whnf(x);
        ExprId ny = Whnf(y);
        if (nx == ny) return true;

        ExprKind kx = _a.Kind(nx), ky = _a.Kind(ny);

        if (kx == ExprKind.Sort && ky == ExprKind.Sort)
            return _lv.Equiv(_a.SortLevel(nx), _a.SortLevel(ny), LevelStep);

        if (kx == ExprKind.Lit && ky == ExprKind.Lit)
        {
            LiteralValue lx = _a.Literal(nx), ly = _a.Literal(ny);
            if (lx.Kind != ly.Kind) return false;
            return lx.Kind == LiteralKind.Str
                ? string.Equals(lx.Str, ly.Str, StringComparison.Ordinal)
                : lx.AsBigInteger() == ly.AsBigInteger();
        }

        // Numerals meet constructors by expansion, never by arithmetic.
        if (kx == ExprKind.Lit && ky != ExprKind.Lit
            && _a.Literal(nx).Kind == LiteralKind.Nat
            && TryNatLitToConstructor(_a.Literal(nx).AsBigInteger(), out ExprId ux))
            return IsDefEq(ux, ny);

        if (ky == ExprKind.Lit && kx != ExprKind.Lit
            && _a.Literal(ny).Kind == LiteralKind.Nat
            && TryNatLitToConstructor(_a.Literal(ny).AsBigInteger(), out ExprId uy))
            return IsDefEq(nx, uy);

        if ((kx == ExprKind.ForallE && ky == ExprKind.ForallE)
            || (kx == ExprKind.Lam && ky == ExprKind.Lam))
        {
            if (!IsDefEq(_a.BindingDomain(nx), _a.BindingDomain(ny))) return false;
            ExprId fv = PushLocal(_a.BindingDomain(nx));
            return IsDefEq(Subst.Instantiate1(_a, _a.BindingBody(nx), fv),
                           Subst.Instantiate1(_a, _a.BindingBody(ny), fv));
        }

        // Eta, in whichever direction has the lambda.
        if (kx == ExprKind.Lam && ky != ExprKind.Lam) return EtaEq(nx, ny);
        if (ky == ExprKind.Lam && kx != ExprKind.Lam) return EtaEq(ny, nx);

        // Proof irrelevance.
        if (IsProofOf(nx, out ExprId tx) && IsProofOf(ny, out ExprId ty) && IsDefEq(tx, ty))
            return true;

        // Structure eta — also a rule, not an optimization.
        if (TryStructEta(nx, ny, out ExprId ex)) return IsDefEq(nx, ex);
        if (TryStructEta(ny, nx, out ExprId ey)) return IsDefEq(ey, ny);

        // Degenerate structure eta has no constructor application to trigger the rule above.
        if (IsDefEqUnitLike(nx, ny)) return true;

        // A stuck projection is a normal form. Two of them are equal when they take the same
        // field of equal targets, and the target is a strict subterm so this terminates.
        if (kx == ExprKind.Proj && ky == ExprKind.Proj
            && _a.ProjStruct(nx) == _a.ProjStruct(ny)
            && _a.ProjIndex(nx) == _a.ProjIndex(ny)
            && IsDefEq(_a.ProjExpr(nx), _a.ProjExpr(ny)))
            return true;

        (ExprId hx, List<ExprId> ax) = Spine(nx);
        (ExprId hy, List<ExprId> ay) = Spine(ny);

        if (ax.Count != ay.Count) return false;
        if (hx != hy)
        {
            if (_a.Kind(hx) != _a.Kind(hy)) return false;

            if (_a.Kind(hx) == ExprKind.Const)
            {
                if (_a.ConstName(hx) != _a.ConstName(hy)) return false;
                ReadOnlySpan<LevelId> lx2 = _a.ConstLevels(hx), ly2 = _a.ConstLevels(hy);
                if (lx2.Length != ly2.Length) return false;
                for (int i = 0; i < lx2.Length; i++)
                    if (!_lv.Equiv(lx2[i], ly2[i], LevelStep)) return false;
            }
            else if (_a.Kind(hx) == ExprKind.Proj)
            {
                // A stuck projection can head a spine as well as stand alone — `(t).0 a` is
                // an application whose head is a projection, so the whole-term check above
                // never sees it. This is the same asymmetry that made the fast kernel reject
                // every proof computing with a recursive function.
                if (_a.ProjStruct(hx) != _a.ProjStruct(hy)) return false;
                if (_a.ProjIndex(hx) != _a.ProjIndex(hy)) return false;
                if (!IsDefEq(_a.ProjExpr(hx), _a.ProjExpr(hy))) return false;
            }
            else return false;
        }

        for (int i = 0; i < ax.Count; i++)
            if (!IsDefEq(ax[i], ay[i])) return false;

        return true;
    }

    private bool EtaEq(ExprId lam, ExprId other)
    {
        ExprId type;
        try { type = Whnf(Infer(other)); }
        catch (TypeCheckException) { return false; }
        if (_a.Kind(type) != ExprKind.ForallE) return false;

        ExprId expanded = _a.Lam(_a.BinderName(type), _a.BindingDomain(type),
            _a.App(Subst.Lift(_a, other, 1), _a.BVar(0)), _a.Binder(type));

        return IsDefEq(lam, expanded);
    }

    /// <summary>A value of a single-constructor type equals its own reassembly.</summary>
    private bool TryStructEta(ExprId ctorApp, ExprId other, out ExprId expanded)
    {
        expanded = default;

        (ExprId head, List<ExprId> args) = Spine(ctorApp);
        if (_a.Kind(head) != ExprKind.Const) return false;

        ConstructorMeta? meta = _meta.FindConstructor(_a.ConstName(head));
        if (meta is null || args.Count > meta.NumParams + meta.NumFields) return false;
        if (!_meta.TryEtaStructureConstructor(meta.InductiveName, out NameId sole) || sole != meta.Name)
            return false;

        if (args.Count < meta.NumParams + meta.NumFields)
        {
            if (!LeanProfile.PartialStructureEta) return false;
            ExprId type;
            try
            {
                type = Whnf(Infer(other));
                if (_a.Kind(type) != ExprKind.ForallE || !IsDefEq(Infer(ctorApp), type)) return false;
            }
            catch (TypeCheckException) { return false; }

            // Compare at one more argument by ordinary function eta, repeating until full.
            expanded = _a.Lam(_a.BinderName(type), _a.BindingDomain(type),
                _a.App(Subst.Lift(_a, other, 1), _a.BVar(0)), _a.Binder(type));
            return true;
        }

        (ExprId otherHead, List<ExprId> _) = Spine(other);
        if (_a.Kind(otherHead) == ExprKind.Const && _a.ConstName(otherHead) == meta.Name) return false;

        ExprId otherType;
        try { otherType = Whnf(Infer(other)); }
        catch (TypeCheckException) { return false; }

        (ExprId th, List<ExprId> _2) = Spine(otherType);
        if (_a.Kind(th) != ExprKind.Const || _a.ConstName(th) != meta.InductiveName) return false;
        if (IsProposition(otherType)) return false;
        // The fields alone do not tell the types apart: a structure without fields, or with a
        // parameter no field mentions, has the same fields at every parameter.
        try { if (!IsDefEq(Infer(ctorApp), otherType)) return false; }
        catch (TypeCheckException) { return false; }

        ExprId rebuilt = head;
        for (int i = 0; i < meta.NumParams; i++) rebuilt = _a.App(rebuilt, args[i]);
        for (uint i = 0; i < meta.NumFields; i++)
            rebuilt = _a.App(rebuilt, _a.Proj(meta.InductiveName, i, other));

        expanded = rebuilt;
        return true;
    }

    private bool UnitLike(ExprId type, HashSet<ExprId> seen)
    {
        Burn();
        if (seen.Contains(type)) return true;
        ExprId target = Whnf(type);
        while (_a.Kind(target) == ExprKind.ForallE)
        {
            Burn();
            target = Whnf(Subst.Instantiate1(_a, _a.BindingBody(target), PushLocal(_a.BindingDomain(target))));
        }
        (ExprId head, List<ExprId> args) = Spine(target);
        if (_a.Kind(head) != ExprKind.Const || !_meta.TryEtaStructureConstructor(_a.ConstName(head), out NameId ctor))
            return false;
        ExprId fields = Infer(Apply(_a.Const(ctor, _a.ConstLevels(head)), args));
        while (_a.Kind(fields) == ExprKind.ForallE)
        {
            ExprId field = _a.BindingDomain(fields);
            if (!IsProposition(field) && !UnitLike(field, seen)) return false;
            fields = Subst.Instantiate1(_a, _a.BindingBody(fields), PushLocal(field));
        }
        seen.Add(type);
        return true;
    }

    private bool IsDefEqUnitLike(ExprId x, ExprId y)
    {
        ExprId xType;
        try { xType = Whnf(Infer(x)); }
        catch (TypeCheckException) { return false; }

        if (LeanProfile.Renovated) return UnitLike(xType, []) && IsDefEq(xType, Infer(y));
        (ExprId head, List<ExprId> _) = Spine(xType);
        if (_a.Kind(head) != ExprKind.Const
            || !_meta.TryEtaStructureConstructor(_a.ConstName(head), out NameId sole))
            return false;

        ConstructorMeta? meta = _meta.FindConstructor(sole);
        if (meta is null || meta.NumFields != 0) return false;

        ExprId yType;
        try { yType = Infer(y); }
        catch (TypeCheckException) { return false; }

        return IsDefEq(xType, yType);
    }

    /// <summary>Whether a type is a proposition.</summary>
    private bool IsProposition(ExprId type)
    {
        try
        {
            ExprId sort = Whnf(Infer(type));
            return _a.Kind(sort) == ExprKind.Sort && _lv.IsZero(_lv.Normalize(_a.SortLevel(sort), LevelStep));
        }
        catch (TypeCheckException) { return false; }
    }

    private bool IsProofOf(ExprId e, out ExprId type)
    {
        type = default;
        try
        {
            type = Infer(e);
            ExprId sort = Whnf(Infer(type));
            return _a.Kind(sort) == ExprKind.Sort && _lv.IsZero(_lv.Normalize(_a.SortLevel(sort), LevelStep));
        }
        catch (TypeCheckException) { return false; }
    }

    // ---- inference -------------------------------------------------------

    /// <summary>Type inference, recomputed from scratch every time.</summary>
    public ExprId Infer(ExprId e)
    {
        Burn();

        switch (_a.Kind(e))
        {
            case ExprKind.BVar:
                throw new TypeCheckException("Loose bound variable reached the reference kernel.");
            case ExprKind.MVar:
                throw new TypeCheckException("A metavariable reached the reference kernel.");

            case ExprKind.FVar:
            {
                uint id = _a.FVarId(e);
                if (id < (uint)_fvarTypes.Count) return _fvarTypes[(int)id];

                // Terms handed over for cross-checking carry free variables the fast kernel
                // allocated, which are meaningless without its context.
                if (_meta.TryLocalType(id, out ExprId shared)) return shared;

                throw new TypeCheckException("Free variable is not in the local context.");
            }

            case ExprKind.Sort:
                return _a.Sort(_lv.Succ(_a.SortLevel(e)));

            case ExprKind.Const:
            {
                ConstantInfo c = _env.Find(_a.ConstName(e))
                    ?? throw new TypeCheckException("Unknown constant.");
                ReadOnlySpan<LevelId> us = _a.ConstLevels(e);
                if (us.Length != c.LevelParams.Length)
                    throw new TypeCheckException("Wrong number of universe parameters.");
                return InstantiateLevels(c.Type, c.LevelParams, us);
            }

            case ExprKind.App:
            {
                ExprId fnType = Whnf(Infer(_a.AppFn(e)));
                if (_a.Kind(fnType) != ExprKind.ForallE)
                    throw new TypeCheckException("Applied a term of non-function type.");
                if (!IsDefEq(Infer(_a.AppArg(e)), _a.BindingDomain(fnType)))
                    throw new TypeCheckException("Argument has the wrong type.");
                return Subst.Instantiate1(_a, _a.BindingBody(fnType), _a.AppArg(e));
            }

            case ExprKind.Lam:
            {
                ExprId dom = _a.BindingDomain(e);
                EnsureSort(dom);
                ExprId fv = PushLocal(dom);
                ExprId bodyType = Infer(Subst.Instantiate1(_a, _a.BindingBody(e), fv));
                return _a.Forall(_a.BinderName(e), dom,
                    Subst.Abstract(_a, bodyType, [_a.FVarId(fv)]), _a.Binder(e));
            }

            case ExprKind.ForallE:
            {
                ExprId dom = _a.BindingDomain(e);
                LevelId domLevel = EnsureSort(dom);
                ExprId fv = PushLocal(dom);
                LevelId bodyLevel = EnsureSort(Subst.Instantiate1(_a, _a.BindingBody(e), fv));
                return _a.Sort(_lv.IMax(domLevel, bodyLevel));
            }

            case ExprKind.LetE:
            {
                EnsureSort(_a.LetType(e));
                if (!IsDefEq(Infer(_a.LetValue(e)), _a.LetType(e)))
                    throw new TypeCheckException("A let value does not match its declared type.");
                return Infer(Subst.Instantiate1(_a, _a.LetBody(e), _a.LetValue(e)));
            }

            case ExprKind.Lit:
            {
                if (!_meta.TryLiteralType(_a.Literal(e).Kind, out NameId name))
                    throw new TypeCheckException("Literal types are not registered.");
                return _a.Const(name, ReadOnlySpan<LevelId>.Empty);
            }

            case ExprKind.Proj:
                return InferProj(e);

            default:
                throw new TypeCheckException($"Cannot infer kind {_a.Kind(e)}.");
        }
    }

    private ExprId InferProj(ExprId e)
    {
        NameId structName = _a.ProjStruct(e);
        uint index = _a.ProjIndex(e);
        ExprId value = _a.ProjExpr(e);

        ExprId valueType = Whnf(Infer(value));
        (ExprId head, List<ExprId> typeArgs) = Spine(valueType);
        if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != structName)
            throw new TypeCheckException("Projection of a value that is not of the named structure.");

        // Data cannot be projected out of a proof; see the fast kernel's InferProj.
        bool structIsProp = IsProposition(valueType);

        if (!_meta.TryStructureConstructor(structName, out NameId ctorName))
            throw new TypeCheckException("Not a single-constructor type.");

        ConstantInfo ctor = _env.Get(ctorName);
        ConstructorMeta meta = _meta.FindConstructor(ctorName)!;

        ExprId t = InstantiateLevels(ctor.Type, ctor.LevelParams, _a.ConstLevels(head));

        for (int i = 0; i < meta.NumParams; i++)
        {
            ExprId w = Whnf(t);
            if (_a.Kind(w) != ExprKind.ForallE) throw new TypeCheckException("Bad constructor telescope.");
            t = Subst.Instantiate1(_a, _a.BindingBody(w), typeArgs[i]);
        }

        for (uint j = 0; j < index; j++)
        {
            ExprId w = Whnf(t);
            if (_a.Kind(w) != ExprKind.ForallE) throw new TypeCheckException("No such field.");
            if (structIsProp && _a.LooseBVars(_a.BindingBody(w)) > 0 && !IsProposition(_a.BindingDomain(w)))
                throw new TypeCheckException("A field of a proposition depends on an earlier field that is not a proof.");
            t = Subst.Instantiate1(_a, _a.BindingBody(w), _a.Proj(structName, j, value));
        }

        ExprId field = Whnf(t);
        if (_a.Kind(field) != ExprKind.ForallE) throw new TypeCheckException("No such field.");
        ExprId fieldType = _a.BindingDomain(field);
        if (structIsProp && !IsProposition(fieldType))
            throw new TypeCheckException("A field of a proposition that is not a proof cannot be projected.");
        return fieldType;
    }

    private LevelId EnsureSort(ExprId e)
    {
        ExprId t = Whnf(Infer(e));
        if (_a.Kind(t) != ExprKind.Sort) throw new TypeCheckException("Expected a type.");
        return _a.SortLevel(t);
    }

    /// <summary>Re-checks a declaration the fast kernel already admitted.</summary>
    /// <remarks>
    /// <para>
    /// Every term made while re-checking is given back when the re-check ends, however it ends:
    /// the arena is rolled back to a mark taken on entry, and the free variables opened since are
    /// forgotten, since their types are among the terms given back. Nothing else here holds a
    /// term. Until 13 December 2026 nothing was given back, and re-checking a library grew the
    /// arena without bound: 37.7 GB on <c>Init</c> before it stopped.
    /// </para>
    /// <para>
    /// The rollback discards only the ids issued after the mark, and those were issued to this
    /// checker alone: the fast kernel is not called while a re-check runs (only its tables of
    /// constructors, recursors, structures and built-in names, which are keyed by name), and no
    /// term leaves a re-check. So no memo of the fast kernel's can hold one of them, and when the
    /// arena issues the same ids again the fast kernel has nothing stale about them. The mark
    /// moves the terms of a run of declarations the fast kernel left open into the arena's main
    /// table (<see cref="ExprArena.Mark"/>), which keeps them, and the arena's epoch changes, so
    /// the fast kernel ends that run without a rollback of its own and empties its memos, as it
    /// does after any other use of the arena from outside.
    /// </para>
    /// </remarks>
    public void Recheck(ConstantInfo info)
    {
        ArgumentNullException.ThrowIfNull(info);
        ResetFuel();

        ExprArena.ArenaMark mark = _a.Mark();
        int fvars = _fvarTypes.Count;
        try
        {
            EnsureSort(info.Type);
            if (info.Value is { } value && !IsDefEq(Infer(value), info.Type))
                throw new TypeCheckException("The value does not have its declared type.");
        }
        finally
        {
            _fvarTypes.RemoveRange(fvars, _fvarTypes.Count - fvars);
            _a.RollbackTo(mark);
        }
    }
}
