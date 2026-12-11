using System;
using System.Collections.Generic;

namespace Diesis;

public sealed partial class TypeChecker
{
    private readonly Dictionary<int, ConstructorMeta> _ctorMeta = [];
    private readonly Dictionary<int, RecursorMeta> _recMeta = [];

    public ConstructorMeta? FindConstructor(NameId n)
        => _ctorMeta.TryGetValue(n.Value, out ConstructorMeta? m) ? m : null;

    public RecursorMeta? FindRecursor(NameId n)
        => _recMeta.TryGetValue(n.Value, out RecursorMeta? m) ? m : null;

    // ---- telescopes ------------------------------------------------------

    private readonly record struct Binder(ExprId FVar, ExprId Domain, NameId Name, BinderInfo Info);

    /// <summary>
    /// Opens up to <paramref name="max"/> leading pi binders, replacing each bound variable
    /// with a fresh free variable.
    /// </summary>
    private (List<Binder> Binders, ExprId Body) OpenTelescope(ExprId type, int max = int.MaxValue)
    {
        var binders = new List<Binder>();
        ExprId cur = type;

        while (binders.Count < max)
        {
            Burn();
            ExprId w = Whnf(cur);
            if (_a.Kind(w) != ExprKind.ForallE) { cur = w; break; }

            ExprId dom = _a.BindingDomain(w);
            ExprId fv = PushLocal(dom);
            binders.Add(new Binder(fv, dom, _a.BinderName(w), _a.Binder(w)));
            cur = Subst.Instantiate1(_a, _a.BindingBody(w), fv);
        }

        return (binders, cur);
    }

    /// <summary>
    /// Opens the leading foralls of a type exactly as written, without reducing anything.
    /// </summary>
    /// <remarks>
    /// Lean reads a constructor type as written: its parameters, its fields and its conclusion
    /// (<c>check_constructors</c> in <c>inductive.cpp</c>). It also takes the parameters of the
    /// first type of a declaration as written (<c>get_params</c> in
    /// <c>elim_nested_inductive_fn</c>). Everything else about an inductive's own type is read
    /// modulo weak head normal form; see <see cref="OpenIndicesAndSort"/>.
    /// </remarks>
    private (List<Binder> Binders, ExprId Body) OpenManifestTelescope(ExprId type, int max = int.MaxValue)
    {
        var binders = new List<Binder>();
        ExprId cur = type;

        while (binders.Count < max && _a.Kind(cur) == ExprKind.ForallE)
        {
            Burn();
            ExprId dom = _a.BindingDomain(cur);
            ExprId fv = PushLocal(dom);
            binders.Add(new Binder(fv, dom, _a.BinderName(cur), _a.Binder(cur)));
            cur = Subst.Instantiate1(_a, _a.BindingBody(cur), fv);
        }

        return (binders, cur);
    }

    /// <summary>
    /// Opens the parameters of the first type of a declaration, which must be written out.
    /// </summary>
    private (List<Binder> Parameters, ExprId Remainder) OpenFirstTypeParameters(ExprId type, int nParams)
    {
        (List<Binder> parameters, ExprId rest) = OpenManifestTelescope(type, nParams);
        if (parameters.Count != nParams)
            throw new InductiveException(InductiveErrorCode.BadTelescope,
                $"declared {nParams} parameters but the type has {parameters.Count} leading binders");
        return (parameters, rest);
    }

    /// <summary>
    /// Opens the indices of an inductive type after its parameters, and its universe, as
    /// Lean's <c>check_inductive_types</c> does: the type is put in weak head normal form
    /// before and after every binder, and what remains must be a sort.
    /// </summary>
    /// <remarks>
    /// So the indices may be hidden behind a definition. Mathlib declares
    /// <c>inductive Presieve.ofArrows ... : Presieve X</c>, and <c>Presieve X</c> unfolds to
    /// <c>∀ ⦃Y⦄, Set (Y ⟶ X)</c>, which has two indices only after both definitions are
    /// unfolded.
    /// </remarks>
    private (List<Binder> Indices, LevelId Level) OpenIndicesAndSort(ExprId afterParameters, uint numIndices)
    {
        (List<Binder> indices, ExprId result) = OpenTelescope(afterParameters);
        if (_a.Kind(result) != ExprKind.Sort)
        {
            if (indices.Count < numIndices)
                throw new InductiveException(InductiveErrorCode.BadTelescope,
                    $"declared {numIndices} indices but the type has {indices.Count} binders after " +
                    "its parameters, in weak head normal form");
            throw new InductiveException(InductiveErrorCode.NotASort,
                "an inductive type must reduce to a universe after its parameters and indices");
        }

        if (indices.Count != numIndices)
            throw new InductiveException(InductiveErrorCode.BadTelescope,
                $"declared {numIndices} indices but the type has {indices.Count} binders after " +
                "its parameters, in weak head normal form");
        return (indices, _a.SortLevel(result));
    }

    /// <summary>
    /// Requires every occurrence of a type being declared, in every constructor type as
    /// written, to be applied to the declaration's universe parameters and to its parameters.
    /// </summary>
    /// <remarks>
    /// Lean 4.36's <c>check_uniform_ind_occs</c>. The later checks read a field modulo weak
    /// head normal form, which can erase an occurrence (<c>(fun _ => Nat) (T Nat)</c>), and the
    /// parameters of a nested occurrence are dropped when its auxiliary member is built. Only
    /// a check on the term as written sees every occurrence: reduction never creates one,
    /// because the types being declared are not yet in the environment when the constructor
    /// types are written. An occurrence applied to more arguments than the parameters is
    /// searched inside, so that its indices are checked too; one applied to fewer is invalid.
    /// </remarks>
    private void CheckUniformOccurrences(InductiveDecl[] members, int nParams, LevelId[] levels)
    {
        var declared = new HashSet<int>();
        foreach (InductiveDecl member in members) declared.Add(member.Name.Value);

        var seen = new HashSet<(uint, int)>();
        var stack = new Stack<(ExprId Term, int Depth)>();
        foreach (InductiveDecl member in members)
            foreach (ConstructorDecl ctor in member.Ctors)
                stack.Push((ctor.Type, 0));

        while (stack.Count > 0)
        {
            (ExprId e, int depth) = stack.Pop();
            if (!seen.Add((e.Value, depth))) continue;

            switch (_a.Kind(e))
            {
                case ExprKind.Const:
                case ExprKind.App:
                    ExprId head = SpineHead(e, out int argCount);
                    if (_a.Kind(head) == ExprKind.Const && declared.Contains(_a.ConstName(head).Value)
                        && argCount <= nParams)
                    {
                        if (!IsUniformOccurrence(e, head, argCount, nParams, depth, levels))
                            throw new InductiveException(InductiveErrorCode.NonUniformOccurrence,
                                "a type being declared occurs in a constructor without being applied to " +
                                "the declaration's parameters and universe parameters");
                        continue;
                    }

                    if (_a.Kind(e) == ExprKind.App)
                    {
                        stack.Push((_a.AppArg(e), depth));
                        stack.Push((_a.AppFn(e), depth));
                    }
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    stack.Push((_a.BindingBody(e), depth + 1));
                    stack.Push((_a.BindingDomain(e), depth));
                    break;
                case ExprKind.LetE:
                    stack.Push((_a.LetBody(e), depth + 1));
                    stack.Push((_a.LetValue(e), depth));
                    stack.Push((_a.LetType(e), depth));
                    break;
                case ExprKind.Proj:
                    stack.Push((_a.ProjExpr(e), depth));
                    break;
            }
        }
    }

    /// <summary>
    /// Whether <paramref name="e"/> is a declared type applied to exactly the declaration's
    /// parameters, which at binder depth <paramref name="depth"/> are the bound variables
    /// <c>#(depth-1) … #(depth-nParams)</c>, at exactly the declaration's universe parameters.
    /// </summary>
    private bool IsUniformOccurrence(ExprId e, ExprId head, int argCount, int nParams, int depth, LevelId[] levels)
    {
        if (argCount != nParams || depth < nParams) return false;

        ReadOnlySpan<LevelId> actual = _a.ConstLevels(head);
        if (actual.Length != levels.Length) return false;
        for (int i = 0; i < levels.Length; i++)
            if (actual[i] != levels[i]) return false;

        using Spine args = SpineOf(e);
        for (int i = 0; i < nParams; i++)
            if (_a.Kind(args[i]) != ExprKind.BVar || _a.BVarIndex(args[i]) != (uint)(depth - 1 - i))
                return false;
        return true;
    }

    /// <summary>
    /// Whether any constructor field, as written, mentions a type being declared: Lean's
    /// <c>is_rec</c>, which decides whether a structure has eta.
    /// </summary>
    /// <remarks>
    /// The flag is syntactic in Lean and in the export. An occurrence that weak head
    /// normalisation erases, as in <c>x : (fun _ => Nat) S</c>, makes no field recursive for
    /// positivity and the recursor, and still makes the structure recursive here.
    /// </remarks>
    private bool MentionsDeclaredType(Dictionary<int, int> declared, List<Binder> fields)
    {
        foreach (Binder field in fields)
            if (OccursAny(declared, field.Domain)) return true;
        return false;
    }

    /// <summary>Whether a universe level is at least one under every assignment.</summary>
    /// <remarks>
    /// This decides whether an inductive is certainly not a proposition. A bare parameter is
    /// not: <c>Sort u</c> is <c>Prop</c> at <c>u := 0</c>. Answering true for it would hand a
    /// two-constructor family in <c>Sort u</c> an eliminator into every universe, and at
    /// <c>u := 0</c> proof irrelevance would then equate what that eliminator tells apart.
    /// </remarks>
    internal bool IsNeverZero(LevelId level)
    {
        switch (_lv.Kind(level))
        {
            case LevelKind.Succ:
                return true;
            case LevelKind.Max:
                return IsNeverZero(_lv.ChildA(level)) || IsNeverZero(_lv.ChildB(level));
            case LevelKind.IMax:
                return IsNeverZero(_lv.ChildB(level));
            default:
                return false;
        }
    }

    /// <summary>
    /// Whether a term is a family member applied to exactly the family's parameters, with no
    /// member of the family occurring inside its indices.
    /// </summary>
    /// <returns>The member's position in the family, or -1.</returns>
    private int ValidFamilyApplication(
        ExprId term,
        Dictionary<int, int> members,
        ExprId[] memberConstants,
        uint[] memberIndexCounts,
        List<Binder> parameters)
    {
        using Spine args = SpineOf(term);
        ExprId head = args.Head;
        if (_a.Kind(head) != ExprKind.Const
            || !members.TryGetValue(_a.ConstName(head).Value, out int target)
            || head != memberConstants[target]
            || args.Count != parameters.Count + memberIndexCounts[target])
            return -1;

        for (int i = 0; i < parameters.Count; i++)
            if (args[i] != parameters[i].FVar) return -1;

        for (int i = parameters.Count; i < args.Count; i++)
            if (OccursAny(members, args[i])) return -1;

        return target;
    }

    /// <summary>
    /// Strict positivity of one constructor field: no member of the family to the left of an
    /// arrow, and any occurrence a valid application of a member.
    /// </summary>
    /// <returns>The member the field recurses on, or -1 for a non-recursive field.</returns>
    /// <remarks>
    /// This is the check that keeps the system consistent. Admitting
    /// <c>inductive Bad | c : (Bad -> Bad) -> Bad</c> yields a fixed point of the identity and
    /// from there a proof of False.
    /// </remarks>
    private int CheckFieldPositivity(
        ExprId fieldType,
        Dictionary<int, int> members,
        ExprId[] memberConstants,
        uint[] memberIndexCounts,
        List<Binder> parameters)
    {
        ExprId cur = Whnf(fieldType);
        if (!OccursAny(members, cur)) return -1;

        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            Burn();
            ExprId dom = _a.BindingDomain(cur);
            if (OccursAny(members, dom))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "the inductive occurs to the left of an arrow in a constructor argument");

            ExprId fv = PushLocal(dom);
            cur = Whnf(Subst.Instantiate1(_a, _a.BindingBody(cur), fv));
            if (!OccursAny(members, cur)) return -1;
        }

        int target = ValidFamilyApplication(cur, members, memberConstants, memberIndexCounts, parameters);
        if (target < 0)
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "the inductive occurs in a position that is not strictly positive");
        return target;
    }

    /// <summary>Rebuilds a lambda telescope around a body.</summary>
    private ExprId MkLambda(List<Binder> binders, ExprId body)
    {
        for (int i = binders.Count - 1; i >= 0; i--)
        {
            Binder b = binders[i];
            body = Subst.Abstract(_a, body, [_a.FVarId(b.FVar)]);
            body = _a.Lam(b.Name, b.Domain, body, b.Info);
        }
        return body;
    }

    /// <summary>
    /// Iota reduction: a recursor applied to a constructor application reduces to the
    /// corresponding minor premise, applied to the constructor's fields and then to an
    /// induction hypothesis for each recursive field.
    /// </summary>
    internal bool TryIota(ExprId e, out ExprId result)
    {
        result = default;

        // Head first. Iota is attempted on every term weak-head-normalized, and all but a small
        // fraction are not a saturated recursor application at all — the argument list built for
        // those was allocated and discarded.
        ExprId head = SpineHead(e, out int argCount);
        if (_a.Kind(head) != ExprKind.Const) return false;

        RecursorMeta? rec = FindRecursor(_a.ConstName(head));
        if (rec is null || argCount < rec.Arity) return false;

        using Spine args = SpineOf(e);
        ExprId major = Whnf(args[rec.MajorPosition]);

        // A recursor applied to a numeral must still compute, so the literal is rewritten
        // one constructor deep first.
        if (TryExpandNatLit(major, out ExprId expandedMajor)) major = Whnf(expandedMajor);
        else if (TryExpandStrLit(major, out ExprId expandedStr)) major = Whnf(expandedStr);

        // K-like reduction. For a subsingleton such as Eq there is exactly one constructor
        // and no fields, so any proof of `a = a` is definitionally the reflexivity proof
        // whether or not it is written as one. Without this, `Eq.rec` applied to an opaque
        // hypothesis never computes, and a large fraction of real proofs stop dead.
        // The only thing that should suppress K is the major premise *already* being a
        // constructor application, which needs no rewriting. An earlier version also skipped
        // when the major was a Const — but an opaque hypothesis is a Const, and that is
        // precisely the case K exists to handle, so the rule never fired where it mattered.
        if (rec.IsK && !IsConstructorApplication(major))
        {
            if (TryCanonicalConstructor(rec, args[rec.MajorPosition], out ExprId canonical))
                major = canonical;
        }

        // Structure eta, applied to the major premise rather than to a comparison.
        //
        // A value of a single-constructor type is its own reassembly, so an opaque `u : Unit`
        // is definitionally `PUnit.unit` and a recursor applied to it must still compute.
        // Without this, `sizeOf u` for any structure-typed variable is stuck, and the whole
        // sizeOf family of generated theorems fails.
        if (!IsConstructorApplication(major)
            && TryEtaExpandStructure(rec.InductiveName, major, out ExprId reassembled))
            major = Whnf(reassembled);

        using Spine ctorArgs = SpineOf(major);
        ExprId ctorHead = ctorArgs.Head;
        if (_a.Kind(ctorHead) != ExprKind.Const) return false;

        ConstructorMeta? ctor = FindConstructor(_a.ConstName(ctorHead));
        if (ctor is null || ctor.InductiveName != rec.InductiveName) return false;
        if (ctorArgs.Count != ctor.NumParams + ctor.NumFields) return false;

        // An exported rule already encodes the whole right-hand side, including whatever
        // induction hypotheses the encoding calls for. Applied to the recursor's parameters,
        // motives and minor premises, then to the constructor's fields.
        if (rec.Rules is { } rules && rules.TryGetValue(ctor.Name.Value, out (uint NFields, ExprId Rhs) rule))
        {
            if (rule.NFields != ctor.NumFields) return false;

            int prefixLen = (int)(rec.NumParams + rec.NumMotives + rec.NumMinors);
            ExprId fromRule = InstantiateLevelsIn(rule.Rhs,
                _env.Get(rec.Name).LevelParams, _a.ConstLevels(head));

            fromRule = Apply(fromRule, in args, 0, prefixLen);
            fromRule = Apply(fromRule, in ctorArgs, (int)ctor.NumParams, (int)ctor.NumFields);

            for (int i = rec.Arity; i < args.Count; i++)
                fromRule = _a.App(fromRule, args[i]);

            result = fromRule;
            return true;
        }

        MutualRecursorCase? mutualCase = null;
        if (rec.MutualCases is { } mutualCases && !mutualCases.TryGetValue(ctor.Name.Value, out mutualCase))
            return false;

        int minorOffset = mutualCase is null ? (int)ctor.Cidx : (int)mutualCase.MinorIndex;
        int minorIndex = (int)(rec.NumParams + rec.NumMotives) + minorOffset;
        ExprId reduct = Apply(args[minorIndex], in ctorArgs, (int)ctor.NumParams, (int)ctor.NumFields);

        // An induction hypothesis per recursive field: the recursor applied again, under
        // whatever binders that field itself takes.
        int prefix = (int)(rec.NumParams + rec.NumMotives + rec.NumMinors);
        int[] recursiveFields = mutualCase is null ? rec.RecursiveFields[ctor.Cidx] : mutualCase.FieldIndices;
        for (int recursiveIndex = 0; recursiveIndex < recursiveFields.Length; recursiveIndex++)
        {
            int fi = recursiveFields[recursiveIndex];
            ExprId field = ctorArgs[(int)ctor.NumParams + fi];
            (List<Binder> ys, ExprId body) = OpenTelescope(Infer(field));
            using Spine indArgs = SpineOf(Whnf(body));
            ExprId indHead = indArgs.Head;

            NameId targetRecursor = mutualCase is null ? rec.Name : mutualCase.TargetRecursors[recursiveIndex];
            RecursorMeta? target = FindRecursor(targetRecursor);
            if (target is null
                || _a.Kind(indHead) != ExprKind.Const
                || _a.ConstName(indHead) != target.InductiveName)
                return false;

            int targetTypeParameters = (int)target.MajorTypeParameterCount;
            if (indArgs.Count < targetTypeParameters) return false;
            ExprId applied = Apply(field, FVarsOf(ys));
            ExprId recursiveHead = targetRecursor == rec.Name
                ? head
                : _a.Const(targetRecursor, _a.ConstLevels(head));
            ExprId call = Apply(
                Apply(Apply(recursiveHead, in args, 0, prefix), in indArgs,
                    targetTypeParameters, indArgs.Count - targetTypeParameters),
                [applied]);

            reduct = _a.App(reduct, MkLambda(ys, call));
        }

        // Anything applied beyond the recursor's arity carries over.
        for (int i = rec.Arity; i < args.Count; i++)
            reduct = _a.App(reduct, args[i]);

        result = reduct;
        return true;
    }

    /// <summary>
    /// Rebuilds a value of a single-constructor type as that constructor applied to the
    /// projections of the value.
    /// </summary>
    private bool TryEtaExpandStructure(NameId inductiveName, ExprId value, out ExprId rebuilt)
    {
        rebuilt = default;
        if (!TryEtaStructureConstructor(inductiveName, out NameId ctorName)) return false;

        ConstructorMeta? meta = FindConstructor(ctorName);
        if (meta is null) return false;

        // The value must actually inhabit this structure; the parameters come from its type.
        ExprId type;
        try { type = Whnf(Infer(value)); }
        catch (TypeCheckException) { return false; }

        using Spine spine = SpineOf(type);
        ExprId head = spine.Head;
        if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != inductiveName) return false;
        if (spine.Count < meta.NumParams) return false;

        // A proof is never taken apart. `Exists` has one constructor and no indices, so it is
        // shaped like a structure, but reassembling `h : ∃ x, p x` as `⟨h.1, h.2⟩` would put a
        // witness on the table that no rule allows anyone to extract. Any two proofs of one
        // proposition are equal already, so nothing is lost by leaving a proof whole.
        if (IsProp(type)) return false;

        ExprId result = _a.Const(ctorName, _a.ConstLevels(head));
        for (int i = 0; i < meta.NumParams; i++) result = _a.App(result, spine[i]);
        for (uint i = 0; i < meta.NumFields; i++)
            result = _a.App(result, _a.Proj(inductiveName, i, value));

        rebuilt = result;
        return true;
    }

    private bool IsConstructorApplication(ExprId e)
    {
        using Spine spine = SpineOf(e);
        return _a.Kind(spine.Head) == ExprKind.Const
            && FindConstructor(_a.ConstName(spine.Head)) is not null;
    }

    /// <summary>
    /// For a subsingleton eliminator, rebuilds the unique constructor application inhabiting
    /// the major premise's type.
    /// </summary>
    /// <remarks>
    /// Only sound because the inductive is a proposition with a single field-free
    /// constructor: every inhabitant of the type is definitionally that constructor, so
    /// substituting it changes nothing. The constructed term's type is checked against the
    /// major premise's own type rather than assumed to match, since the indices have to agree.
    /// </remarks>
    private bool TryCanonicalConstructor(RecursorMeta rec, ExprId major, out ExprId canonical)
    {
        canonical = default;
        if (rec.CtorNames.Length != 1 || rec.CtorFieldCounts[0] != 0) return false;

        ExprId majorType;
        try { majorType = Whnf(Infer(major)); }
        catch (TypeCheckException) { return false; }

        using Spine spine = SpineOf(majorType);
        ExprId head = spine.Head;
        if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != rec.InductiveName) return false;
        if (spine.Count < rec.NumParams) return false;

        ExprId ctorApp = _a.Const(rec.CtorNames[0], _a.ConstLevels(head));
        for (int i = 0; i < rec.NumParams; i++)
            ctorApp = _a.App(ctorApp, spine[i]);

        try
        {
            if (!IsDefEq(Infer(ctorApp), majorType)) return false;
        }
        catch (TypeCheckException) { return false; }

        canonical = ctorApp;
        return true;
    }

    /// <summary>Rebuilds a pi telescope around a body, abstracting the free variables back out.</summary>
    /// <remarks>
    /// Abstraction proceeds innermost-first, so each domain is itself abstracted over the
    /// binders that precede it — a later domain may legitimately mention an earlier variable.
    /// </remarks>
    private ExprId MkForall(List<Binder> binders, ExprId body)
    {
        for (int i = binders.Count - 1; i >= 0; i--)
        {
            Binder b = binders[i];
            body = Subst.Abstract(_a, body, [_a.FVarId(b.FVar)]);
            body = _a.Forall(b.Name, b.Domain, body, b.Info);
        }
        return body;
    }

    private ExprId Apply(ExprId f, IReadOnlyList<ExprId> args)
    {
        foreach (ExprId arg in args) f = _a.App(f, arg);
        return f;
    }

    private ExprId Apply(ExprId f, in Spine args, int start, int count)
    {
        for (int i = start; i < start + count; i++) f = _a.App(f, args[i]);
        return f;
    }

    private static List<ExprId> Slice(in Spine args, int start, int count)
    {
        var result = new List<ExprId>(count);
        for (int i = 0; i < count; i++) result.Add(args[start + i]);
        return result;
    }

    private static List<ExprId> FVarsOf(IEnumerable<Binder> binders)
    {
        var result = new List<ExprId>();
        foreach (Binder b in binders) result.Add(b.FVar);
        return result;
    }

    /// <summary>True when a constant occurs anywhere in a term.</summary>
    private bool Occurs(NameId name, ExprId root)
    {
        var seen = new HashSet<uint>();
        var stack = new Stack<ExprId>();
        stack.Push(root);

        while (stack.Count > 0)
        {
            ExprId e = stack.Pop();
            if (!seen.Add(e.Value)) continue;

            switch (_a.Kind(e))
            {
                case ExprKind.Const:
                    if (_a.ConstName(e) == name) return true;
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
                    stack.Push(_a.ProjExpr(e));
                    break;
            }
        }

        return false;
    }

    // ---- admission -------------------------------------------------------

    /// <summary>The constants admitted while an admission is open, in order.</summary>
    private readonly List<NameId> _admitted = [];
    private int _openAdmissions;

    /// <summary>
    /// Opens an admission: every inductive declaration admitted until it is disposed is
    /// withdrawn again unless <see cref="InductiveAdmission.Commit"/> was called.
    /// </summary>
    /// <remarks>
    /// Lean adds an inductive declaration to a copy of the environment and keeps the copy only
    /// when every check has passed. The kernel does the same for its own checks by itself. A
    /// caller that checks more after the kernel is done, as the driver compares the recursors
    /// an export states with the ones derived, opens an admission around both so that a
    /// rejection there also leaves the environment as it was.
    /// </remarks>
    public InductiveAdmission OpenAdmission()
    {
        _openAdmissions++;
        return new InductiveAdmission(this, _admitted.Count);
    }

    internal void CloseAdmission(int mark, bool committed)
    {
        _openAdmissions--;
        if (!committed) Withdraw(mark);
        if (_openAdmissions == 0) _admitted.Clear();
    }

    /// <summary>Admits one constant of an inductive declaration.</summary>
    private void Admit(ConstantInfo info)
    {
        _env.Add(info);
        _admitted.Add(info.Name);
        InvalidateEnvironmentCaches();
    }

    /// <summary>Withdraws every constant admitted since <paramref name="mark"/>, with what is kept about it.</summary>
    private void Withdraw(int mark)
    {
        for (int i = _admitted.Count - 1; i >= mark; i--)
        {
            NameId name = _admitted[i];
            _env.Withdraw(name);
            _ctorMeta.Remove(name.Value);
            _recMeta.Remove(name.Value);
            _inductives.Remove(name.Value);
            _structures.Remove(name.Value);
        }

        _admitted.RemoveRange(mark, _admitted.Count - mark);

        // Every memo may hold an answer that relied on a withdrawn constant.
        InvalidateEnvironmentCaches();
        EmptyCache(ref _inferCache);
        EmptyCache(ref _constLevelCache);
    }

    /// <summary>
    /// Checks an inductive family, admits it with its constructors, and generates and admits
    /// its recursor.
    /// </summary>
    /// <param name="recursorName">
    /// The name to give the generated recursor. Supplied by the caller so that the kernel
    /// need not carry a name table.
    /// </param>
    public RecursorMeta AddInductive(InductiveDecl decl, NameId recursorName)
        => AddInductiveFamily([decl], [recursorName])[0];

    /// <summary>
    /// Checks an inductive family, mutual or nested or both, and generates its recursors.
    /// </summary>
    /// <param name="members">The types the family declares, in order.</param>
    /// <param name="recursorNames">The name of each declared type's recursor.</param>
    /// <param name="auxiliaryRecursorName">
    /// Names the recursor of the n-th auxiliary member, counting from one. A family has
    /// auxiliary members when a constructor mentions it inside another inductive, as
    /// <c>Tree</c> does in <c>node : List Tree → Tree</c>. Without this the kernel has no name
    /// to give those recursors and rejects such a family.
    /// </param>
    /// <returns>The recursors of the declared types, then those of the auxiliary members.</returns>
    /// <remarks>
    /// <para>
    /// A nested occurrence <c>J As</c>, with <c>J</c> an inductive that already exists and the
    /// family mentioned in its parameters <c>As</c>, is treated as one more member of the
    /// family: a type whose constructors are <c>J</c>'s constructors at those parameters. This
    /// is the same construction the reference kernel performs by declaring auxiliary types and
    /// translating back. Here the auxiliary member is never given a name of its own. It is
    /// <c>J As</c> throughout, so nothing has to be translated back and nothing extra enters
    /// the environment.
    /// </para>
    /// <para>
    /// Every rule then applies to the enlarged family as it would to a mutual one: strict
    /// positivity through the container's own constructors, one universe for all members,
    /// and elimination into every universe only when the family is never a proposition.
    /// </para>
    /// </remarks>
    public RecursorMeta[] AddInductiveFamily(
        InductiveDecl[] members,
        NameId[] recursorNames,
        Func<int, NameId>? auxiliaryRecursorName = null)
    {
        ArgumentNullException.ThrowIfNull(members);
        ArgumentNullException.ThrowIfNull(recursorNames);
        if (members.Length == 0 || members.Length != recursorNames.Length)
            throw new ArgumentException("a family needs one recursor name per member");

        // All or nothing: a declaration that fails any check leaves no constant behind.
        using InductiveAdmission admission = OpenAdmission();
        RecursorMeta[] result = members.Length == 1 && !HasNestedOccurrence(members[0])
            ? [AddInductiveSingle(members[0], recursorNames[0])]
            : AddInductiveFamilyCore(members, recursorNames, auxiliaryRecursorName);
        admission.Commit();
        return result;
    }

    private RecursorMeta[] AddInductiveFamilyCore(
        InductiveDecl[] members,
        NameId[] recursorNames,
        Func<int, NameId>? auxiliaryRecursorName)
    {
        ResetFuel();
        int nParams = checked((int)members[0].NumParams);
        NameId[] levelParams = members[0].LevelParams;

        CheckNoDuplicateLevelParams(levelParams);
        foreach (InductiveDecl member in members)
        {
            CheckLevelParamsDeclared(levelParams, member.Type);
            foreach (ConstructorDecl ctorDecl in member.Ctors)
                CheckLevelParamsDeclared(levelParams, ctorDecl.Type);
        }
        CheckFamilyNamesAreNew(members, recursorNames);

        var declared = new Dictionary<int, int>();
        for (int i = 0; i < members.Length; i++)
        {
            declared.Add(members[i].Name.Value, i);
            if (members[i].NumParams != nParams)
                throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                    "all members of a family must have the same number of parameters");
            if (!SameNames(members[i].LevelParams, levelParams))
                throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                    "all members of a family must share their universe parameters");
        }

        var indLevels = new LevelId[levelParams.Length];
        for (int i = 0; i < indLevels.Length; i++) indLevels[i] = _lv.Param(levelParams[i]);
        CheckUniformOccurrences(members, nParams, indLevels);

        // One parameter telescope for the whole family, taken from the first member as
        // written. Every other type must begin with the same parameters up to definitional
        // equality and weak head normal form, and every constructor with the same parameters
        // as written.
        EnsureSort(members[0].Type);
        (List<Binder> sharedParams, ExprId afterParams) = OpenFirstTypeParameters(members[0].Type, nParams);

        var context = new FamilyContext(declared, sharedParams);
        List<FamilyMember> family = context.Members;
        for (int i = 0; i < members.Length; i++)
        {
            InductiveDecl member = members[i];
            if (i > 0)
            {
                EnsureSort(member.Type);
                afterParams = InstantiateTypeParameters(member.Type, sharedParams);
            }

            (List<Binder> indices, LevelId level) = OpenIndicesAndSort(afterParams, member.NumIndices);
            ExprId head = _a.Const(member.Name, indLevels);
            family.Add(new FamilyMember(member.Name, isAuxiliary: false, head,
                Apply(head, FVarsOf(sharedParams)), indices, level, (uint)nParams));
        }

        // All type formers must exist before any constructor is inspected: a constructor may
        // mention any member, and positivity below is what keeps that admission sound.
        foreach (InductiveDecl member in members)
            Admit(new ConstantInfo(ConstantKind.Inductive, member.Name, levelParams,
                member.Type, null, ReducibilityKind.Opaque, _env.HeightOf(_a, member.Type)));

        for (int i = 0; i < members.Length; i++)
        {
            foreach (ConstructorDecl ctor in members[i].Ctors)
            {
                EnsureSort(ctor.Type);
                ExprId body = InstantiateSharedParameters(ctor.Type, sharedParams,
                    "a constructor does not begin with the family's parameters");
                family[i].Constructors.Add(new FamilyConstructor(ctor.Name, ctor.Type,
                    Apply(_a.Const(ctor.Name, indLevels), FVarsOf(sharedParams)), body));
            }
        }

        // Find the nested occurrences. The list grows while it is walked: an auxiliary
        // member's constructors are searched in their turn, which is how `List (List Tree)`
        // brings in `List Tree` as well.
        for (int i = 0; i < family.Count; i++)
            for (int c = 0; c < family[i].Constructors.Count; c++)
                RegisterNestedOccurrences(context, family[i].Constructors[c].Body);

        int auxiliaryCount = family.Count - members.Length;
        if (auxiliaryCount > 0 && auxiliaryRecursorName is null)
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "the family occurs nested inside another inductive and no names were supplied for " +
                "the recursors of its auxiliary members");

        var allRecursorNames = new NameId[family.Count];
        var claimed = new HashSet<int>();
        for (int i = 0; i < family.Count; i++)
        {
            allRecursorNames[i] = i < members.Length
                ? recursorNames[i]
                : auxiliaryRecursorName!(i - members.Length + 1);
            if (!claimed.Add(allRecursorNames[i].Value)
                || (i >= members.Length && _env.Contains(allRecursorNames[i])))
                throw new InductiveException(InductiveErrorCode.BadTelescope,
                    $"constant #{allRecursorNames[i].Value} is already declared");
        }

        // The same universe, not the same expression: `Sort ((max u v) + 1)` and
        // `Sort (max (u + 1) (v + 1))` are one universe written two ways, and a container
        // instantiated at the family's level routinely arrives in the other form.
        LevelId familyLevel = _lv.Normalize(family[0].Level);
        for (int i = 1; i < family.Count; i++)
            if (!_lv.Equiv(family[i].Level, familyLevel))
                throw new InductiveException(InductiveErrorCode.BadElimination,
                    "the members of a family, including the inductives it is nested in, must live in one universe");
        bool familyIsProp = _lv.IsZero(familyLevel);

        // Check every constructor, the auxiliary members' included. A container that is not
        // positive in its parameter is caught here, on the constructor that makes it so.
        var constructors = new List<FamilyConstructorState>();
        var pendingConstructors = new List<(ConstantInfo Info, ConstructorMeta Meta)>();
        bool familyIsRecursive = false;
        for (int owner = 0; owner < family.Count; owner++)
        {
            FamilyMember member = family[owner];
            for (int cidx = 0; cidx < member.Constructors.Count; cidx++)
            {
                FamilyConstructor ctor = member.Constructors[cidx];
                (List<Binder> fields, ExprId conclusion) = OpenManifestTelescope(ctor.Body);
                familyIsRecursive |= MentionsDeclaredType(context.Declared, fields);
                var recursiveFields = new List<int>();
                var recursiveTargets = new List<int>();
                for (int fi = 0; fi < fields.Count; fi++)
                {
                    if (!familyIsProp)
                    {
                        LevelId fieldLevel = EnsureSort(fields[fi].Domain);
                        if (!_lv.Leq(fieldLevel, member.Level))
                            throw new InductiveException(InductiveErrorCode.UniverseTooLarge,
                                $"field {fi} of a constructor lives above the inductive's universe");
                    }

                    int target = CheckFamilyFieldPositivity(context, fields[fi].Domain);
                    if (target >= 0)
                    {
                        recursiveFields.Add(fi);
                        recursiveTargets.Add(target);
                    }
                }

                if (FamilyApplication(context, conclusion) != owner)
                    throw new InductiveException(InductiveErrorCode.BadConclusion,
                        "a constructor must conclude in the member it belongs to, applied to the " +
                        "family's parameters and to indices that do not mention the family");

                using Spine args = SpineOf(conclusion);
                var state = new FamilyConstructorState(owner, ctor, fields,
                    Slice(in args, (int)member.TypeParameterCount, member.Indices.Count),
                    [.. recursiveFields], [.. recursiveTargets]);
                constructors.Add(state);

                if (!member.IsAuxiliary)
                    pendingConstructors.Add((
                        new ConstantInfo(ConstantKind.Constructor, ctor.Name, levelParams,
                            ctor.DeclaredType, null, ReducibilityKind.Opaque, _env.HeightOf(_a, ctor.DeclaredType)),
                        new ConstructorMeta(ctor.Name, member.InductiveName, (uint)cidx, (uint)nParams,
                            (uint)fields.Count)));
            }
        }

        // As in Lean, no constructor exists until every constructor has been checked, so a
        // constructor type cannot mention one.
        foreach ((ConstantInfo info, ConstructorMeta meta) in pendingConstructors)
        {
            Admit(info);
            _ctorMeta[info.Name.Value] = meta;
        }

        // A family of more than one type eliminates into every universe only when it is
        // certainly not a proposition: subsingleton elimination is never granted to several
        // types at once, and an auxiliary member counts as one.
        bool largeElim = IsNeverZero(family[0].Level);
        NameId motiveUniverse = largeElim ? MotiveUniverseName(members[0]) : NameId.Anonymous;
        LevelId motiveLevel = largeElim ? _lv.Param(motiveUniverse) : LevelArena.Zero;
        NameId[] recLevels = largeElim ? Prepend(motiveUniverse, levelParams) : levelParams;

        var motives = new List<Binder>(family.Count);
        foreach (FamilyMember member in family)
        {
            List<Binder> indices = Consumed(FreshCopy(member.Indices));
            ExprId majorType = Apply(member.Applied, FVarsOf(indices));
            var major = new Binder(PushLocal(majorType), majorType, member.InductiveName, BinderInfo.Default);
            ExprId motiveType = MkForall([.. indices, major], _a.Sort(motiveLevel));
            motives.Add(new Binder(PushLocal(motiveType), motiveType, member.InductiveName, BinderInfo.Default));
        }

        var minors = new List<Binder>(constructors.Count);
        foreach (FamilyConstructorState constructor in constructors)
        {
            ExprId ctorApp = Apply(constructor.Constructor.Applied, FVarsOf(constructor.Fields));
            ExprId conclusion = Apply(Apply(motives[constructor.Owner].FVar, constructor.Indices), [ctorApp]);
            var telescope = Consumed(constructor.Fields);
            for (int r = 0; r < constructor.RecursiveFields.Length; r++)
            {
                int target = constructor.RecursiveTargets[r];
                ExprId ih = FamilyInductionHypothesis(context, target, motives[target].FVar,
                    constructor.Fields[constructor.RecursiveFields[r]]);
                telescope.Add(new Binder(PushLocal(ih), ih, constructor.Constructor.Name, BinderInfo.Default));
            }
            ExprId minor = MkForall(telescope, conclusion);
            minors.Add(new Binder(PushLocal(minor), minor, constructor.Constructor.Name, BinderInfo.Default));
        }

        // What each recursor does on each of its own member's constructors. Two auxiliary
        // members can share a constructor name (`List A` and `List B` both have `List.cons`),
        // so the table is per recursor and not one for the family.
        var cases = new Dictionary<int, MutualRecursorCase>[family.Count];
        var ownNames = new List<NameId>[family.Count];
        var ownFieldCounts = new List<uint>[family.Count];
        var ownRecursive = new List<int[]>[family.Count];
        for (int i = 0; i < family.Count; i++)
        {
            cases[i] = [];
            ownNames[i] = [];
            ownFieldCounts[i] = [];
            ownRecursive[i] = [];
        }

        // The computation rules, as Lean states them, so that the ones an export states can be
        // compared with them. Reduction does not use these: it builds the same reduct itself.
        List<Binder> recParams = RecursorParams(sharedParams);
        List<Binder> rulePrefix = RulePrefix(sharedParams, motives, minors);
        var recLevelArgs = new LevelId[recLevels.Length];
        for (int l = 0; l < recLevels.Length; l++) recLevelArgs[l] = _lv.Param(recLevels[l]);
        var ownRules = new List<ExprId>[family.Count];
        for (int i = 0; i < family.Count; i++) ownRules[i] = [];

        for (int i = 0; i < constructors.Count; i++)
        {
            FamilyConstructorState constructor = constructors[i];
            var hypotheses = new List<ExprId>(constructor.RecursiveFields.Length);
            for (int r = 0; r < constructor.RecursiveFields.Length; r++)
            {
                int target = constructor.RecursiveTargets[r];
                hypotheses.Add(InductionHypothesisValue(
                    _a.Const(allRecursorNames[target], recLevelArgs), rulePrefix,
                    (int)context.Members[target].TypeParameterCount,
                    constructor.Fields[constructor.RecursiveFields[r]]));
            }
            ownRules[constructor.Owner].Add(
                RuleRightHandSide(rulePrefix, minors[i].FVar, constructor.Fields, hypotheses));

            var targets = new NameId[constructor.RecursiveTargets.Length];
            for (int r = 0; r < targets.Length; r++)
                targets[r] = allRecursorNames[constructor.RecursiveTargets[r]];
            cases[constructor.Owner][constructor.Constructor.Name.Value] =
                new MutualRecursorCase((uint)i, constructor.RecursiveFields, targets);
            ownNames[constructor.Owner].Add(constructor.Constructor.Name);
            ownFieldCounts[constructor.Owner].Add((uint)constructor.Fields.Count);
            ownRecursive[constructor.Owner].Add(constructor.RecursiveFields);
        }

        var result = new RecursorMeta[family.Count];
        for (int i = 0; i < family.Count; i++)
        {
            FamilyMember member = family[i];
            List<Binder> indices = Consumed(FreshCopy(member.Indices));
            ExprId majorType = Apply(member.Applied, FVarsOf(indices));
            var major = new Binder(PushLocal(majorType), majorType, member.InductiveName, BinderInfo.Default);
            ExprId recResult = Apply(Apply(motives[i].FVar, FVarsOf(indices)), [major.FVar]);
            var telescope = new List<Binder>(recParams);
            telescope.AddRange(motives);
            telescope.AddRange(minors);
            telescope.AddRange(indices);
            telescope.Add(major);
            ExprId recType = MkForall(InferImplicit(telescope), recResult);
            EnsureSort(recType);

            if (!member.IsAuxiliary)
            {
                InductiveDecl decl = members[i];
                if (decl.Ctors.Length == 1 && decl.NumIndices == 0)
                    RegisterStructure(decl.Name, decl.Ctors[0].Name, supportsEta: !familyIsRecursive);

                var memberNames = new NameId[members.Length];
                for (int m = 0; m < members.Length; m++) memberNames[m] = members[m].Name;
                _inductives[decl.Name.Value] = new InductiveMeta(decl.Name, levelParams, decl.NumParams,
                    decl.NumIndices, memberNames, [.. ownNames[i]], (uint)auxiliaryCount);
            }

            var rec = new RecursorMeta(allRecursorNames[i], member.InductiveName, (uint)nParams,
                (uint)member.Indices.Count, (uint)family.Count, (uint)constructors.Count,
                [.. ownNames[i]], [.. ownFieldCounts[i]], [.. ownRecursive[i]], isK: false,
                majorTypeParameterCount: member.TypeParameterCount)
            {
                MutualCases = cases[i],
                RuleRightHandSides = [.. ownRules[i]],
            };
            Admit(new ConstantInfo(ConstantKind.Recursor, allRecursorNames[i], recLevels,
                recType, null, ReducibilityKind.Opaque, _env.HeightOf(_a, recType)));
            _recMeta[allRecursorNames[i].Value] = rec;
            result[i] = rec;
        }

        return result;
    }

    // ---- families: members, nested occurrences ---------------------------

    /// <summary>
    /// One type of a family being checked: a declared type, or an existing inductive applied
    /// to parameters that mention the family.
    /// </summary>
    private sealed class FamilyMember(
        NameId inductiveName,
        bool isAuxiliary,
        ExprId head,
        ExprId applied,
        List<Binder> indices,
        LevelId level,
        uint typeParameterCount)
    {
        /// <summary>The declared type's name, or the name of the inductive it is nested in.</summary>
        public NameId InductiveName { get; } = inductiveName;
        public bool IsAuxiliary { get; } = isAuxiliary;

        /// <summary>The type former with its universe arguments.</summary>
        public ExprId Head { get; } = head;

        /// <summary>The member applied to its parameters: <c>T params</c>, or <c>J As</c>.</summary>
        public ExprId Applied { get; } = applied;
        public List<Binder> Indices { get; } = indices;
        public LevelId Level { get; } = level;

        /// <summary>How many arguments of the type are parameters: the family's, or <c>J</c>'s.</summary>
        public uint TypeParameterCount { get; } = typeParameterCount;
        public List<FamilyConstructor> Constructors { get; } = [];
    }

    /// <param name="Name">The constructor's name. An auxiliary member has the container's.</param>
    /// <param name="DeclaredType">The type as declared, parameters and all.</param>
    /// <param name="Applied">The constructor applied to its type's parameters.</param>
    /// <param name="Body">Its type with those parameters in place: fields, then conclusion.</param>
    private sealed record FamilyConstructor(NameId Name, ExprId DeclaredType, ExprId Applied, ExprId Body);

    private sealed record FamilyConstructorState(
        int Owner,
        FamilyConstructor Constructor,
        List<Binder> Fields,
        List<ExprId> Indices,
        int[] RecursiveFields,
        int[] RecursiveTargets);

    private sealed class FamilyContext(Dictionary<int, int> declared, List<Binder> parameters)
    {
        /// <summary>The declared types' names, mapped to their position in the family.</summary>
        public Dictionary<int, int> Declared { get; } = declared;
        public List<Binder> Parameters { get; } = parameters;
        public List<FamilyMember> Members { get; } = [];

        /// <summary>Auxiliary members by the term they stand for, <c>J As</c>.</summary>
        public Dictionary<uint, int> Auxiliary { get; } = [];
    }

    /// <summary>What the kernel keeps about an inductive type it has admitted.</summary>
    private readonly Dictionary<int, InductiveMeta> _inductives = [];

    public InductiveMeta? FindInductive(NameId n)
        => _inductives.TryGetValue(n.Value, out InductiveMeta? m) ? m : null;

    /// <summary>
    /// Requires the type of a family member after the first to begin with the family's
    /// parameters, and returns what follows them.
    /// </summary>
    /// <remarks>
    /// As in Lean's <c>check_inductive_types</c>: the type is put in weak head normal form
    /// before and after each parameter, and each parameter's type need only be definitionally
    /// equal to the first member's.
    /// </remarks>
    private ExprId InstantiateTypeParameters(ExprId type, List<Binder> parameters)
    {
        ExprId cur = Whnf(type);
        foreach (Binder parameter in parameters)
        {
            if (_a.Kind(cur) != ExprKind.ForallE || !IsDefEq(_a.BindingDomain(cur), parameter.Domain))
                throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                    "the members of a family do not share one parameter telescope");
            cur = Whnf(Subst.Instantiate1(_a, _a.BindingBody(cur), parameter.FVar));
        }

        return cur;
    }

    /// <summary>
    /// Requires a constructor type to begin, as written, with the family's parameters and
    /// returns what follows them.
    /// </summary>
    private ExprId InstantiateSharedParameters(ExprId type, List<Binder> parameters, string complaint)
    {
        ExprId cur = type;
        foreach (Binder parameter in parameters)
        {
            if (_a.Kind(cur) != ExprKind.ForallE || !IsDefEq(_a.BindingDomain(cur), parameter.Domain))
                throw new InductiveException(InductiveErrorCode.ParameterMismatch, complaint);
            cur = Subst.Instantiate1(_a, _a.BindingBody(cur), parameter.FVar);
        }

        return cur;
    }

    /// <summary>
    /// Instantiates the parameters of an existing inductive or constructor type, which must
    /// be written out, with the parameters of a nested occurrence.
    /// </summary>
    /// <remarks>
    /// Lean's <c>instantiate_pi_params</c> reads them as written. A member of a mutual family
    /// other than the first may have been admitted with parameters behind a definition, and
    /// Lean then refuses to nest a new family inside it.
    /// </remarks>
    private ExprId InstantiateLeadingBinders(ExprId type, in Spine args, int count)
    {
        ExprId cur = type;
        for (int i = 0; i < count; i++)
        {
            if (_a.Kind(cur) != ExprKind.ForallE)
                throw new InductiveException(InductiveErrorCode.BadTelescope,
                    "a nested occurrence is in an inductive whose parameters are not written out");
            cur = Subst.Instantiate1(_a, _a.BindingBody(cur), args[i]);
        }

        return cur;
    }

    /// <summary>
    /// Whether a term is an existing inductive applied to parameters that mention the family.
    /// </summary>
    private bool IsNestedOccurrence(Dictionary<int, int> declared, ExprId e, out InductiveMeta? container)
    {
        container = null;
        ExprId head = SpineHead(e, out int argCount);
        if (_a.Kind(head) != ExprKind.Const) return false;

        NameId name = _a.ConstName(head);
        if (declared.ContainsKey(name.Value)
            || !_inductives.TryGetValue(name.Value, out InductiveMeta? meta)
            || argCount < meta.NumParams
            || _a.ConstLevels(head).Length != meta.LevelParams.Length)
            return false;

        using Spine args = SpineOf(e);
        for (int i = 0; i < meta.NumParams; i++)
        {
            if (OccursAny(declared, args[i]))
            {
                container = meta;
                return true;
            }
        }

        return false;
    }

    /// <summary>Whether any constructor of a declared type mentions it inside another inductive.</summary>
    private bool HasNestedOccurrence(InductiveDecl decl)
    {
        var declared = new Dictionary<int, int> { [decl.Name.Value] = 0 };
        var seen = new HashSet<uint>();
        var stack = new Stack<ExprId>();
        foreach (ConstructorDecl ctor in decl.Ctors) stack.Push(ctor.Type);

        while (stack.Count > 0)
        {
            ExprId e = stack.Pop();
            if (!seen.Add(e.Value)) continue;
            if (_a.Kind(e) == ExprKind.App && IsNestedOccurrence(declared, e, out _)) return true;
            PushChildren(stack, e);
        }

        return false;
    }

    /// <summary>Pushes a term's children so that they are visited left to right.</summary>
    private void PushChildren(Stack<ExprId> stack, ExprId e)
    {
        switch (_a.Kind(e))
        {
            case ExprKind.App:
                stack.Push(_a.AppArg(e));
                stack.Push(_a.AppFn(e));
                break;
            case ExprKind.Lam:
            case ExprKind.ForallE:
                stack.Push(_a.BindingBody(e));
                stack.Push(_a.BindingDomain(e));
                break;
            case ExprKind.LetE:
                stack.Push(_a.LetBody(e));
                stack.Push(_a.LetValue(e));
                stack.Push(_a.LetType(e));
                break;
            case ExprKind.Proj:
                stack.Push(_a.ProjExpr(e));
                break;
        }
    }

    /// <summary>
    /// Finds the nested occurrences in one constructor and makes each a member of the family.
    /// </summary>
    /// <remarks>
    /// The order in which members are created is the order of their motives and minor premises
    /// in every recursor of the family, so it is part of what a recursor is. It follows the
    /// reference kernel: the term is walked outside in and left to right, an occurrence is
    /// taken whole without looking inside it, and when the inductive it names is itself one of
    /// several declared together, all of them become members, in their declared order.
    /// </remarks>
    private void RegisterNestedOccurrences(FamilyContext context, ExprId root)
    {
        var seen = new HashSet<uint>();
        var stack = new Stack<ExprId>();
        stack.Push(root);

        while (stack.Count > 0)
        {
            Burn();
            ExprId e = stack.Pop();
            if (!seen.Add(e.Value)) continue;

            if (_a.Kind(e) == ExprKind.App
                && IsNestedOccurrence(context.Declared, e, out InductiveMeta? container))
            {
                using Spine args = SpineOf(e);
                int np = (int)container!.NumParams;

                // The parameters become part of a type former shared by the whole family, so
                // they cannot refer to the arguments of the one constructor they appear in.
                for (int i = 0; i < np; i++)
                    if (_a.LooseBVars(args[i]) > 0)
                        throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                            "the parameters of a nested occurrence may not mention a constructor's own arguments");

                ExprId key = Apply(args.Head, in args, 0, np);
                if (!context.Auxiliary.ContainsKey(key.Value))
                    AddAuxiliaryMembers(context, container, in args);
                continue;
            }

            PushChildren(stack, e);
        }
    }

    /// <summary>
    /// Adds <c>J As</c> to the family, together with every type <c>J</c> was declared with.
    /// </summary>
    private void AddAuxiliaryMembers(FamilyContext context, InductiveMeta container, in Spine occurrence)
    {
        int np = (int)container.NumParams;
        LevelId[] levels = _a.ConstLevels(occurrence.Head).ToArray();

        foreach (NameId name in container.All)
        {
            InductiveMeta meta = _inductives[name.Value];
            ConstantInfo info = _env.Get(name);
            ExprId head = _a.Const(name, levels);
            ExprId applied = Apply(head, in occurrence, 0, np);

            ExprId type = InstantiateLeadingBinders(
                InstantiateLevelsIn(info.Type, info.LevelParams, levels), in occurrence, np);
            (List<Binder> indices, LevelId level) = OpenIndicesAndSort(type, meta.NumIndices);
            var member = new FamilyMember(name, isAuxiliary: true, head, applied, indices, level, (uint)np);
            foreach (NameId ctorName in meta.Constructors)
            {
                ConstantInfo ctor = _env.Get(ctorName);
                ExprId body = InstantiateLeadingBinders(
                    InstantiateLevelsIn(ctor.Type, ctor.LevelParams, levels), in occurrence, np);
                member.Constructors.Add(new FamilyConstructor(ctorName, ctor.Type,
                    Apply(_a.Const(ctorName, levels), in occurrence, 0, np), body));
            }

            context.Auxiliary[applied.Value] = context.Members.Count;
            context.Members.Add(member);
        }
    }

    /// <summary>
    /// Whether a term is a member of the family applied to its parameters, with no declared
    /// type occurring inside its indices.
    /// </summary>
    /// <returns>The member's position in the family, or -1.</returns>
    private int FamilyApplication(FamilyContext context, ExprId term)
    {
        using Spine args = SpineOf(term);
        ExprId head = args.Head;
        if (_a.Kind(head) != ExprKind.Const) return -1;

        int target;
        int typeParameters;
        NameId name = _a.ConstName(head);
        if (context.Declared.TryGetValue(name.Value, out target))
        {
            FamilyMember member = context.Members[target];
            typeParameters = context.Parameters.Count;
            if (head != member.Head || args.Count != typeParameters + member.Indices.Count) return -1;
            for (int i = 0; i < typeParameters; i++)
                if (args[i] != context.Parameters[i].FVar) return -1;
        }
        else
        {
            if (!_inductives.TryGetValue(name.Value, out InductiveMeta? container)
                || args.Count != container.NumParams + container.NumIndices)
                return -1;
            typeParameters = (int)container.NumParams;
            if (!context.Auxiliary.TryGetValue(Apply(head, in args, 0, typeParameters).Value, out target))
                return -1;
        }

        for (int i = typeParameters; i < args.Count; i++)
            if (OccursAny(context.Declared, args[i])) return -1;

        return target;
    }

    /// <summary>
    /// Strict positivity of one constructor field of a family: no declared type to the left of
    /// an arrow, and any occurrence a member of the family properly applied.
    /// </summary>
    /// <returns>The member the field recurses on, or -1 for a non-recursive field.</returns>
    private int CheckFamilyFieldPositivity(FamilyContext context, ExprId fieldType)
    {
        ExprId cur = Whnf(fieldType);
        if (!OccursAny(context.Declared, cur)) return -1;

        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            Burn();
            ExprId dom = _a.BindingDomain(cur);
            if (OccursAny(context.Declared, dom))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "the inductive occurs to the left of an arrow in a constructor argument");

            ExprId fv = PushLocal(dom);
            cur = Whnf(Subst.Instantiate1(_a, _a.BindingBody(cur), fv));
            if (!OccursAny(context.Declared, cur)) return -1;
        }

        int target = FamilyApplication(context, cur);
        if (target < 0)
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "the inductive occurs in a position that is not strictly positive");
        return target;
    }

    /// <summary>
    /// The induction hypothesis for a recursive field <c>∀ ys, M idx</c> of a family:
    /// <c>∀ ys, motive idx (field ys)</c>, with <c>motive</c> that of the member <c>M</c>.
    /// </summary>
    private ExprId FamilyInductionHypothesis(FamilyContext context, int target, ExprId motive, Binder field)
    {
        (List<Binder> ys, ExprId body) = OpenTelescope(field.Domain);
        ExprId conclusion = Whnf(body);
        if (FamilyApplication(context, conclusion) != target)
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "a recursive field must conclude in a member of the family");

        using Spine args = SpineOf(conclusion);
        int typeParameters = (int)context.Members[target].TypeParameterCount;
        var indices = Slice(in args, typeParameters, args.Count - typeParameters);
        ExprId applied = Apply(field.FVar, FVarsOf(ys));
        return MkForall(Consumed(ys), Apply(Apply(motive, indices), [applied]));
    }

    private RecursorMeta AddInductiveSingle(InductiveDecl decl, NameId recursorName)
    {
        ArgumentNullException.ThrowIfNull(decl);
        ResetFuel();

        int nParams = (int)decl.NumParams;
        int nIndices = (int)decl.NumIndices;

        CheckNoDuplicateLevelParams(decl.LevelParams);
        CheckLevelParamsDeclared(decl.LevelParams, decl.Type);
        foreach (ConstructorDecl ctorDecl in decl.Ctors)
            CheckLevelParamsDeclared(decl.LevelParams, ctorDecl.Type);
        CheckFamilyNamesAreNew([decl], [recursorName]);

        var indLevels = new LevelId[decl.LevelParams.Length];
        for (int i = 0; i < decl.LevelParams.Length; i++)
            indLevels[i] = _lv.Param(decl.LevelParams[i]);
        CheckUniformOccurrences([decl], nParams, indLevels);

        // The type former must be a type: its parameters written out, then exactly the indices
        // it claims and a universe, each found after weak head normalisation.
        EnsureSort(decl.Type);
        (List<Binder> paramBinders, ExprId afterParams) = OpenFirstTypeParameters(decl.Type, nParams);
        (List<Binder> indexBinders, LevelId indLevel) = OpenIndicesAndSort(afterParams, decl.NumIndices);

        // The inductive itself is admitted before its constructors are checked, because their
        // types refer to it. Nothing is trusted by this: the constructors are checked against
        // the type just validated, and positivity is what rules out the vicious cases.
        Admit(new ConstantInfo(ConstantKind.Inductive, decl.Name, decl.LevelParams,
            decl.Type, null, ReducibilityKind.Opaque, _env.HeightOf(_a, decl.Type)));

        ExprId indConst = _a.Const(decl.Name, indLevels);
        bool indIsProp = _lv.IsZero(_lv.Normalize(indLevel));
        var members = new Dictionary<int, int> { [decl.Name.Value] = 0 };
        ExprId[] memberConstants = [indConst];
        uint[] memberIndexCounts = [decl.NumIndices];

        var ctorMetas = new List<ConstructorMeta>();
        var ctorFieldBinders = new List<List<Binder>>();
        var ctorIndexArgs = new List<List<ExprId>>();
        var ctorRecursive = new List<int[]>();
        bool isRec = false;

        for (uint ci = 0; ci < decl.Ctors.Length; ci++)
        {
            ConstructorDecl ctor = decl.Ctors[ci];
            EnsureSort(ctor.Type);

            // Replace the constructor's own parameter binders with the inductive's, so that
            // everything downstream speaks about the same parameters.
            ExprId body = ctor.Type;
            for (int i = 0; i < nParams; i++)
            {
                ExprId w = body;
                if (_a.Kind(w) != ExprKind.ForallE)
                    throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                        $"constructor has fewer than {nParams} parameter binders");

                if (!IsDefEq(_a.BindingDomain(w), paramBinders[i].Domain))
                    throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                        $"parameter {i} of the constructor does not match the inductive's");

                body = Subst.Instantiate1(_a, _a.BindingBody(w), paramBinders[i].FVar);
            }

            (List<Binder> fields, ExprId conclusion) = OpenManifestTelescope(body);
            isRec |= MentionsDeclaredType(members, fields);

            // Every field must respect strict positivity and the universe bound.
            var recursive = new List<int>();
            for (int fi = 0; fi < fields.Count; fi++)
            {
                ExprId fieldType = fields[fi].Domain;

                if (!indIsProp)
                {
                    LevelId fieldLevel = EnsureSort(fieldType);
                    if (!_lv.Leq(fieldLevel, indLevel))
                        throw new InductiveException(InductiveErrorCode.UniverseTooLarge,
                            $"field {fi} of a constructor lives above the inductive's universe");
                }

                if (CheckFieldPositivity(fieldType, members, memberConstants, memberIndexCounts, paramBinders) >= 0)
                    recursive.Add(fi);
            }

            // The conclusion must be, as written, this inductive applied to exactly the
            // declared parameters and to indices that do not mention the inductive itself.
            if (ValidFamilyApplication(conclusion, members, memberConstants, memberIndexCounts, paramBinders) != 0)
                throw new InductiveException(InductiveErrorCode.BadConclusion,
                    "a constructor must conclude in the inductive being declared, applied to its " +
                    "parameters and to indices that do not mention the inductive");

            using Spine conclArgs = SpineOf(conclusion);
            var indices = Slice(in conclArgs, nParams, nIndices);

            var meta = new ConstructorMeta(ctor.Name, decl.Name, ci, decl.NumParams, (uint)fields.Count);
            ctorMetas.Add(meta);
            ctorFieldBinders.Add(fields);
            ctorIndexArgs.Add(indices);
            ctorRecursive.Add([.. recursive]);
        }

        // As in Lean, no constructor exists until every constructor has been checked, so a
        // constructor type cannot mention one.
        for (int ci = 0; ci < decl.Ctors.Length; ci++)
        {
            ConstructorDecl ctor = decl.Ctors[ci];
            Admit(new ConstantInfo(ConstantKind.Constructor, ctor.Name, decl.LevelParams,
                ctor.Type, null, ReducibilityKind.Opaque, _env.HeightOf(_a, ctor.Type)));
            _ctorMeta[ctor.Name.Value] = ctorMetas[ci];
        }

        // ---- eliminating universe ----

        // A family that is certainly not a proposition eliminates into every universe. One that
        // is, or may be for some universe assignment, does so only when it is a subsingleton.
        bool largeElim = IsNeverZero(indLevel) || IsSubsingleton(decl, ctorFieldBinders, ctorIndexArgs);
        NameId motiveUniverse = largeElim ? MotiveUniverseName(decl) : NameId.Anonymous;
        LevelId motiveLevel = largeElim ? _lv.Param(motiveUniverse) : LevelArena.Zero;

        NameId[] recLevelParams = largeElim
            ? Prepend(motiveUniverse, decl.LevelParams)
            : decl.LevelParams;

        // ---- recursor type ----

        // motive : forall (indices) (t : I params indices), Sort v
        var motiveIndexBinders = Consumed(FreshCopy(indexBinders));
        ExprId motiveMajorType = Apply(Apply(indConst, FVarsOf(paramBinders)), FVarsOf(motiveIndexBinders));
        var motiveMajor = new Binder(PushLocal(motiveMajorType), motiveMajorType, decl.Name, BinderInfo.Default);

        var motiveTelescope = new List<Binder>(motiveIndexBinders) { motiveMajor };
        ExprId motiveType = MkForall(motiveTelescope, _a.Sort(motiveLevel));
        var motiveBinder = new Binder(PushLocal(motiveType), motiveType, decl.Name, BinderInfo.Default);

        // one minor premise per constructor
        var minorBinders = new List<Binder>();
        for (int ci = 0; ci < decl.Ctors.Length; ci++)
        {
            List<Binder> fields = ctorFieldBinders[ci];
            List<ExprId> indices = ctorIndexArgs[ci];

            ExprId ctorApp = Apply(Apply(_a.Const(decl.Ctors[ci].Name, indLevels), FVarsOf(paramBinders)),
                FVarsOf(fields));
            ExprId conclusion = Apply(Apply(motiveBinder.FVar, indices), [ctorApp]);

            // An induction hypothesis for each recursive field, after all the fields.
            var ihBinders = new List<Binder>();
            foreach (int fi in ctorRecursive[ci])
            {
                ExprId ihType = InductionHypothesisType(decl, motiveBinder.FVar, fields[fi], nParams);
                ihBinders.Add(new Binder(PushLocal(ihType), ihType, decl.Ctors[ci].Name, BinderInfo.Default));
            }

            var minorTelescope = Consumed(fields);
            minorTelescope.AddRange(ihBinders);

            ExprId minorType = MkForall(minorTelescope, conclusion);
            minorBinders.Add(new Binder(PushLocal(minorType), minorType, decl.Ctors[ci].Name, BinderInfo.Default));
        }

        // the trailing indices and major premise
        var tailIndexBinders = Consumed(FreshCopy(indexBinders));
        ExprId majorType = Apply(Apply(indConst, FVarsOf(paramBinders)), FVarsOf(tailIndexBinders));
        var majorBinder = new Binder(PushLocal(majorType), majorType, decl.Name, BinderInfo.Default);

        ExprId recResult = Apply(Apply(motiveBinder.FVar, FVarsOf(tailIndexBinders)), [majorBinder.FVar]);

        // A recursor's own binder annotations do not follow the inductive's. Lean makes the
        // parameters, the motive and the trailing indices implicit, leaving the minor
        // premises and the major premise explicit -- `Eq.rec` reads
        // `{a} {motive} (refl case) {b} (t : a = b)`. Inheriting the inductive's annotations
        // instead was the single systematic difference against Lean's exported recursors.
        List<Binder> recParams = RecursorParams(paramBinders);
        var recTelescope = new List<Binder>(recParams) { motiveBinder };
        recTelescope.AddRange(minorBinders);
        recTelescope.AddRange(tailIndexBinders);
        recTelescope.Add(majorBinder);

        ExprId recType = MkForall(InferImplicit(recTelescope), recResult);

        // The generated type must itself be a type. A generation bug that produced garbage
        // would otherwise be admitted silently and only surface much later, in whatever
        // proof happened to use the eliminator.
        EnsureSort(recType);

        // The computation rules, as Lean states them, so that the ones an export states can be
        // compared with them. Reduction does not use these: it builds the same reduct itself.
        List<Binder> rulePrefix = RulePrefix(paramBinders, [motiveBinder], minorBinders);
        var recLevelArgs = new LevelId[recLevelParams.Length];
        for (int l = 0; l < recLevelParams.Length; l++) recLevelArgs[l] = _lv.Param(recLevelParams[l]);
        ExprId recConst = _a.Const(recursorName, recLevelArgs);
        var rules = new ExprId[decl.Ctors.Length];
        for (int ci = 0; ci < decl.Ctors.Length; ci++)
        {
            var hypotheses = new List<ExprId>(ctorRecursive[ci].Length);
            foreach (int fi in ctorRecursive[ci])
                hypotheses.Add(InductionHypothesisValue(recConst, rulePrefix, nParams, ctorFieldBinders[ci][fi]));
            rules[ci] = RuleRightHandSide(rulePrefix, minorBinders[ci].FVar, ctorFieldBinders[ci], hypotheses);
        }

        var fieldCounts = new uint[decl.Ctors.Length];
        var ctorNames = new NameId[decl.Ctors.Length];
        for (int i = 0; i < decl.Ctors.Length; i++)
        {
            fieldCounts[i] = (uint)ctorFieldBinders[i].Count;
            ctorNames[i] = decl.Ctors[i].Name;
        }

        var ownCtorNames = new NameId[decl.Ctors.Length];
        for (int i = 0; i < ownCtorNames.Length; i++) ownCtorNames[i] = decl.Ctors[i].Name;
        _inductives[decl.Name.Value] = new InductiveMeta(decl.Name, decl.LevelParams, decl.NumParams,
            decl.NumIndices, [decl.Name], ownCtorNames, NumNested: 0);

        // A single-constructor family without indices supports projections, and eta when no
        // field mentions it (Lean's `is_non_rec_structure`).
        if (decl.Ctors.Length == 1 && nIndices == 0)
            RegisterStructure(decl.Name, decl.Ctors[0].Name, supportsEta: !isRec);

        var recMeta = new RecursorMeta(recursorName, decl.Name, decl.NumParams, decl.NumIndices,
            1, (uint)decl.Ctors.Length, ctorNames, fieldCounts, [.. ctorRecursive],
            // K is narrower than subsingleton elimination, and conflating them is a mistake
            // in the permissive direction. And, Iff and Subsingleton all eliminate largely --
            // their fields are proofs, so nothing is extracted that was not already there --
            // but none is K-like, because K rewrites the major premise to the bare
            // constructor applied to the parameters, which is only a well-formed term when
            // the constructor has no fields to supply. Checked against Lean's own k flag,
            // which disagreed on 22 recursors before this.
            isK: indIsProp
                 && decl.Ctors.Length == 1
                 && ctorFieldBinders[0].Count == 0)
        {
            RuleRightHandSides = rules,
        };

        Admit(new ConstantInfo(ConstantKind.Recursor, recursorName, recLevelParams,
            recType, null, ReducibilityKind.Opaque, _env.HeightOf(_a, recType)));
        _recMeta[recursorName.Value] = recMeta;

        return recMeta;
    }

    /// <summary>
    /// Admits a family whose recursors this kernel cannot derive, using the exported ones.
    /// </summary>
    /// <remarks>
    /// <para>
    /// For nested and mutual families, generating the eliminator means compiling the nesting
    /// to auxiliary mutual types, checking that block, generating its recursors and
    /// transporting the result back. Until that exists, the alternative to refusing the
    /// family outright is to check everything that <em>can</em> be checked and take the rest
    /// on the exporter's word.
    /// </para>
    /// <para>
    /// What is still checked: every type, constructor and recursor type is verified to be a
    /// well-formed type, and each constructor's conclusion must be the family it claims.
    /// What is trusted: that the exported recursor is the one this declaration generates.
    /// Reduction rules are trusted only when no certified virtual-mutual case graph is supplied.
    /// Positivity is <em>not</em> verified, because nested positivity is exactly the analysis that
    /// has not been implemented.
    /// </para>
    /// <para>
    /// Every constant admitted here is marked trusted and therefore appears in the axiom
    /// closure of anything that uses it. A proof depending on this family will say so, which
    /// is the whole point: the alternative — admitting them silently as ordinary
    /// inductives — would make the closures claim more than has been established.
    /// </para>
    /// </remarks>
    public void AddTrustedFamily(TrustedTypeSpec[] types, TrustedCtorSpec[] ctors, TrustedRecSpec[] recs)
    {
        ArgumentNullException.ThrowIfNull(types);
        ArgumentNullException.ThrowIfNull(ctors);
        ArgumentNullException.ThrowIfNull(recs);
        ResetFuel();

        foreach (TrustedTypeSpec t in types)
        {
            EnsureSort(t.Type);
            _env.Add(new ConstantInfo(ConstantKind.Inductive, t.Name, t.LevelParams, t.Type,
                null, ReducibilityKind.Opaque, _env.HeightOf(_a, t.Type)) { IsTrusted = true });
            InvalidateEnvironmentCaches();
        }

        foreach (TrustedCtorSpec c in ctors)
        {
            EnsureSort(c.Type);

            (List<Binder> _, ExprId conclusion) = OpenTelescope(c.Type);
            using Spine spine = SpineOf(Whnf(conclusion));
            ExprId head = spine.Head;
            if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != c.InductiveName)
                throw new InductiveException(InductiveErrorCode.BadConclusion,
                    "a constructor must conclude in the family it belongs to");

            _env.Add(new ConstantInfo(ConstantKind.Constructor, c.Name, c.LevelParams, c.Type,
                null, ReducibilityKind.Opaque, _env.HeightOf(_a, c.Type)) { IsTrusted = true });
            _ctorMeta[c.Name.Value] = new ConstructorMeta(c.Name, c.InductiveName, c.Cidx,
                c.NumParams, c.NumFields);
            InvalidateEnvironmentCaches();
        }

        var exportedRuleFields = new Dictionary<int, uint>();
        var recursorNames = new HashSet<int>();
        foreach (TrustedRecSpec rec in recs)
        {
            if (!recursorNames.Add(rec.Name.Value))
                throw new InductiveException(InductiveErrorCode.BadElimination,
                    "a trusted family contains duplicate recursor names");
            foreach ((NameId ctor, uint nfields, ExprId _) in rec.Rules)
            {
                if (exportedRuleFields.TryGetValue(ctor.Value, out uint prior))
                {
                    if (prior != nfields)
                        throw new InductiveException(InductiveErrorCode.BadElimination,
                            "exported recursor rules disagree on a constructor field count");
                }
                else exportedRuleFields[ctor.Value] = nfields;
            }
        }

        foreach (TrustedRecSpec r in recs)
        {
            EnsureSort(r.Type);

            Dictionary<int, (uint NFields, ExprId Rhs)>? rules =
                r.CertifiedCases is null ? [] : null;
            var ctorNames = new NameId[r.Rules.Length];
            var fieldCounts = new uint[r.Rules.Length];
            var recursive = new int[r.Rules.Length][];

            for (int i = 0; i < r.Rules.Length; i++)
            {
                (NameId ctor, uint nfields, ExprId rhs) = r.Rules[i];
                if (rules is not null) rules[ctor.Value] = (nfields, rhs);
                ctorNames[i] = ctor;
                fieldCounts[i] = nfields;
                recursive[i] = [];   // unused: the exported rule carries the hypotheses
            }

            Dictionary<int, MutualRecursorCase>? certifiedCases = null;
            if (r.CertifiedCases is { } supplied)
            {
                if (supplied.Length != exportedRuleFields.Count)
                    throw new InductiveException(InductiveErrorCode.BadElimination,
                        "certified nested cases do not cover the exported constructor rules");

                certifiedCases = [];
                var minorPositions = new HashSet<uint>();
                foreach (CertifiedRecursorCaseSpec c in supplied)
                {
                    if (!exportedRuleFields.TryGetValue(c.Constructor.Value, out uint fields)
                        || c.FieldIndices.Length != c.TargetRecursors.Length
                        || c.MinorIndex >= r.NumMinors
                        || !minorPositions.Add(c.MinorIndex))
                        throw new InductiveException(InductiveErrorCode.BadElimination,
                            "a certified nested case disagrees with exported rule metadata");
                    foreach (int field in c.FieldIndices)
                        if (field < 0 || field >= fields)
                            throw new InductiveException(InductiveErrorCode.BadElimination,
                                "a certified nested recursive field is outside the constructor");
                    foreach (NameId target in c.TargetRecursors)
                        if (!recursorNames.Contains(target.Value))
                            throw new InductiveException(InductiveErrorCode.BadElimination,
                                "a certified nested case targets an unknown recursor");
                    if (!certifiedCases.TryAdd(c.Constructor.Value,
                            new MutualRecursorCase(c.MinorIndex, c.FieldIndices, c.TargetRecursors)))
                        throw new InductiveException(InductiveErrorCode.BadElimination,
                            "a certified nested case names a constructor twice");
                }
            }

            // A nested family carries auxiliary recursors that eliminate the *nested* type
            // rather than the outer one — `Lean.Syntax` is exported with recursors over the
            // list of syntax nodes it contains. Taking the family's own name for all of them
            // makes iota reject every constructor it sees, so the eliminated type is read off
            // the rules instead, which name their own constructors.
            NameId eliminated = r.InductiveName;
            if (r.Rules.Length > 0 && FindConstructor(r.Rules[0].Ctor) is { } firstCtor)
                eliminated = firstCtor.InductiveName;

            _env.Add(new ConstantInfo(ConstantKind.Recursor, r.Name, r.LevelParams, r.Type,
                null, ReducibilityKind.Opaque, _env.HeightOf(_a, r.Type)) { IsTrusted = true });

            _recMeta[r.Name.Value] = new RecursorMeta(r.Name, eliminated, r.NumParams,
                r.NumIndices, r.NumMotives, r.NumMinors, ctorNames, fieldCounts, recursive, r.IsK,
                r.MajorTypeParameterCount)
            {
                Rules = rules,
                MutualCases = certifiedCases,
            };

            InvalidateEnvironmentCaches();
        }

        // Projections are a property of each TYPE, not of the block it was declared in. A type
        // with one constructor and no indices is a structure whether or not it happens to be
        // mutually recursive with something else — being in a mutual block is a statement about
        // how the family was checked, and says nothing about whether a value of one member can be
        // taken apart.
        //
        // The condition here used to be `types.Length == 1 && ctors.Length == 1`, which reads as
        // "one constructor" and means "the whole family is a single type". On `Init` those
        // coincide, because it has exactly one trusted family and that family is one type. On the
        // full `Lean` environment they do not: `Lean.Meta.Grind.Arith.CommRing.EqCnstr` is 0
        // params, 0 indices, 1 constructor, 4 fields — a textbook structure — and is mutually
        // recursive with `EqCnstrProof`, so the block went down this path and no member of it
        // could be projected. Every projection then failed with "is not a single-constructor type
        // and has no projections", and everything downstream cascaded.
        foreach (TrustedTypeSpec t in types)
        {
            if (t.NumIndices != 0) continue;

            NameId only = NameId.Anonymous;
            int count = 0;
            foreach (TrustedCtorSpec c in ctors)
                if (c.InductiveName == t.Name) { only = c.Name; count++; }

            if (count == 1) RegisterStructure(t.Name, only, supportsEta: !t.IsRec);
        }

        InvalidateEnvironmentCaches();
    }

    /// <summary>
    /// The induction hypothesis a computation rule passes for a recursive field
    /// <c>u : ∀ ys, M idx</c>: <c>fun ys => M.rec params motives minors idx (u ys)</c>.
    /// </summary>
    /// <remarks>
    /// As in Lean's <c>mk_rec_rules</c>: the field's type is put in weak head normal form
    /// before and after each binder, and the recursor is that of the member the field
    /// concludes in, applied to the family's parameters and to the indices after that member's
    /// own parameters.
    /// </remarks>
    private ExprId InductionHypothesisValue(ExprId recursor, List<Binder> prefix, int typeParameters, Binder field)
    {
        (List<Binder> ys, ExprId body) = OpenTelescope(field.Domain);
        using Spine args = SpineOf(Whnf(body));
        ExprId call = Apply(recursor, FVarsOf(prefix));
        call = Apply(call, in args, typeParameters, args.Count - typeParameters);
        call = _a.App(call, Apply(field.FVar, FVarsOf(ys)));
        return MkLambda(Consumed(ys), call);
    }

    /// <summary>
    /// The binders a computation rule abstracts before the constructor's fields, as Lean's
    /// <c>mk_rec_rules</c> writes them: the parameters as the inductive's type has them, then
    /// the motives and the minor premises, all explicit.
    /// </summary>
    private List<Binder> RulePrefix(List<Binder> parameters, List<Binder> motives, List<Binder> minors)
    {
        List<Binder> prefix = Consumed(parameters);
        prefix.AddRange(WithInfo(motives, BinderInfo.Default));
        prefix.AddRange(WithInfo(minors, BinderInfo.Default));
        return prefix;
    }

    /// <summary>
    /// The right-hand side of a computation rule:
    /// <c>fun params motives minors fields => minor fields hypotheses</c>.
    /// </summary>
    private ExprId RuleRightHandSide(List<Binder> prefix, ExprId minor, List<Binder> fields, List<ExprId> hypotheses)
    {
        ExprId body = Apply(Apply(minor, FVarsOf(fields)), hypotheses);
        return MkLambda([.. prefix, .. Consumed(fields)], body);
    }

    /// <summary>Rules whose stated right-hand side was the derived one, term for term.</summary>
    public int RulesIdentical { get; private set; }

    /// <summary>Rules whose stated right-hand side differed from the derived one only in binder types.</summary>
    public int RulesEqualUpToBinderTypes { get; private set; }

    /// <summary>
    /// Whether the right-hand side an export states for a recursor's rule is the one derived.
    /// </summary>
    /// <remarks>
    /// The two must be the same term, except that the type of each binder may be written
    /// differently as long as the two types are definitionally equal: the recursor's own type
    /// is compared the same way, because the export does not keep enough to reproduce Lean's
    /// spelling of every binder type. The bodies are compared as terms and never by
    /// definitional equality, under which a different rule could pass by proof irrelevance.
    /// Reduction never uses a stated rule; this only decides whether the export states the
    /// recursor this family has, as Lean's own checker requires.
    /// </remarks>
    public bool RuleMatches(RecursorMeta derived, int rule, ExprId stated)
    {
        ArgumentNullException.ThrowIfNull(derived);
        ExprId mine = derived.RuleRightHandSides[rule];
        if (mine == stated)
        {
            RulesIdentical++;
            return true;
        }

        if (!SameUpToBinderTypes(mine, stated)) return false;
        RulesEqualUpToBinderTypes++;
        return true;
    }

    private bool SameUpToBinderTypes(ExprId x, ExprId y)
    {
        var pending = new Stack<(ExprId, ExprId)>();
        pending.Push((x, y));
        while (pending.Count > 0)
        {
            Burn();
            (ExprId l, ExprId r) = pending.Pop();
            if (l == r) continue;
            if (_a.Kind(l) != _a.Kind(r)) return false;

            switch (_a.Kind(l))
            {
                case ExprKind.Lam:
                case ExprKind.ForallE:
                {
                    ExprId domain = _a.BindingDomain(l);
                    if (!IsDefEq(domain, _a.BindingDomain(r))) return false;
                    ExprId local = PushLocal(domain);
                    pending.Push((Subst.Instantiate1(_a, _a.BindingBody(l), local),
                        Subst.Instantiate1(_a, _a.BindingBody(r), local)));
                    break;
                }
                case ExprKind.LetE:
                {
                    ExprId type = _a.LetType(l);
                    if (!IsDefEq(type, _a.LetType(r))) return false;
                    ExprId local = PushLocal(type);
                    pending.Push((_a.LetValue(l), _a.LetValue(r)));
                    pending.Push((Subst.Instantiate1(_a, _a.LetBody(l), local),
                        Subst.Instantiate1(_a, _a.LetBody(r), local)));
                    break;
                }
                case ExprKind.App:
                    pending.Push((_a.AppFn(l), _a.AppFn(r)));
                    pending.Push((_a.AppArg(l), _a.AppArg(r)));
                    break;
                case ExprKind.Proj:
                    if (_a.ProjStruct(l) != _a.ProjStruct(r) || _a.ProjIndex(l) != _a.ProjIndex(r)) return false;
                    pending.Push((_a.ProjExpr(l), _a.ProjExpr(r)));
                    break;
                default:
                    return false;
            }
        }

        return true;
    }

    /// <summary>The type of the induction hypothesis accompanying a recursive field.</summary>
    /// <remarks>
    /// A recursive field has the shape <c>forall (y : Y), I params jdx</c>, and its hypothesis
    /// is <c>forall (y : Y), motive jdx (field y)</c>.
    /// </remarks>
    private ExprId InductionHypothesisType(InductiveDecl decl, ExprId motive, Binder field, int nParams)
    {
        (List<Binder> ys, ExprId body) = OpenTelescope(field.Domain);
        using Spine args = SpineOf(Whnf(body));
        ExprId head = args.Head;

        if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != decl.Name)
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "a recursive field must conclude in the inductive");

        var indices = Slice(in args, nParams, args.Count - nParams);
        ExprId applied = Apply(field.FVar, FVarsOf(ys));
        ExprId conclusion = Apply(Apply(motive, indices), [applied]);

        return MkForall(Consumed(ys), conclusion);
    }

    /// <summary>
    /// Requires every name a family introduces (types, constructors, recursors) to be new
    /// and distinct, before anything is admitted.
    /// </summary>
    private void CheckFamilyNamesAreNew(InductiveDecl[] members, NameId[] recursorNames)
    {
        var introduced = new HashSet<int>();
        void Claim(NameId name)
        {
            if (_env.Contains(name) || !introduced.Add(name.Value))
                throw new InductiveException(InductiveErrorCode.BadTelescope,
                    $"constant #{name.Value} is already declared");
        }

        foreach (InductiveDecl member in members)
        {
            Claim(member.Name);
            foreach (ConstructorDecl ctor in member.Ctors) Claim(ctor.Name);
        }

        foreach (NameId recursor in recursorNames) Claim(recursor);
    }

    private static bool SameNames(NameId[] left, NameId[] right)
    {
        if (left.Length != right.Length) return false;
        for (int i = 0; i < left.Length; i++)
            if (left[i] != right[i]) return false;
        return true;
    }

    private bool OccursAny(Dictionary<int, int> members, ExprId root)
    {
        var seen = new HashSet<uint>();
        var stack = new Stack<ExprId>();
        stack.Push(root);
        while (stack.Count > 0)
        {
            ExprId e = stack.Pop();
            if (!seen.Add(e.Value)) continue;
            switch (_a.Kind(e))
            {
                case ExprKind.Const:
                    if (members.ContainsKey(_a.ConstName(e).Value)) return true;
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
                    stack.Push(_a.ProjExpr(e));
                    break;
            }
        }
        return false;
    }

    /// <summary>
    /// Whether a proposition may nevertheless eliminate into any universe.
    /// </summary>
    /// <remarks>
    /// A Prop normally eliminates only into Prop: proof irrelevance means two proofs are
    /// definitionally equal, so extracting data from one would let you prove that any two
    /// values of the extracted type are equal. The exception is a subsingleton — at most one
    /// constructor, and every field either a proof or already determined by the indices — for
    /// which no information can be extracted that was not already there. Eq, False and And
    /// rely on this; Or and Exists must not get it.
    /// </remarks>
    private bool IsSubsingleton(
        InductiveDecl decl,
        List<List<Binder>> ctorFields,
        List<List<ExprId>> ctorIndices)
    {
        if (decl.Ctors.Length == 0) return true;    // False
        if (decl.Ctors.Length > 1) return false;    // Or

        List<Binder> fields = ctorFields[0];
        List<ExprId> indices = ctorIndices[0];

        foreach (Binder field in fields)
        {
            if (IsProp(field.Domain)) continue;

            // The field must BE an index, not merely occur inside one. Occurring inside is
            // unsound: `inductive Foo : Nat -> Prop | mk (n : Nat) : Foo (n % 2)` would admit
            // large elimination, and `mk 0` and `mk 2` are both proofs of `Foo 0` — hence
            // definitionally equal by proof irrelevance — so extracting the field would prove
            // `0 = 2`. Only a field that is literally an index is pinned down by the index.
            bool isAnIndex = false;
            foreach (ExprId idx in indices)
                if (idx.Value == field.FVar.Value) { isAnIndex = true; break; }

            if (!isAnIndex) return false;           // Exists, Int.NonNeg
        }

        return true;
    }

    /// <summary>Whether a free variable occurs in a term.</summary>
    private bool Occurs(ExprId fvar, ExprId root)
    {
        if (!_a.HasFVar(root)) return false;
        uint id = _a.FVarId(fvar);

        var seen = new HashSet<uint>();
        var stack = new Stack<ExprId>();
        stack.Push(root);

        while (stack.Count > 0)
        {
            ExprId e = stack.Pop();
            if (!seen.Add(e.Value) || !_a.HasFVar(e)) continue;

            switch (_a.Kind(e))
            {
                case ExprKind.FVar:
                    if (_a.FVarId(e) == id) return true;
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
                    stack.Push(_a.ProjExpr(e));
                    break;
            }
        }

        return false;
    }

    /// <summary>
    /// A second copy of a telescope, with fresh free variables and dependencies re-threaded.
    /// </summary>
    /// <remarks>
    /// The re-threading is the whole point and is easy to omit. A telescope's later domains
    /// may mention its earlier variables — <c>HEq</c>'s indices are <c>{β : Sort u}</c> and
    /// <c>b : β</c> — so copying the domains verbatim leaves the new <c>b</c> typed by the
    /// <em>old</em> β while the new β sits unused beside it. The copy then looks well-formed
    /// and fails only later, when something applies the inductive to the mixed variables and
    /// reports an argument of the wrong type, far from the cause.
    /// </remarks>
    private List<Binder> FreshCopy(List<Binder> binders)
    {
        var result = new List<Binder>(binders.Count);

        for (int i = 0; i < binders.Count; i++)
        {
            ExprId domain = binders[i].Domain;
            for (int j = 0; j < i; j++)
                domain = ReplaceFVar(domain, binders[j].FVar, result[j].FVar);

            result.Add(new Binder(PushLocal(domain), domain, binders[i].Name, binders[i].Info));
        }

        return result;
    }

    /// <summary>Substitutes one free variable for another throughout a term.</summary>
    private ExprId ReplaceFVar(ExprId e, ExprId from, ExprId to)
    {
        if (!_a.HasFVar(e)) return e;
        return Subst.Instantiate1(_a, Subst.Abstract(_a, e, [_a.FVarId(from)]), to);
    }

    /// <summary>
    /// The names of Lean's four type annotation gadgets, which the kernel strips from the type
    /// of every local it builds a recursor from. Supplied by the caller because the kernel
    /// carries no name table; when not supplied nothing is stripped.
    /// </summary>
    public TypeAnnotationNames? TypeAnnotations { get; set; }

    /// <summary>
    /// Lean's <c>consume_type_annotations</c>: removes <c>optParam T v</c>,
    /// <c>autoParam T s</c>, <c>outParam T</c> and <c>semiOutParam T</c> from the head of a type,
    /// as often as they occur there, and nothing below the head.
    /// </summary>
    /// <remarks>
    /// Lean applies it to the type of every local it creates while it builds recursors and
    /// their rules (<c>mk_local_decl_for</c> in <c>inductive.cpp</c>). A class parameter
    /// declared <c>(α : outParam (Type u))</c> therefore has type <c>Type u</c> in the recursor,
    /// while a parameter of type <c>SyntaxNodeKinds</c>, an ordinary definition, keeps it.
    /// </remarks>
    private ExprId ConsumeTypeAnnotations(ExprId type)
    {
        TypeAnnotationNames? names = TypeAnnotations;
        if (names is null) return type;

        while (true)
        {
            ExprId head = SpineHead(type, out int argCount);
            if (_a.Kind(head) != ExprKind.Const) return type;
            NameId name = _a.ConstName(head);
            if ((name == names.OptParam || name == names.AutoParam) && argCount == 2)
                type = _a.AppArg(_a.AppFn(type));
            else if ((name == names.OutParam || name == names.SemiOutParam) && argCount == 1)
                type = _a.AppArg(type);
            else
                return type;
        }
    }

    /// <summary>The binders with their types stripped of annotations, as Lean's locals are.</summary>
    private List<Binder> Consumed(List<Binder> binders)
    {
        var result = new List<Binder>(binders.Count);
        foreach (Binder b in binders)
            result.Add(new Binder(b.FVar, ConsumeTypeAnnotations(b.Domain), b.Name, b.Info));
        return result;
    }

    /// <summary>The recursor's parameter binders, as Lean's locals for them are.</summary>
    private List<Binder> RecursorParams(List<Binder> binders) => Consumed(binders);

    /// <summary>
    /// Lean's <c>infer_implicit(t, strict = true)</c> over a telescope of locals: an explicit
    /// binder becomes implicit when its variable occurs in the type of a later explicit
    /// binder, or in the type of a later binder that does so in turn.
    /// </summary>
    /// <remarks>
    /// Lean applies it to the recursor's whole type. The parameters and indices become
    /// implicit because the major premise mentions them, and a motive because a minor premise
    /// does; a motive no minor premise mentions, as that of an empty type, stays explicit.
    /// Binders that were already implicit, strict implicit or instance implicit keep it.
    /// </remarks>
    private List<Binder> InferImplicit(List<Binder> telescope)
    {
        int n = telescope.Count;
        var infos = new BinderInfo[n];
        var reaches = new bool[n];
        for (int t = n - 1; t >= 0; t--)
        {
            bool reach = false;
            for (int j = t + 1; j < n && !reach; j++)
                reach = (infos[j] == BinderInfo.Default || reaches[j])
                        && Occurs(telescope[t].FVar, telescope[j].Domain);
            reaches[t] = reach;
            infos[t] = telescope[t].Info == BinderInfo.Default && reach ? BinderInfo.Implicit : telescope[t].Info;
        }

        var result = new List<Binder>(n);
        for (int i = 0; i < n; i++)
            result.Add(new Binder(telescope[i].FVar, telescope[i].Domain, telescope[i].Name, infos[i]));
        return result;
    }

    private static List<Binder> WithInfo(List<Binder> binders, BinderInfo info)
    {
        var result = new List<Binder>(binders.Count);
        foreach (Binder b in binders)
            result.Add(new Binder(b.FVar, b.Domain, b.Name, info));
        return result;
    }

    private static NameId[] Prepend(NameId head, NameId[] rest)
    {
        var result = new NameId[rest.Length + 1];
        result[0] = head;
        Array.Copy(rest, 0, result, 1, rest.Length);
        return result;
    }

    /// <summary>
    /// The universe parameter the motive eliminates into. Supplied by the caller when the
    /// exported recursor's own parameter name must be matched.
    /// </summary>
    public NameId MotiveUniverse { get; set; } = NameId.Anonymous;

    private NameId MotiveUniverseName(InductiveDecl decl)
    {
        if (!MotiveUniverse.IsAnonymous) return MotiveUniverse;
        throw new InvalidOperationException(
            "Set MotiveUniverse to the name the generated recursor's motive universe should carry.");
    }
}
