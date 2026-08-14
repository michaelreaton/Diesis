using System;
using System.Collections.Generic;

namespace LeanSharp;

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
    /// Checks a non-nested mutual inductive family and generates one recursor for every member.
    /// </summary>
    public RecursorMeta[] AddInductiveFamily(InductiveDecl[] members, NameId[] recursorNames)
    {
        ArgumentNullException.ThrowIfNull(members);
        ArgumentNullException.ThrowIfNull(recursorNames);
        if (members.Length == 0 || members.Length != recursorNames.Length)
            throw new ArgumentException("a mutual family needs one recursor name per member");
        if (members.Length == 1) return [AddInductiveSingle(members[0], recursorNames[0])];

        ResetFuel();
        int nParams = checked((int)members[0].NumParams);
        var states = new List<MutualMemberState>(members.Length);
        var familyNames = new Dictionary<int, int>();

        for (int memberIndex = 0; memberIndex < members.Length; memberIndex++)
        {
            InductiveDecl member = members[memberIndex];
            if (!familyNames.TryAdd(member.Name.Value, memberIndex))
                throw new InductiveException(InductiveErrorCode.BadTelescope, "a mutual family contains a duplicate member");
            if (member.NumParams != nParams)
                throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                    "all members of a mutual family must have the same number of parameters");
            if (!SameNames(member.LevelParams, members[0].LevelParams))
                throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                    "all members of a mutual family must share level-parameter ordering");

            EnsureSort(member.Type);
            (List<Binder> binders, ExprId resultSort) = OpenTelescope(member.Type,
                checked((int)(member.NumParams + member.NumIndices)));
            if (binders.Count != member.NumParams + member.NumIndices)
                throw new InductiveException(InductiveErrorCode.BadTelescope,
                    "a mutual member's type telescope does not match its declared parameters and indices");
            resultSort = Whnf(resultSort);
            if (_a.Kind(resultSort) != ExprKind.Sort)
                throw new InductiveException(InductiveErrorCode.NotASort,
                    "an inductive type must end in a universe");

            states.Add(new MutualMemberState(member, binders.GetRange(0, nParams),
                binders.GetRange(nParams, checked((int)member.NumIndices)), _a.SortLevel(resultSort)));
        }

        LevelId familyLevel = _lv.Normalize(states[0].Level);
        for (int i = 1; i < states.Count; i++)
            if (_lv.Normalize(states[i].Level) != familyLevel)
                throw new InductiveException(InductiveErrorCode.BadElimination,
                    "mutual members with different result universes are not supported");

        List<Binder> sharedParams = states[0].Parameters;
        for (int i = 1; i < states.Count; i++)
        {
            for (int p = 0; p < nParams; p++)
            {
                ExprId domain = states[i].Parameters[p].Domain;
                for (int earlier = 0; earlier < p; earlier++)
                    domain = ReplaceFVar(domain, states[i].Parameters[earlier].FVar, sharedParams[earlier].FVar);
                if (!IsDefEq(domain, sharedParams[p].Domain))
                    throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                        "mutual members do not share the same parameter telescope");
            }
        }

        var indLevels = new LevelId[states[0].Decl.LevelParams.Length];
        for (int i = 0; i < indLevels.Length; i++) indLevels[i] = _lv.Param(states[0].Decl.LevelParams[i]);

        // All type formers must exist before any constructor is inspected: a constructor may
        // mention any other member, but positivity below is what keeps that admission sound.
        foreach (MutualMemberState state in states)
        {
            _env.Add(new ConstantInfo(ConstantKind.Inductive, state.Decl.Name, state.Decl.LevelParams,
                state.Decl.Type, null, ReducibilityKind.Opaque, _env.HeightOf(_a, state.Decl.Type)));
            InvalidateEnvironmentCaches();
        }

        var constructors = new List<MutualConstructorState>();
        for (int owner = 0; owner < states.Count; owner++)
        {
            MutualMemberState state = states[owner];
            for (uint cidx = 0; cidx < state.Decl.Ctors.Length; cidx++)
            {
                ConstructorDecl ctor = state.Decl.Ctors[cidx];
                EnsureSort(ctor.Type);
                ExprId body = ctor.Type;
                for (int p = 0; p < nParams; p++)
                {
                    ExprId w = Whnf(body);
                    if (_a.Kind(w) != ExprKind.ForallE || !IsDefEq(_a.BindingDomain(w), sharedParams[p].Domain))
                        throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                            "a constructor parameter does not match the mutual family");
                    body = Subst.Instantiate1(_a, _a.BindingBody(w), sharedParams[p].FVar);
                }

                (List<Binder> fields, ExprId conclusion) = OpenTelescope(body);
                var recursiveFields = new List<int>();
                var recursiveTargets = new List<int>();
                for (int fi = 0; fi < fields.Count; fi++)
                {
                    CheckFamilyPositivity(familyNames, fields[fi].Domain);
                    if (!IsPropMember(state))
                    {
                        LevelId fieldLevel = EnsureSort(fields[fi].Domain);
                        if (!_lv.Leq(fieldLevel, state.Level))
                            throw new InductiveException(InductiveErrorCode.UniverseTooLarge,
                                $"field {fi} of a constructor lives above the inductive's universe");
                    }

                    int target = RecursiveFamilyTarget(familyNames, fields[fi].Domain);
                    if (target >= 0)
                    {
                        recursiveFields.Add(fi);
                        recursiveTargets.Add(target);
                    }
                }

                using Spine args = SpineOf(Whnf(conclusion));
                ExprId head = args.Head;
                if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != state.Decl.Name
                    || args.Count != nParams + state.Decl.NumIndices)
                    throw new InductiveException(InductiveErrorCode.BadConclusion,
                        "a constructor must conclude in its declared mutual member");
                for (int p = 0; p < nParams; p++)
                    if (!IsDefEq(args[p], sharedParams[p].FVar))
                        throw new InductiveException(InductiveErrorCode.BadConclusion,
                            "a constructor conclusion does not preserve the mutual parameters");

                _env.Add(new ConstantInfo(ConstantKind.Constructor, ctor.Name, state.Decl.LevelParams,
                    ctor.Type, null, ReducibilityKind.Opaque, _env.HeightOf(_a, ctor.Type)));
                _ctorMeta[ctor.Name.Value] = new ConstructorMeta(ctor.Name, state.Decl.Name, cidx,
                    state.Decl.NumParams, (uint)fields.Count);
                InvalidateEnvironmentCaches();
                constructors.Add(new MutualConstructorState(owner, ctor, fields,
                    Slice(in args, nParams, checked((int)state.Decl.NumIndices)), [.. recursiveFields], [.. recursiveTargets]));
            }
        }

        bool largeElim = false;
        foreach (MutualMemberState state in states)
            largeElim |= !IsPropMember(state);
        NameId motiveUniverse = largeElim ? MotiveUniverseName(states[0].Decl) : NameId.Anonymous;
        LevelId motiveLevel = largeElim ? _lv.Param(motiveUniverse) : LevelArena.Zero;
        NameId[] recLevels = largeElim ? Prepend(motiveUniverse, states[0].Decl.LevelParams) : states[0].Decl.LevelParams;

        var motives = new List<Binder>(states.Count);
        for (int i = 0; i < states.Count; i++)
        {
            MutualMemberState state = states[i];
            List<Binder> indices = FreshCopyRebased(
                state.Indices, state.Parameters, sharedParams);
            ExprId member = Apply(Apply(_a.Const(state.Decl.Name, indLevels), FVarsOf(sharedParams)), FVarsOf(indices));
            var major = new Binder(PushLocal(member), member, state.Decl.Name, BinderInfo.Default);
            ExprId motiveType = MkForall([.. indices, major], _a.Sort(motiveLevel));
            motives.Add(new Binder(PushLocal(motiveType), motiveType, state.Decl.Name, BinderInfo.Implicit));
        }

        var minors = new List<Binder>(constructors.Count);
        foreach (MutualConstructorState constructor in constructors)
        {
            MutualMemberState owner = states[constructor.Owner];
            ExprId ctorApp = Apply(Apply(_a.Const(constructor.Decl.Name, indLevels), FVarsOf(sharedParams)),
                FVarsOf(constructor.Fields));
            ExprId conclusion = Apply(Apply(motives[constructor.Owner].FVar, constructor.Indices), [ctorApp]);
            var telescope = new List<Binder>(constructor.Fields);
            for (int r = 0; r < constructor.RecursiveFields.Length; r++)
            {
                int target = constructor.RecursiveTargets[r];
                ExprId ih = InductionHypothesisTypeFor(states[target].Decl.Name, motives[target].FVar,
                    constructor.Fields[constructor.RecursiveFields[r]], nParams);
                telescope.Add(new Binder(PushLocal(ih), ih, constructor.Decl.Name, BinderInfo.Default));
            }
            ExprId minor = MkForall(telescope, conclusion);
            minors.Add(new Binder(PushLocal(minor), minor, constructor.Decl.Name, BinderInfo.Default));
        }

        var ctorNames = new NameId[constructors.Count];
        var fieldCounts = new uint[constructors.Count];
        var recursive = new int[constructors.Count][];
        var cases = new Dictionary<int, MutualRecursorCase>();
        for (int i = 0; i < constructors.Count; i++)
        {
            MutualConstructorState constructor = constructors[i];
            ctorNames[i] = constructor.Decl.Name;
            fieldCounts[i] = (uint)constructor.Fields.Count;
            recursive[i] = constructor.RecursiveFields;
            var targets = new NameId[constructor.RecursiveTargets.Length];
            for (int r = 0; r < targets.Length; r++) targets[r] = recursorNames[constructor.RecursiveTargets[r]];
            cases[constructor.Decl.Name.Value] = new MutualRecursorCase((uint)i, constructor.RecursiveFields, targets);
        }

        bool familyIsRecursive = false;
        foreach (MutualConstructorState constructor in constructors)
            familyIsRecursive |= constructor.RecursiveFields.Length != 0;

        var result = new RecursorMeta[states.Count];
        for (int i = 0; i < states.Count; i++)
        {
            MutualMemberState state = states[i];
            List<Binder> indices = FreshCopyRebased(
                state.Indices, state.Parameters, sharedParams);
            ExprId majorType = Apply(Apply(_a.Const(state.Decl.Name, indLevels), FVarsOf(sharedParams)), FVarsOf(indices));
            var major = new Binder(PushLocal(majorType), majorType, state.Decl.Name, BinderInfo.Default);
            ExprId recResult = Apply(Apply(motives[i].FVar, FVarsOf(indices)), [major.FVar]);
            var telescope = new List<Binder>(RecursorParams(sharedParams));
            telescope.AddRange(motives);
            telescope.AddRange(minors);
            telescope.AddRange(WithInfo(indices, BinderInfo.Implicit));
            telescope.Add(major);
            ExprId recType = MkForall(telescope, recResult);
            EnsureSort(recType);

            if (state.Decl.Ctors.Length == 1 && state.Decl.NumIndices == 0)
                RegisterStructure(state.Decl.Name, state.Decl.Ctors[0].Name,
                    supportsEta: !familyIsRecursive);

            var rec = new RecursorMeta(recursorNames[i], state.Decl.Name, (uint)nParams,
                state.Decl.NumIndices, (uint)states.Count, (uint)constructors.Count,
                ctorNames, fieldCounts, recursive, isK: false) { MutualCases = cases };
            _env.Add(new ConstantInfo(ConstantKind.Recursor, recursorNames[i], recLevels,
                recType, null, ReducibilityKind.Opaque, _env.HeightOf(_a, recType)));
            _recMeta[recursorNames[i].Value] = rec;
            InvalidateEnvironmentCaches();
            result[i] = rec;
        }

        return result;
    }

    private RecursorMeta AddInductiveSingle(InductiveDecl decl, NameId recursorName)
    {
        ArgumentNullException.ThrowIfNull(decl);
        ResetFuel();

        int nParams = (int)decl.NumParams;
        int nIndices = (int)decl.NumIndices;

        // The type former must be a type, and its telescope must be long enough for the
        // parameters and indices it claims.
        EnsureSort(decl.Type);
        (List<Binder> formerBinders, ExprId resultSort) = OpenTelescope(decl.Type, nParams + nIndices);

        if (formerBinders.Count != nParams + nIndices)
            throw new InductiveException(InductiveErrorCode.BadTelescope,
                $"declared {nParams} parameters and {nIndices} indices but the type has " +
                $"{formerBinders.Count} leading binders");

        resultSort = Whnf(resultSort);
        if (_a.Kind(resultSort) != ExprKind.Sort)
            throw new InductiveException(InductiveErrorCode.NotASort,
                "an inductive type must end in a universe");

        LevelId indLevel = _a.SortLevel(resultSort);
        var paramBinders = formerBinders.GetRange(0, nParams);
        var indexBinders = formerBinders.GetRange(nParams, nIndices);

        // The inductive itself is admitted before its constructors are checked, because their
        // types refer to it. Nothing is trusted by this: the constructors are checked against
        // the type just validated, and positivity is what rules out the vicious cases.
        var indInfo = new ConstantInfo(ConstantKind.Inductive, decl.Name, decl.LevelParams,
            decl.Type, null, ReducibilityKind.Opaque, _env.HeightOf(_a, decl.Type));
        _env.Add(indInfo);
        InvalidateEnvironmentCaches();

        var indLevels = new LevelId[decl.LevelParams.Length];
        for (int i = 0; i < decl.LevelParams.Length; i++)
            indLevels[i] = _lv.Param(decl.LevelParams[i]);

        ExprId indConst = _a.Const(decl.Name, indLevels);
        bool indIsProp = _lv.IsZero(_lv.Normalize(indLevel));

        var ctorMetas = new List<ConstructorMeta>();
        var ctorFieldBinders = new List<List<Binder>>();
        var ctorIndexArgs = new List<List<ExprId>>();
        var ctorRecursive = new List<int[]>();

        for (uint ci = 0; ci < decl.Ctors.Length; ci++)
        {
            ConstructorDecl ctor = decl.Ctors[ci];
            EnsureSort(ctor.Type);

            // Replace the constructor's own parameter binders with the inductive's, so that
            // everything downstream speaks about the same parameters.
            ExprId body = ctor.Type;
            for (int i = 0; i < nParams; i++)
            {
                ExprId w = Whnf(body);
                if (_a.Kind(w) != ExprKind.ForallE)
                    throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                        $"constructor has fewer than {nParams} parameter binders");

                if (!IsDefEq(_a.BindingDomain(w), paramBinders[i].Domain))
                    throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                        $"parameter {i} of the constructor does not match the inductive's");

                body = Subst.Instantiate1(_a, _a.BindingBody(w), paramBinders[i].FVar);
            }

            (List<Binder> fields, ExprId conclusion) = OpenTelescope(body);

            // Every field must respect strict positivity and the universe bound.
            var recursive = new List<int>();
            for (int fi = 0; fi < fields.Count; fi++)
            {
                ExprId fieldType = fields[fi].Domain;
                CheckPositivity(decl.Name, fieldType);

                if (!indIsProp)
                {
                    LevelId fieldLevel = EnsureSort(fieldType);
                    if (!_lv.Leq(fieldLevel, indLevel))
                        throw new InductiveException(InductiveErrorCode.UniverseTooLarge,
                            $"field {fi} of a constructor lives above the inductive's universe");
                }

                if (IsRecursiveField(decl.Name, fieldType)) recursive.Add(fi);
            }

            // The conclusion must be this inductive, applied to the parameters and some indices.
            using Spine conclArgs = SpineOf(Whnf(conclusion));
            ExprId head = conclArgs.Head;
            if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != decl.Name)
                throw new InductiveException(InductiveErrorCode.BadConclusion,
                    "a constructor must conclude in the inductive being declared");

            if (conclArgs.Count != nParams + nIndices)
                throw new InductiveException(InductiveErrorCode.BadConclusion,
                    $"the conclusion applies {conclArgs.Count} arguments, expected {nParams + nIndices}");

            for (int i = 0; i < nParams; i++)
                if (!IsDefEq(conclArgs[i], paramBinders[i].FVar))
                    throw new InductiveException(InductiveErrorCode.BadConclusion,
                        $"the conclusion's parameter {i} is not the declared parameter");

            var indices = Slice(in conclArgs, nParams, nIndices);

            var meta = new ConstructorMeta(ctor.Name, decl.Name, ci, decl.NumParams, (uint)fields.Count);
            ctorMetas.Add(meta);
            ctorFieldBinders.Add(fields);
            ctorIndexArgs.Add(indices);
            ctorRecursive.Add([.. recursive]);

            _env.Add(new ConstantInfo(ConstantKind.Constructor, ctor.Name, decl.LevelParams,
                ctor.Type, null, ReducibilityKind.Opaque, _env.HeightOf(_a, ctor.Type)));
            _ctorMeta[ctor.Name.Value] = meta;
            InvalidateEnvironmentCaches();
        }

        // ---- eliminating universe ----

        bool largeElim = !indIsProp || IsSubsingleton(decl, ctorFieldBinders, ctorIndexArgs);
        NameId motiveUniverse = largeElim ? MotiveUniverseName(decl) : NameId.Anonymous;
        LevelId motiveLevel = largeElim ? _lv.Param(motiveUniverse) : LevelArena.Zero;

        NameId[] recLevelParams = largeElim
            ? Prepend(motiveUniverse, decl.LevelParams)
            : decl.LevelParams;

        // ---- recursor type ----

        // motive : forall (indices) (t : I params indices), Sort v
        var motiveIndexBinders = FreshCopy(indexBinders);
        ExprId motiveMajorType = Apply(Apply(indConst, FVarsOf(paramBinders)), FVarsOf(motiveIndexBinders));
        var motiveMajor = new Binder(PushLocal(motiveMajorType), motiveMajorType, decl.Name, BinderInfo.Default);

        var motiveTelescope = new List<Binder>(motiveIndexBinders) { motiveMajor };
        ExprId motiveType = MkForall(motiveTelescope, _a.Sort(motiveLevel));
        // An empty inductive's motive is explicit. With no constructors there are no minor
        // premises, so nothing downstream could determine the motive by unification and
        // leaving it implicit would make the eliminator unusable. False.rec, Empty.rec and
        // PEmpty.rec are the cases.
        BinderInfo motiveInfo = decl.Ctors.Length == 0 ? BinderInfo.Default : BinderInfo.Implicit;
        var motiveBinder = new Binder(PushLocal(motiveType), motiveType, decl.Name, motiveInfo);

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

            var minorTelescope = new List<Binder>(fields);
            minorTelescope.AddRange(ihBinders);

            ExprId minorType = MkForall(minorTelescope, conclusion);
            minorBinders.Add(new Binder(PushLocal(minorType), minorType, decl.Ctors[ci].Name, BinderInfo.Default));
        }

        // the trailing indices and major premise
        var tailIndexBinders = FreshCopy(indexBinders);
        ExprId majorType = Apply(Apply(indConst, FVarsOf(paramBinders)), FVarsOf(tailIndexBinders));
        var majorBinder = new Binder(PushLocal(majorType), majorType, decl.Name, BinderInfo.Default);

        ExprId recResult = Apply(Apply(motiveBinder.FVar, FVarsOf(tailIndexBinders)), [majorBinder.FVar]);

        // A recursor's own binder annotations do not follow the inductive's. Lean makes the
        // parameters, the motive and the trailing indices implicit, leaving the minor
        // premises and the major premise explicit -- `Eq.rec` reads
        // `{a} {motive} (refl case) {b} (t : a = b)`. Inheriting the inductive's annotations
        // instead was the single systematic difference against Lean's exported recursors.
        var recTelescope = new List<Binder>(RecursorParams(paramBinders)) { motiveBinder };
        recTelescope.AddRange(minorBinders);
        recTelescope.AddRange(WithInfo(tailIndexBinders, BinderInfo.Implicit));
        recTelescope.Add(majorBinder);

        ExprId recType = MkForall(recTelescope, recResult);

        // The generated type must itself be a type. A generation bug that produced garbage
        // would otherwise be admitted silently and only surface much later, in whatever
        // proof happened to use the eliminator.
        EnsureSort(recType);

        var fieldCounts = new uint[decl.Ctors.Length];
        var ctorNames = new NameId[decl.Ctors.Length];
        for (int i = 0; i < decl.Ctors.Length; i++)
        {
            fieldCounts[i] = (uint)ctorFieldBinders[i].Count;
            ctorNames[i] = decl.Ctors[i].Name;
        }

        // A single-constructor family without indices supports projections.
        if (decl.Ctors.Length == 1 && nIndices == 0)
            RegisterStructure(decl.Name, decl.Ctors[0].Name,
                supportsEta: ctorRecursive[0].Length == 0);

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
                 && ctorFieldBinders[0].Count == 0);

        _env.Add(new ConstantInfo(ConstantKind.Recursor, recursorName, recLevelParams,
            recType, null, ReducibilityKind.Opaque, _env.HeightOf(_a, recType)));
        _recMeta[recursorName.Value] = recMeta;
        InvalidateEnvironmentCaches();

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

        return MkForall(ys, conclusion);
    }

    /// <summary>True when a constructor field recurses on the inductive being declared.</summary>
    private bool IsRecursiveField(NameId ind, ExprId fieldType)
    {
        (List<Binder> _, ExprId body) = OpenTelescope(fieldType);
        using Spine spine = SpineOf(Whnf(body));
        return _a.Kind(spine.Head) == ExprKind.Const && _a.ConstName(spine.Head) == ind;
    }

    private sealed class MutualMemberState(InductiveDecl decl, List<Binder> parameters,
        List<Binder> indices, LevelId level)
    {
        public InductiveDecl Decl { get; } = decl;
        public List<Binder> Parameters { get; } = parameters;
        public List<Binder> Indices { get; } = indices;
        public LevelId Level { get; } = level;
    }

    private sealed class MutualConstructorState(int owner, ConstructorDecl decl, List<Binder> fields,
        List<ExprId> indices, int[] recursiveFields, int[] recursiveTargets)
    {
        public int Owner { get; } = owner;
        public ConstructorDecl Decl { get; } = decl;
        public List<Binder> Fields { get; } = fields;
        public List<ExprId> Indices { get; } = indices;
        public int[] RecursiveFields { get; } = recursiveFields;
        public int[] RecursiveTargets { get; } = recursiveTargets;
    }

    private bool IsPropMember(MutualMemberState state)
        => _lv.IsZero(_lv.Normalize(state.Level));

    private static bool SameNames(NameId[] left, NameId[] right)
    {
        if (left.Length != right.Length) return false;
        for (int i = 0; i < left.Length; i++)
            if (left[i] != right[i]) return false;
        return true;
    }

    private int RecursiveFamilyTarget(Dictionary<int, int> members, ExprId fieldType)
    {
        (List<Binder> _, ExprId body) = OpenTelescope(fieldType);
        using Spine spine = SpineOf(Whnf(body));
        return _a.Kind(spine.Head) == ExprKind.Const && members.TryGetValue(_a.ConstName(spine.Head).Value, out int target)
            ? target
            : -1;
    }

    private ExprId InductionHypothesisTypeFor(NameId target, ExprId motive, Binder field, int nParams)
    {
        (List<Binder> ys, ExprId body) = OpenTelescope(field.Domain);
        using Spine args = SpineOf(Whnf(body));
        ExprId head = args.Head;
        if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != target)
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "a recursive field must conclude in a member of the mutual family");

        var indices = Slice(in args, nParams, args.Count - nParams);
        ExprId applied = Apply(field.FVar, FVarsOf(ys));
        return MkForall(ys, Apply(Apply(motive, indices), [applied]));
    }

    private void CheckFamilyPositivity(Dictionary<int, int> members, ExprId type)
    {
        if (!OccursAny(members, type)) return;

        ExprId cur = Whnf(type);
        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            Burn();
            if (OccursAny(members, _a.BindingDomain(cur)))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "a mutual member occurs to the left of an arrow in a constructor argument");
            ExprId fv = PushLocal(_a.BindingDomain(cur));
            cur = Whnf(Subst.Instantiate1(_a, _a.BindingBody(cur), fv));
        }

        using Spine args = SpineOf(cur);
        ExprId head = args.Head;
        if (_a.Kind(head) != ExprKind.Const || !members.ContainsKey(_a.ConstName(head).Value))
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "a mutual member occurs in a position that is not strictly positive");
        for (int i = 0; i < args.Count; i++)
            if (OccursAny(members, args[i]))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "nested occurrences of mutual members are not supported yet");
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
    /// Strict positivity: the inductive may not occur to the left of an arrow.
    /// </summary>
    /// <remarks>
    /// This is the check that keeps the system consistent. Admitting
    /// <c>inductive Bad | c : (Bad -> Bad) -> Bad</c> yields a fixed point of the identity and
    /// from there a proof of False, so a permissive positivity check is not a bug that
    /// degrades quality — it ends the project.
    /// </remarks>
    private void CheckPositivity(NameId ind, ExprId type)
    {
        if (!Occurs(ind, type)) return;

        ExprId cur = Whnf(type);
        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            Burn();
            ExprId dom = _a.BindingDomain(cur);
            if (Occurs(ind, dom))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "the inductive occurs to the left of an arrow in a constructor argument");

            ExprId fv = PushLocal(dom);
            cur = Whnf(Subst.Instantiate1(_a, _a.BindingBody(cur), fv));
        }

        using Spine args = SpineOf(cur);
        ExprId head = args.Head;
        if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != ind)
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "the inductive occurs in a position that is not strictly positive");

        // Nested occurrences inside the arguments are not supported yet, and admitting them
        // silently would be admitting something unchecked.
        for (int i = 0; i < args.Count; i++)
            if (Occurs(ind, args[i]))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "nested occurrences of the inductive are not supported yet");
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

    /// <summary>
    /// Copies a member-local telescope onto the mutual family's shared parameter telescope.
    /// </summary>
    /// <remarks>
    /// Each member was opened independently, so an index domain such as <c>F true</c> refers
    /// to that member's private free variable for <c>F</c>. The generated recursors use one
    /// shared parameter binder. Re-thread both those parameter references and dependencies
    /// among the copied indices; replacing only the latter leaves well-shaped terms whose
    /// free variables carry incompatible types.
    /// </remarks>
    private List<Binder> FreshCopyRebased(
        List<Binder> binders,
        List<Binder> fromParameters,
        List<Binder> toParameters)
    {
        var result = new List<Binder>(binders.Count);

        for (int i = 0; i < binders.Count; i++)
        {
            ExprId domain = binders[i].Domain;
            for (int p = 0; p < fromParameters.Count; p++)
                if (fromParameters[p].FVar != toParameters[p].FVar)
                    domain = ReplaceFVar(domain, fromParameters[p].FVar, toParameters[p].FVar);
            for (int earlier = 0; earlier < i; earlier++)
                domain = ReplaceFVar(domain, binders[earlier].FVar, result[earlier].FVar);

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
    /// The recursor's parameter binders: implicit, and with their domains in weak head
    /// normal form.
    /// </summary>
    /// <remarks>
    /// Normalizing the domain is what makes classes with <c>outParam</c> parameters match.
    /// A class declared <c>HAdd (α : outParam (Type u)) ...</c> keeps <c>outParam (Type u)</c>
    /// in the inductive's own telescope, but Lean's exported recursor carries plain
    /// <c>Type u</c>. Since <c>outParam</c> is a reducible identity, the two are definitionally
    /// equal and only the syntactic form differs — but the syntactic form is exactly what a
    /// recursor comparison is testing.
    /// </remarks>
    private List<Binder> RecursorParams(List<Binder> binders)
    {
        var result = new List<Binder>(binders.Count);
        foreach (Binder b in binders)
        {
            // Instance parameters keep their annotation; everything else becomes implicit.
            BinderInfo info = b.Info == BinderInfo.InstImplicit ? b.Info : BinderInfo.Implicit;
            result.Add(new Binder(b.FVar, Whnf(b.Domain), b.Name, info));
        }
        return result;
    }

    /// <summary>
    /// Weak head normal form that unfolds only <c>@[reducible]</c> definitions.
    /// </summary>
    /// <remarks>
    /// The distinction is load-bearing for matching Lean's recursors. <c>outParam</c> is
    /// reducible and Lean unfolds it in a recursor's parameter domains; <c>SyntaxNodeKinds</c>
    /// is an ordinary definition and Lean leaves it folded. Using full whnf gets the first
    /// case right and the second wrong, which is how the difference was found — the two
    /// classes of mismatch pointed in opposite directions.
    /// </remarks>
    private ExprId WhnfReducible(ExprId e)
    {
        while (true)
        {
            Burn();
            ExprId core = WhnfCore(e);
            using Spine spine = SpineOf(core);
            ExprId head = spine.Head;

            if (_a.Kind(head) != ExprKind.Const) return core;

            ConstantInfo? c = _env.Find(_a.ConstName(head));
            if (c is null || c.Value is null || c.Reducibility != ReducibilityKind.Abbrev)
                return core;

            e = Rebuild(InstantiateConstLevels(c, head), in spine, 0);
        }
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
