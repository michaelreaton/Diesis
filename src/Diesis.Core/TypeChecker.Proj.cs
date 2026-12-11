using System;
using System.Collections.Generic;

namespace Diesis;

public sealed partial class TypeChecker
{
    private readonly record struct StructureInfo(NameId Constructor, bool SupportsEta);

    /// <summary>Projection and eta metadata for single-constructor families without indices.</summary>
    /// <remarks>
    /// Recursive single-constructor inductives support projections, but Lean does not apply
    /// definitional structure eta to them. Keeping both facts in one record preserves projection
    /// typing and reduction without allowing the two registries to drift apart.
    /// </remarks>
    private readonly Dictionary<int, StructureInfo> _structures = [];

    private NameId _quotMk = NameId.Anonymous;
    private NameId _quotLift = NameId.Anonymous;
    private NameId _quotInd = NameId.Anonymous;

    /// <summary>
    /// Names the quotient constants, so that their reduction rules can fire.
    /// </summary>
    /// <remarks>
    /// The kernel carries no name table, so the names come from whoever admitted them. Quot
    /// is primitive: it is not an inductive type and its computation rule is built in rather
    /// than derived from constructors.
    /// </remarks>
    public void SetQuotNames(NameId mk, NameId lift, NameId ind)
    {
        _quotMk = mk;
        _quotLift = lift;
        _quotInd = ind;
    }

    /// <summary>
    /// Admits one of the four quotient constants, which must be exactly the constant the
    /// kernel's quotient rule is written for.
    /// </summary>
    /// <remarks>
    /// <para>
    /// The rule <c>Quot.lift f h (Quot.mk r a) = f a</c> is built in. It is only sound for the
    /// real <c>Quot</c>: it finds the function and the major premise by position, and it rests
    /// on <c>h</c> saying that <c>f</c> respects <c>r</c> up to the real <c>Eq</c>. A file is
    /// free to state any type for a constant it calls <c>Quot.lift</c>, so the stated type is
    /// compared with the one type each constant has, and nothing else is admitted.
    /// </para>
    /// <para>
    /// The names are the caller's because the kernel carries no name table; binder names play
    /// no part in the comparison.
    /// </para>
    /// </remarks>
    public ConstantInfo AddQuot(
        QuotNames names,
        QuotConstant which,
        NameId name,
        NameId[] levelParams,
        ExprId type)
    {
        ArgumentNullException.ThrowIfNull(names);
        ArgumentNullException.ThrowIfNull(levelParams);
        ResetFuel();

        NameId fixedName = which switch
        {
            QuotConstant.Type => names.Quot,
            QuotConstant.Mk => names.Mk,
            QuotConstant.Lift => names.Lift,
            _ => names.Ind,
        };
        if (name != fixedName)
            throw new TypeCheckException("a quotient constant does not carry its fixed name");

        int levelCount = which == QuotConstant.Lift ? 2 : 1;
        if (levelParams.Length != levelCount)
            throw new TypeCheckException(
                $"this quotient constant has {levelCount} universe parameter(s), not {levelParams.Length}");

        // Each constant is stated in terms of the ones before it, and those must be the
        // quotient constants themselves, not something else that was given their name.
        if (which != QuotConstant.Type) RequireQuotConstant(names.Quot);
        if (which == QuotConstant.Ind) RequireQuotConstant(names.Mk);
        if (which == QuotConstant.Lift) RequireEquality(names);

        NameId none = NameId.Anonymous;
        LevelId u = _lv.Param(levelParams[0]);
        ExprId prop = _a.Sort(LevelArena.Zero);
        ExprId sortU = _a.Sort(u);
        ExprId quot = _a.Const(names.Quot, [u]);

        // `α → α → Prop`, written where α is the innermost variable.
        ExprId relation = _a.Forall(none, _a.BVar(0), _a.Forall(none, _a.BVar(1), prop));

        ExprId expected;
        switch (which)
        {
            case QuotConstant.Type:
                // {α : Sort u} → (α → α → Prop) → Sort u
                expected = _a.Forall(none, sortU, _a.Forall(none, relation, sortU));
                break;

            case QuotConstant.Mk:
                // {α : Sort u} → (r : α → α → Prop) → α → Quot r
                expected = _a.Forall(none, sortU,
                    _a.Forall(none, relation,
                        _a.Forall(none, _a.BVar(1),
                            _a.App(_a.App(quot, _a.BVar(2)), _a.BVar(1)))));
                break;

            case QuotConstant.Lift:
            {
                // {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
                //   (∀ a b, r a b → f a = f b) → Quot r → β
                LevelId v = _lv.Param(levelParams[1]);
                ExprId eq = _a.Const(names.Eq, [v]);
                ExprId fa = _a.App(_a.BVar(3), _a.BVar(2));
                ExprId fb = _a.App(_a.BVar(3), _a.BVar(1));
                ExprId respects =
                    _a.Forall(none, _a.BVar(3),                                   // a : α
                        _a.Forall(none, _a.BVar(4),                               // b : α
                            _a.Forall(none, _a.App(_a.App(_a.BVar(4), _a.BVar(1)), _a.BVar(0)),   // r a b
                                _a.App(_a.App(_a.App(eq, _a.BVar(4)), fa), fb))));
                expected = _a.Forall(none, sortU,
                    _a.Forall(none, relation,
                        _a.Forall(none, _a.Sort(v),
                            _a.Forall(none, _a.Forall(none, _a.BVar(2), _a.BVar(1)),   // f : α → β
                                _a.Forall(none, respects,
                                    _a.Forall(none, _a.App(_a.App(quot, _a.BVar(4)), _a.BVar(3)),
                                        _a.BVar(3)))))));
                break;
            }

            default:
            {
                // {α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop} →
                //   (∀ a, β (Quot.mk r a)) → ∀ q, β q
                ExprId mk = _a.Const(names.Mk, [u]);
                ExprId motive = _a.Forall(none, _a.App(_a.App(quot, _a.BVar(1)), _a.BVar(0)), prop);
                ExprId onMk = _a.Forall(none, _a.BVar(2),
                    _a.App(_a.BVar(1), _a.App(_a.App(_a.App(mk, _a.BVar(3)), _a.BVar(2)), _a.BVar(0))));
                expected = _a.Forall(none, sortU,
                    _a.Forall(none, relation,
                        _a.Forall(none, motive,
                            _a.Forall(none, onMk,
                                _a.Forall(none, _a.App(_a.App(quot, _a.BVar(3)), _a.BVar(2)),
                                    _a.App(_a.BVar(2), _a.BVar(0)))))));
                break;
            }
        }

        CheckLevelParamsDeclared(levelParams, type);
        EnsureSort(type);
        if (type != expected && !IsDefEq(type, expected))
            throw new TypeCheckException("a quotient constant is declared at a type other than its own");

        ConstantInfo info = AddDeclaration(ConstantKind.Quot, name, levelParams, type, null);
        switch (which)
        {
            case QuotConstant.Mk: _quotMk = name; break;
            case QuotConstant.Lift: _quotLift = name; break;
            case QuotConstant.Ind: _quotInd = name; break;
        }

        return info;
    }

    private void RequireQuotConstant(NameId name)
    {
        if (!_env.Contains(name) || _env.Get(name).Kind != ConstantKind.Quot)
            throw new TypeCheckException("a quotient constant is declared before the one it is stated in terms of");
    }

    /// <summary>
    /// Requires <c>Eq</c> to be the equality the quotient rule assumes: an inductive family
    /// <c>{α : Sort u} → α → α → Prop</c> whose only constructor is
    /// <c>refl : {α : Sort u} → (a : α) → Eq a a</c>.
    /// </summary>
    private void RequireEquality(QuotNames names)
    {
        const string NotEquality = "the quotient constants need Eq to be the equality type, and it is not";

        if (!_env.Contains(names.Eq) || !_env.Contains(names.EqRefl))
            throw new TypeCheckException(NotEquality);

        ConstantInfo eq = _env.Get(names.Eq);
        ConstantInfo refl = _env.Get(names.EqRefl);
        if (eq.Kind != ConstantKind.Inductive || eq.LevelParams.Length != 1
            || refl.Kind != ConstantKind.Constructor
            || !_ctorMeta.TryGetValue(names.EqRefl.Value, out ConstructorMeta? meta)
            || meta.InductiveName != names.Eq)
            throw new TypeCheckException(NotEquality);

        int constructors = 0;
        foreach (ConstructorMeta ctor in _ctorMeta.Values)
            if (ctor.InductiveName == names.Eq) constructors++;
        if (constructors != 1)
            throw new TypeCheckException(NotEquality);

        NameId none = NameId.Anonymous;
        LevelId u = _lv.Param(eq.LevelParams[0]);
        ExprId sortU = _a.Sort(u);
        ExprId eqConst = _a.Const(names.Eq, [u]);

        ExprId eqType = _a.Forall(none, sortU,
            _a.Forall(none, _a.BVar(0),
                _a.Forall(none, _a.BVar(1), _a.Sort(LevelArena.Zero))));
        ExprId reflType = _a.Forall(none, sortU,
            _a.Forall(none, _a.BVar(0),
                _a.App(_a.App(_a.App(eqConst, _a.BVar(1)), _a.BVar(0)), _a.BVar(0))));

        if ((eq.Type != eqType && !IsDefEq(eq.Type, eqType))
            || !refl.LevelParams.AsSpan().SequenceEqual(eq.LevelParams)
            || (refl.Type != reflType && !IsDefEq(refl.Type, reflType)))
            throw new TypeCheckException(NotEquality);
    }

    internal void RegisterStructure(NameId inductiveName, NameId ctorName, bool supportsEta)
        => _structures[inductiveName.Value] = new StructureInfo(ctorName, supportsEta);

    // ---- accessors for the reference kernel ------------------------------
    //
    // The naive kernel reimplements reduction, definitional equality and inference, but
    // shares the metadata that was *derived from declarations* rather than chosen as a
    // strategy. Duplicating that would test the copy rather than the kernel.

    public bool TryStructureConstructor(NameId inductiveName, out NameId ctorName)
    {
        if (_structures.TryGetValue(inductiveName.Value, out StructureInfo info))
        {
            ctorName = info.Constructor;
            return true;
        }

        ctorName = default;
        return false;
    }

    public bool TryEtaStructureConstructor(NameId inductiveName, out NameId ctorName)
    {
        if (_structures.TryGetValue(inductiveName.Value, out StructureInfo info) && info.SupportsEta)
        {
            ctorName = info.Constructor;
            return true;
        }

        ctorName = default;
        return false;
    }

    public int StructureCount => _structures.Count;

    public int EtaStructureCount
    {
        get
        {
            int count = 0;
            foreach (StructureInfo info in _structures.Values)
                if (info.SupportsEta) count++;
            return count;
        }
    }

    public bool IsQuotMk(NameId name) => !_quotMk.IsAnonymous && name == _quotMk;

    /// <summary>Argument positions of the major premise and the lifted function, or (-1, -1).</summary>
    public (int Major, int Function) QuotPositions(NameId name)
    {
        if (_quotLift.IsAnonymous) return (-1, -1);
        if (name == _quotLift) return (5, 3);
        if (name == _quotInd) return (4, 3);
        return (-1, -1);
    }

    public bool TryNatConstructors(out NameId zero, out NameId succ)
    {
        zero = _nat?.Zero ?? NameId.Anonymous;
        succ = _nat?.Succ ?? NameId.Anonymous;
        return _nat is not null && !zero.IsAnonymous && !succ.IsAnonymous;
    }

    public bool TryLiteralType(LiteralKind kind, out NameId name)
    {
        name = kind == LiteralKind.Nat ? NatName : StringName;
        return !name.IsAnonymous;
    }

    /// <summary>
    /// The type of a structure projection.
    /// </summary>
    /// <remarks>
    /// Earlier fields are substituted by their own projections of the same value, which is
    /// what makes dependent fields work: in <c>{ fst : α, snd : β fst }</c>, the type of
    /// <c>p.snd</c> is <c>β p.fst</c>, not <c>β</c> applied to some unrelated variable.
    /// </remarks>
    private ExprId InferProj(ExprId e)
    {
        NameId structName = _a.ProjStruct(e);
        uint index = _a.ProjIndex(e);
        ExprId value = _a.ProjExpr(e);

        ExprId valueType = Whnf(Infer(value));
        using Spine typeSpine = SpineOf(valueType);
        ExprId head = typeSpine.Head;

        if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != structName)
            throw new TypeCheckException(
                $"projection expects a value of the structure it names (#{structName.Value})");

        if (!_structures.TryGetValue(structName.Value, out StructureInfo structure))
            throw new TypeCheckException(
                $"#{structName.Value} is not a single-constructor type and has no projections");

        NameId ctorName = structure.Constructor;

        ConstantInfo ctor = _env.Get(ctorName);
        ConstructorMeta meta = _ctorMeta[ctorName.Value];

        if (typeSpine.Count < meta.NumParams)
            throw new TypeCheckException("the structure type is not fully applied to its parameters");

        ExprId ctorType = InstantiateLevelsIn(ctor.Type, ctor.LevelParams, _a.ConstLevels(head));

        for (int i = 0; i < meta.NumParams; i++)
        {
            ExprId w = Whnf(ctorType);
            if (_a.Kind(w) != ExprKind.ForallE)
                throw new TypeCheckException("the constructor has fewer parameters than declared");
            ctorType = Subst.Instantiate1(_a, _a.BindingBody(w), typeSpine[i]);
        }

        // A proof may not be taken apart to obtain data. Two proofs of one proposition are
        // definitionally equal, so a projection that returned data from one would make any two
        // values of the field's type equal. Whether the structure is a proposition is asked of
        // the type this value actually has, with its universe arguments in place: a structure
        // in `Sort u` is a proposition at `u := 0` and only there. As in Lean's `is_prop`, the
        // type of the type must reduce to a sort: a stuck sort is an error, not "not a
        // proposition" (lean4#14807; the Arena's bugs/proj-of-subst-prop).
        bool structIsProp = _lv.IsZero(_lv.Normalize(EnsureSort(valueType)));

        for (uint j = 0; j < index; j++)
        {
            ExprId w = Whnf(ctorType);
            if (_a.Kind(w) != ExprKind.ForallE)
                throw new TypeCheckException($"the structure has no field {index}");

            ExprId body = _a.BindingBody(w);
            if (_a.LooseBVars(body) > 0)
            {
                // A later field that depends on this one would mention the projection of it.
                if (structIsProp && !_lv.IsZero(_lv.Normalize(EnsureSort(_a.BindingDomain(w)))))
                    throw new TypeCheckException(
                        $"field {index} of a proposition depends on field {j}, which is not a proof");
                ctorType = Subst.Instantiate1(_a, body, _a.Proj(structName, j, value));
            }
            else
            {
                ctorType = body;
            }
        }

        ExprId field = Whnf(ctorType);
        if (_a.Kind(field) != ExprKind.ForallE)
            throw new TypeCheckException($"the structure has no field {index}");

        ExprId fieldType = _a.BindingDomain(field);
        if (structIsProp && !_lv.IsZero(_lv.Normalize(EnsureSort(fieldType))))
            throw new TypeCheckException(
                $"field {index} of a proposition is not a proof and cannot be projected");

        return fieldType;
    }

    /// <summary>Projection out of a literal constructor application selects the field.</summary>
    internal bool TryProj(ExprId e, out ExprId result)
    {
        result = default;
        if (_a.Kind(e) != ExprKind.Proj) return false;

        ExprId inner = Whnf(_a.ProjExpr(e));

        // A string literal is a `String.mk` application in disguise. Without this, projecting
        // its field — which is how `String.toByteArray` reduces — is stuck on a normal form.
        //
        // Reduced again afterwards because `String.mk` is a *definition* over the real
        // constructor, not the constructor itself: since Lean 4.33 a String holds a ByteArray
        // and a proof that it is valid UTF-8, and `String.mk` is the bridge from a list of
        // characters. Handing the unreduced application to the spine below finds a definition
        // at the head, no constructor, and the projection stays exactly as stuck as before.
        if (TryExpandStrLit(inner, out ExprId asCtor)) inner = Whnf(asCtor);

        // Head first, arguments only once the head is known to be the right constructor. Nearly
        // every projection attempt is rejected here, and building the argument list before asking
        // meant an allocation per rejection.
        ExprId head = SpineHead(inner, out int argCount);
        if (_a.Kind(head) != ExprKind.Const) return false;

        ConstructorMeta? meta = FindConstructor(_a.ConstName(head));
        if (meta is null) return false;
        if (argCount != meta.NumParams + meta.NumFields) return false;

        uint index = _a.ProjIndex(e);
        if (index >= meta.NumFields) return false;

        using Spine spine = SpineOf(inner);

        result = spine[(int)(meta.NumParams + index)];
        return true;
    }

    /// <summary>
    /// The quotient computation rule.
    /// </summary>
    /// <remarks>
    /// <c>Quot.lift f h (Quot.mk r a)</c> reduces to <c>f a</c>, and <c>Quot.ind</c> likewise.
    /// <c>Quot.sound</c> has no computational content — it is the axiom, and the only part of
    /// the quotient machinery that is an assumption rather than a rule.
    /// </remarks>
    internal bool TryQuot(ExprId e, out ExprId result)
    {
        result = default;
        if (_quotMk.IsAnonymous) return false;

        using Spine spine = SpineOf(e);
        ExprId head = spine.Head;
        if (_a.Kind(head) != ExprKind.Const) return false;

        NameId name = _a.ConstName(head);

        // Quot.lift {α} {r} {β} (f) (h) (q)   — the major premise is argument 5, f is 3.
        // Quot.ind  {α} {r} {β} (h) (q)       — the major premise is argument 4, h is 3.
        int majorPos, funPos;
        if (name == _quotLift) { majorPos = 5; funPos = 3; }
        else if (name == _quotInd) { majorPos = 4; funPos = 3; }
        else return false;

        if (spine.Count < majorPos + 1) return false;

        ExprId major = Whnf(spine[majorPos]);
        using Spine mkSpine = SpineOf(major);
        ExprId mkHead = mkSpine.Head;

        if (_a.Kind(mkHead) != ExprKind.Const || _a.ConstName(mkHead) != _quotMk) return false;
        if (mkSpine.Count != 3) return false;   // Quot.mk {α} (r) (a)

        ExprId reduct = _a.App(spine[funPos], mkSpine[2]);

        for (int i = majorPos + 1; i < spine.Count; i++)
            reduct = _a.App(reduct, spine[i]);

        result = reduct;
        return true;
    }
}
