using System;
using System.Collections.Generic;

namespace LeanSharp;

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

        for (uint j = 0; j < index; j++)
        {
            ExprId w = Whnf(ctorType);
            if (_a.Kind(w) != ExprKind.ForallE)
                throw new TypeCheckException($"the structure has no field {index}");
            ctorType = Subst.Instantiate1(_a, _a.BindingBody(w), _a.Proj(structName, j, value));
        }

        ExprId field = Whnf(ctorType);
        if (_a.Kind(field) != ExprKind.ForallE)
            throw new TypeCheckException($"the structure has no field {index}");

        return _a.BindingDomain(field);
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
