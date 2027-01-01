// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis;

internal sealed partial class TypeChecker
{
    private readonly record struct StructureInfo(NameId Constructor, bool SupportsEta);

    /// <summary>Projection and eta metadata for single-constructor families.</summary>
    /// <remarks>
    /// Recursive single-constructor inductives support projections, but Lean does not apply
    /// definitional structure eta to them. Keeping both facts in one record preserves projection
    /// typing and reduction without allowing the two registries to drift apart.
    /// </remarks>
    private readonly RecordsByName<StructureInfo> _structures;
    private PackedStructEntry[]?[] _structPages = new PackedStructEntry[64][];

    private readonly struct PackedStructEntry(NameId constructor, byte flags)
    {
        internal const byte PresentBit = 1;
        internal const byte EtaBit = 2;
        internal readonly NameId Constructor = constructor;
        internal readonly byte Flags = flags;
    }

    private NameId _quotMk = NameId.None;
    private NameId _quotLift = NameId.None;
    private NameId _quotInd = NameId.None;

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
        if (which is not (QuotConstant.Type or QuotConstant.Mk or QuotConstant.Lift or QuotConstant.Ind))
            throw new ArgumentOutOfRangeException(nameof(which), which, "There are four quotient constants.");
        _classicDepth++;
        try
        {
            return AddQuotCore(names, which, name, levelParams, type);
        }
        finally { _classicDepth--; }
    }

    private ConstantInfo AddQuotCore(
        QuotNames names,
        QuotConstant which,
        NameId name,
        NameId[] levelParams,
        ExprId type)
    {
        if (_openAdmissions != 0)
            throw new InvalidOperationException("A quotient constant is not admitted while an admission is open.");
        _a.RequireTerm(type);
        if (_runIdle) EndRun();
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

        // Lean adds the four at once, after it has looked at `Eq` and at all four names.
        RequireFreeQuotNames(names.Quot, names.Mk, names.Lift, names.Ind);
        if (_env.Contains(names.Eq)) RequireEquality(names);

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
                expected = _a.Forall(none, sortU, _a.Forall(none, relation,
                    LeanProfile.Renovated ? _a.Sort(_lv.Max(_lv.Succ(LevelArena.Zero), u)) : sortU));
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
        if (!SameAsWritten(type, expected))
            throw new TypeCheckException("a quotient constant is declared at a type other than its own");

        ConstantInfo info = AddChecked(ConstantKind.Quot, name, levelParams, type, null);
        switch (which)
        {
            case QuotConstant.Mk: _quotMk = name; break;
            case QuotConstant.Lift: _quotLift = name; break;
            case QuotConstant.Ind: _quotInd = name; break;
        }

        return info;
    }

    /// <summary>
    /// What <see cref="AddQuot"/> asks of the constants around the quotient ones, asked once more
    /// when the whole file has been read: a file may declare them after. If no quotient constant was
    /// admitted, only their names matter: up to 4.37 Lean's program looks for <c>Quot.mk</c>, <c>Quot.lift</c>
    /// and <c>Quot.ind</c> among the constants the kernel made (LeanChecker.lean, checkExport), and so
    /// a file cannot give them to anything else. <c>Quot</c> by itself it may use.
    /// </summary>
    public void CheckQuotients(QuotNames names)
    {
        ArgumentNullException.ThrowIfNull(names);
        if (!IsQuot(names.Quot) && !IsQuot(names.Mk) && !IsQuot(names.Lift) && !IsQuot(names.Ind))
        {
            if (!LeanProfile.Renovated) RequireFreeQuotNames(names.Mk, names.Lift, names.Ind);
            return;
        }
        RequireFreeQuotNames(names.Quot, names.Mk, names.Lift, names.Ind);
        RequireEquality(names);
    }

    private bool IsQuot(NameId name) => _env.Contains(name) && _env.Get(name).Kind == ConstantKind.Quot;

    private void RequireFreeQuotNames(params ReadOnlySpan<NameId> names)
    {
        foreach (NameId name in names)
            if (_env.Contains(name) && !IsQuot(name))
                throw new TypeCheckException("the name of a quotient constant belongs to another declaration");
    }

    /// <summary>
    /// Whether a type is written as Lean writes it, binder names and annotations aside. That is
    /// Lean's own comparison; a type that is merely equal after computing is refused.
    /// </summary>
    private bool SameAsWritten(ExprId type, ExprId expected)
        => type == expected || _a.StructurallyEqualIgnoringBinderInfo(type, expected);

    private void RequireQuotConstant(NameId name)
    {
        if (!_env.Contains(name) || _env.Get(name).Kind != ConstantKind.Quot)
            throw new TypeCheckException("a quotient constant is declared before the one it is stated in terms of");
    }

    /// <summary>
    /// Requires <c>Eq</c> to be the equality the quotient rule assumes: an inductive family
    /// <c>{α : Sort u} → α → α → Prop</c> with one constructor, of the type
    /// <c>{α : Sort u} → (a : α) → Eq a a</c>. Lean asks nothing about the constructor's name.
    /// </summary>
    private void RequireEquality(QuotNames names)
    {
        const string NotEquality = "the quotient constants need Eq to be the equality type, and it is not";

        if (!_env.Contains(names.Eq))
            throw new TypeCheckException(NotEquality);

        ConstantInfo eq = _env.Get(names.Eq);
        int constructors = 0, constructor = 0;
        for (RecordsByName<ConstructorMeta>? records = _ctorMeta; records is not null; records = records.Below)
        {
            foreach ((int name, ConstructorMeta ctor) in records.Own)
            {
                if (ctor.InductiveName != names.Eq) continue;
                constructors++;
                constructor = name;
            }
        }
        if (eq.Kind != ConstantKind.Inductive || eq.LevelParams.Length != 1 || constructors != 1)
            throw new TypeCheckException(NotEquality);
        ConstantInfo refl = _env.Get(new NameId(constructor));
        if (refl.Kind != ConstantKind.Constructor)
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

        if (!SameAsWritten(eq.Type, eqType)
            || !refl.LevelParams.AsSpan().SequenceEqual(eq.LevelParams)
            || !SameAsWritten(refl.Type, reflType))
            throw new TypeCheckException(NotEquality);
    }

    /// <summary>Records a family with one constructor, if Lean allows projections from it.</summary>
    /// <remarks>
    /// Lean's kernel before 4.38 allows them from a family with indices too: its <c>infer_proj</c>
    /// asks for as many arguments as there are parameters and indices. From 4.38 such a family has
    /// none. Definitional eta is for families without indices whose fields do not mention the family,
    /// in every version (Lean's <c>is_non_rec_structure</c>).
    /// </remarks>
    private void RegisterIfStructure(InductiveDecl decl, bool isRecursive)
    {
        bool indexed = decl.NumIndices != 0;
        if (decl.Features?.Projections ?? (decl.Ctors.Length == 1 && !(indexed && LeanProfile.Renovated)))
            RegisterStructure(decl.Name, decl.Ctors[0].Name, supportsEta: decl.Features?.Eta ?? !(isRecursive || indexed));
    }

    internal void RegisterStructure(NameId inductiveName, NameId ctorName, bool supportsEta)
    {
        int raw = inductiveName.Value;
        _structures[raw] = new StructureInfo(ctorName, supportsEta);
        if (_branchOf is not null)
        {
            if (raw >> MetaPageShift is var own && (uint)own < (uint)_structPages.Length)
                OwnPage(ref _structPages, _branchOf._structPages, own)[raw & (int)MetaPageMask] =
                    new PackedStructEntry(ctorName, (byte)(PackedStructEntry.PresentBit | (supportsEta ? PackedStructEntry.EtaBit : 0)));
            return;
        }
        int curCapacity = _structPages.Length << MetaPageShift;
        if (DenseTableTakes(raw, curCapacity))
        {
            int page = raw >> MetaPageShift;
            if (page >= _structPages.Length)
            {
                int before = curCapacity;
                int nextPages = _structPages.Length;
                while (nextPages <= page) nextPages <<= 1;
                Array.Resize(ref _structPages, nextPages);
                int after = nextPages << MetaPageShift;
                foreach (KeyValuePair<int, StructureInfo> entry in _structures.Own)
                {
                    if (entry.Key >= before && entry.Key < after)
                    {
                        int ep = entry.Key >> MetaPageShift;
                        byte ef = (byte)(PackedStructEntry.PresentBit | (entry.Value.SupportsEta ? PackedStructEntry.EtaBit : 0));
                        (_structPages[ep] ??= new PackedStructEntry[MetaPageSize])[entry.Key & (int)MetaPageMask] =
                            new PackedStructEntry(entry.Value.Constructor, ef);
                    }
                }
            }
            byte flags = (byte)(PackedStructEntry.PresentBit | (supportsEta ? PackedStructEntry.EtaBit : 0));
            (_structPages[page] ??= new PackedStructEntry[MetaPageSize])[raw & (int)MetaPageMask] =
                new PackedStructEntry(ctorName, flags);
        }
    }

    // ---- accessors for the reference kernel ------------------------------
    //
    // The naive kernel reimplements reduction, definitional equality and inference, but
    // shares the metadata that was *derived from declarations* rather than chosen as a
    // strategy. Duplicating that would test the copy rather than the kernel.

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public bool TryStructureConstructor(NameId inductiveName, out NameId ctorName)
    {
        uint u = (uint)inductiveName.Value;
        uint page = u >> MetaPageShift;
        PackedStructEntry[]?[] pages = _structPages;
        if (page < (uint)pages.Length)
        {
            PackedStructEntry[]? bucket = pages[page];
            if (bucket is not null)
            {
                PackedStructEntry e = bucket[u & MetaPageMask];
                if (e.Flags != 0)
                {
                    ctorName = e.Constructor;
                    return true;
                }
            }
            ctorName = default;
            return false;
        }
        return TryStructureConstructorSparse(inductiveName.Value, out ctorName);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private bool TryStructureConstructorSparse(int raw, out NameId ctorName)
    {
        if (_structures.TryGetValue(raw, out StructureInfo info))
        {
            ctorName = info.Constructor;
            return true;
        }
        ctorName = default;
        return false;
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public bool TryEtaStructureConstructor(NameId inductiveName, out NameId ctorName)
    {
        uint u = (uint)inductiveName.Value;
        uint page = u >> MetaPageShift;
        PackedStructEntry[]?[] pages = _structPages;
        if (page < (uint)pages.Length)
        {
            PackedStructEntry[]? bucket = pages[page];
            if (bucket is not null)
            {
                PackedStructEntry e = bucket[u & MetaPageMask];
                if ((e.Flags & PackedStructEntry.EtaBit) != 0)
                {
                    ctorName = e.Constructor;
                    return true;
                }
            }
            ctorName = default;
            return false;
        }
        return TryEtaStructureConstructorSparse(inductiveName.Value, out ctorName);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private bool TryEtaStructureConstructorSparse(int raw, out NameId ctorName)
    {
        if (_structures.TryGetValue(raw, out StructureInfo info) && info.SupportsEta)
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
            for (RecordsByName<StructureInfo>? records = _structures; records is not null; records = records.Below)
            {
                foreach ((_, StructureInfo info) in records.Own)
                    if (info.SupportsEta) count++;
            }
            return count;
        }
    }

    public bool IsQuotMk(NameId name) => !_quotMk.IsNone && name == _quotMk;

    /// <summary>Argument positions of the major premise and the lifted function, or (-1, -1).</summary>
    public (int Major, int Function) QuotPositions(NameId name)
    {
        if (_quotLift.IsNone) return (-1, -1);
        if (name == _quotLift) return (5, 3);
        if (name == _quotInd) return (4, 3);
        return (-1, -1);
    }

    public bool TryNatConstructors(out NameId zero, out NameId succ)
    {
        zero = _nat?.Zero ?? NameId.None;
        succ = _nat?.Succ ?? NameId.None;
        return _nat is not null && !zero.IsNone && !succ.IsNone;
    }

    public bool TryLiteralType(LiteralKind kind, out NameId name)
    {
        name = kind == LiteralKind.Nat ? NatName : StringName;
        return !name.IsNone;
    }

    /// <summary>
    /// The type of a structure projection.
    /// </summary>
    /// <remarks>
    /// Earlier fields are substituted by their own projections of the same value, which is
    /// what makes dependent fields work: in <c>{ fst : α, snd : β fst }</c>, the type of
    /// <c>p.snd</c> is <c>β p.fst</c>, not <c>β</c> applied to some unrelated variable.
    /// </remarks>
    private ExprId InferProj(ExprId e, bool inferOnly)
    {
        NameId structName = _a.ProjStruct(e);
        uint index = _a.ProjIndex(e);
        ExprId value = _a.ProjExpr(e);

        ExprId valueType = Whnf(Infer(value, inferOnly));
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

        // A proof may not be taken apart to obtain data. Two proofs of one proposition are
        // definitionally equal, so a projection that returned data from one would make any two
        // values of the field's type equal. Whether the structure is a proposition is asked of
        // the type this value actually has, with its universe arguments in place: a structure
        // in `Sort u` is a proposition at `u := 0` and only there. As in Lean's `is_prop`, the
        // type of the type must reduce to a sort: a stuck sort is an error, not "not a
        // proposition" (lean4#14807; the Arena's bugs/proj-of-subst-prop).
        bool structIsProp = _lv.IsZero(_lv.Normalize(EnsureSort(valueType), _levelStep));
        if (!structIsProp)
        {
            // Admission requires every parameter and field to be a visible forall. Neither
            // level nor term substitution can change those binders. Take just the selected
            // domain, then substitute its universes before inserting terms from the caller.
            ExprId fieldBinder = ctor.Type;
            var args = new List<ExprId>();
            for (int i = 0; i < meta.NumParams; i++)
            {
                if (_a.Kind(fieldBinder) != ExprKind.ForallE)
                    throw new TypeCheckException("the constructor has fewer parameters than declared");
                args.Add(typeSpine[i]);
                fieldBinder = _a.BindingBody(fieldBinder);
            }

            for (uint j = 0; j < index; j++)
            {
                if (_a.Kind(fieldBinder) != ExprKind.ForallE)
                    throw new TypeCheckException($"the structure has no field {index}");
                args.Add(_a.Proj(structName, j, value));
                fieldBinder = _a.BindingBody(fieldBinder);
            }

            if (_a.Kind(fieldBinder) != ExprKind.ForallE)
                throw new TypeCheckException($"the structure has no field {index}");
            ExprId domain = InstantiateLevelsIn(_a.BindingDomain(fieldBinder), ctor.LevelParams, _a.ConstLevels(head));
            return InstantiateRev(domain, args);
        }

        // In Prop the dependency check below needs the remaining telescope after each
        // substitution, so keep opening it one binder at a time.
        ExprId ctorType = ConstInstanceType(ctor, _a.Const(ctorName, _a.ConstLevels(head)));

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

            ExprId body = _a.BindingBody(w);
            if (_a.LooseBVars(body) > 0)
            {
                // A later field that depends on this one would mention the projection of it.
                if (!_lv.IsZero(_lv.Normalize(EnsureSort(_a.BindingDomain(w)), _levelStep)))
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
        if (!_lv.IsZero(_lv.Normalize(EnsureSort(fieldType), _levelStep)))
            throw new TypeCheckException(
                $"field {index} of a proposition is not a proof and cannot be projected");

        return fieldType;
    }

    /// <summary>Projection out of a literal constructor application selects the field.</summary>
    internal bool TryProj(ExprId e, out ExprId result, bool cheapProj = false)
    {
        result = default;
        if (_a.Kind(e) != ExprKind.Proj) return false;

        ExprId inner = cheapProj ? WhnfCore(_a.ProjExpr(e), cheapProj: true) : Whnf(_a.ProjExpr(e));

        return TryConstructorField(inner, _a.ProjStruct(e), _a.ProjIndex(e), out result);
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
        if (_quotMk.IsNone) return false;

        // Head first, as iota does: this is tried on every term left in weak head normal form,
        // and almost none of them is a quotient eliminator.
        ExprId head = _a.AppHead(e);
        if (_a.Kind(head) != ExprKind.Const) return false;

        NameId name = _a.ConstName(head);

        // Quot.lift {α} {r} {β} (f) (h) (q)   — the major premise is argument 5, f is 3.
        // Quot.ind  {α} {r} {β} (h) (q)       — the major premise is argument 4, h is 3.
        int majorPos, funPos;
        if (name == _quotLift) { majorPos = 5; funPos = 3; }
        else if (name == _quotInd) { majorPos = 4; funPos = 3; }
        else return false;

        using Spine spine = SpineOf(e);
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
