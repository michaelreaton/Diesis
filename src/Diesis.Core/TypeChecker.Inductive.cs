// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis;

public sealed partial class TypeChecker
{
    private readonly Dictionary<int, ConstructorMeta> _ctorMeta = [];
    private readonly Dictionary<int, RecursorMeta> _recMeta = [];
    private const int MetaPageShift = 6;
    private const int MetaPageSize = 1 << MetaPageShift;
    private const uint MetaPageMask = MetaPageSize - 1u;
    private ConstructorMeta?[]?[] _ctorPages = new ConstructorMeta?[64][];
    private RecursorMeta?[]?[] _recPages = new RecursorMeta?[64][];

    /// <summary>
    /// Whether a table of the given length holds this name, as it is or once grown: a name
    /// within four times the table's length, or below 65,536, and below 2^29. Any other name
    /// is in the dictionary alone, and is not below the table's length.
    /// </summary>
    /// <remarks>
    /// Four times the length is computed in 64 bits. In 32 it wraps at a length of 2^29, the
    /// longest a table gets, the reach falls back to 65,536, and a name the table already
    /// covers would be entered in the dictionary and not in the table that lookups read.
    /// </remarks>
    internal static bool DenseTableTakes(int raw, int length)
        => raw >= 0 && raw < (1 << 29) && raw < Math.Max((long)length * 4, 65536);

    private void SetCtorMeta(NameId name, ConstructorMeta meta)
    {
        int raw = name.Value;
        _ctorMeta[raw] = meta;
        int curCapacity = _ctorPages.Length << MetaPageShift;
        if (DenseTableTakes(raw, curCapacity))
        {
            int page = raw >> MetaPageShift;
            if (page >= _ctorPages.Length)
            {
                int before = curCapacity;
                int nextPages = _ctorPages.Length;
                while (nextPages <= page) nextPages <<= 1;
                Array.Resize(ref _ctorPages, nextPages);
                int after = nextPages << MetaPageShift;
                foreach (KeyValuePair<int, ConstructorMeta> entry in _ctorMeta)
                {
                    if (entry.Key >= before && entry.Key < after)
                    {
                        int ep = entry.Key >> MetaPageShift;
                        (_ctorPages[ep] ??= new ConstructorMeta?[MetaPageSize])[entry.Key & (int)MetaPageMask] = entry.Value;
                    }
                }
            }
            (_ctorPages[page] ??= new ConstructorMeta?[MetaPageSize])[raw & (int)MetaPageMask] = meta;
        }
    }

    private void SetRecMeta(NameId name, RecursorMeta meta)
    {
        int raw = name.Value;
        _recMeta[raw] = meta;
        int curCapacity = _recPages.Length << MetaPageShift;
        if (DenseTableTakes(raw, curCapacity))
        {
            int page = raw >> MetaPageShift;
            if (page >= _recPages.Length)
            {
                int before = curCapacity;
                int nextPages = _recPages.Length;
                while (nextPages <= page) nextPages <<= 1;
                Array.Resize(ref _recPages, nextPages);
                int after = nextPages << MetaPageShift;
                foreach (KeyValuePair<int, RecursorMeta> entry in _recMeta)
                {
                    if (entry.Key >= before && entry.Key < after)
                    {
                        int ep = entry.Key >> MetaPageShift;
                        (_recPages[ep] ??= new RecursorMeta?[MetaPageSize])[entry.Key & (int)MetaPageMask] = entry.Value;
                    }
                }
            }
            (_recPages[page] ??= new RecursorMeta?[MetaPageSize])[raw & (int)MetaPageMask] = meta;
        }
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public ConstructorMeta? FindConstructor(NameId n)
    {
        uint u = (uint)n.Value;
        uint page = u >> MetaPageShift;
        ConstructorMeta?[]?[] pages = _ctorPages;
        if (page < (uint)pages.Length)
        {
            ConstructorMeta?[]? bucket = pages[page];
            return bucket is not null ? bucket[u & MetaPageMask] : null;
        }
        return FindConstructorSparse(n.Value);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private ConstructorMeta? FindConstructorSparse(int raw)
        => _ctorMeta.TryGetValue(raw, out ConstructorMeta? m) ? m : null;

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    public RecursorMeta? FindRecursor(NameId n)
    {
        uint u = (uint)n.Value;
        uint page = u >> MetaPageShift;
        RecursorMeta?[]?[] pages = _recPages;
        if (page < (uint)pages.Length)
        {
            RecursorMeta?[]? bucket = pages[page];
            return bucket is not null ? bucket[u & MetaPageMask] : null;
        }
        return FindRecursorSparse(n.Value);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private RecursorMeta? FindRecursorSparse(int raw)
        => _recMeta.TryGetValue(raw, out RecursorMeta? m) ? m : null;

    // ---- telescopes ------------------------------------------------------

    private readonly record struct Binder(ExprId FVar, ExprId Domain, NameId Name, BinderInfo Info);

#if DIESIS_V5
    private readonly record struct RawBinder(ExprId Domain, NameId Name, BinderInfo Info);
#endif

#if DIESIS_V5
    /// <summary>
    /// <see cref="Whnf"/>, except that a pi or a sort is returned as it is: no rule applies
    /// to either, and the call would only look the term up and remember it.
    /// </summary>
    private ExprId WhnfUnlessBinderOrSort(ExprId e)
        => _a.Kind(e) is ExprKind.ForallE or ExprKind.Sort ? e : Whnf(e);

#endif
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
#if DIESIS_V5
            ExprId w = WhnfUnlessBinderOrSort(cur);
#else
            ExprId w = Whnf(cur);
#endif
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
#if DIESIS_V5
        => OpenManifestTelescope(type, [], max);

    /// <summary>
    /// Opens the leading foralls of a type as written, whose loose bound variables beyond
    /// them are <paramref name="outer"/>, innermost last.
    /// </summary>
    private (List<Binder> Binders, ExprId Body) OpenManifestTelescope(ExprId type, List<ExprId> outer, int max = int.MaxValue)
    {
        var binders = new List<Binder>();
        var locals = new List<ExprId>(outer);
#else
    {
        var binders = new List<Binder>();
        var locals = new List<ExprId>();
#endif
        ExprId cur = type;

        // A substitution of fresh locals cannot expose a new forall. Open each
        // domain under its prefix and visit the remaining body only once.
        while (binders.Count < max && _a.Kind(cur) == ExprKind.ForallE)
        {
            Burn();
            ExprId dom = InstantiateRev(_a.BindingDomain(cur), locals);
            ExprId fv = PushLocal(dom);
            binders.Add(new Binder(fv, dom, _a.BinderName(cur), _a.Binder(cur)));
            locals.Add(fv);
            cur = _a.BindingBody(cur);
        }

        return (binders, InstantiateRev(cur, locals));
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
#if DIESIS_V5
    private void CheckUniformOccurrencesSingle(InductiveDecl decl, int nParams, LevelId[] levels)
    {
        uint targetRaw = (uint)decl.Name.Value;
        uint floor = _a.MentionFloor(decl.Name);
        TermWalk walk = (_walkB ??= new()).Begin();
        foreach (ConstructorDecl ctor in decl.Ctors)
            walk.Push(ctor.Type.Value);

        while (walk.Pending > 0)
        {
            ulong key = walk.Pop();
            ExprId e = new((uint)key);
            int depth = (int)(key >> 32);
            if (e.Value < floor || !walk.Add(key) || !OccursSingle(decl.Name, e)) continue;

            ref readonly Node n = ref _a[e];
            switch (n.Tag)
            {
                case ExprKind.Const:
                    if (n.A == targetRaw)
                    {
                        if (!IsUniformOccurrence(e, e, 0, nParams, depth, levels))
                            throw new InductiveException(InductiveErrorCode.NonUniformOccurrence,
                                "a type being declared occurs in a constructor without being applied to " +
                                "the declaration's parameters and universe parameters");
                    }
                    break;
                case ExprKind.App:
                    ExprId head = new ExprId(n.C);
                    ref readonly Node hn = ref _a[head];
                    if (hn.Tag == ExprKind.Const && hn.A == targetRaw)
                    {
                        int argCount = 0;
                        for (ExprId cur = e; _a.Kind(cur) == ExprKind.App; cur = _a.AppFn(cur))
                            argCount++;
                        if (argCount <= nParams)
                        {
                            if (!IsUniformOccurrence(e, head, argCount, nParams, depth, levels))
                                throw new InductiveException(InductiveErrorCode.NonUniformOccurrence,
                                    "a type being declared occurs in a constructor without being applied to " +
                                    "the declaration's parameters and universe parameters");
                            continue;
                        }
                    }

                    walk.Push(((ulong)(uint)depth << 32) | n.B);
                    walk.Push(((ulong)(uint)depth << 32) | n.A);
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    walk.Push(((ulong)(uint)(depth + 1) << 32) | n.B);
                    walk.Push(((ulong)(uint)depth << 32) | n.A);
                    break;
                case ExprKind.LetE:
                    walk.Push(((ulong)(uint)(depth + 1) << 32) | n.C);
                    walk.Push(((ulong)(uint)depth << 32) | n.B);
                    walk.Push(((ulong)(uint)depth << 32) | n.A);
                    break;
                case ExprKind.Proj:
                    walk.Push(((ulong)(uint)depth << 32) | n.C);
                    break;
            }
        }

        walk.End();
    }

    // With the family's set of names, a subterm that mentions none of them
    // holds no occurrence, and the answer is shared with the other scans.
    private void CheckUniformOccurrences(InductiveDecl[] members, int nParams, LevelId[] levels, Dictionary<int, int> mentions)
    {
        // A key is a term and the binder depth it is met at, the depth above its identity.
        TermWalk walk = (_walkB ??= new()).Begin();
        foreach (InductiveDecl member in members)
            foreach (ConstructorDecl ctor in member.Ctors)
                walk.Push(ctor.Type.Value);

        while (walk.Pending > 0)
        {
            ulong key = walk.Pop();
            ExprId e = new((uint)key);
            int depth = (int)(key >> 32);
            if (!walk.Add(key) || !OccursAny(mentions, e)) continue;

            ref readonly Node n = ref _a[e];
            switch (n.Tag)
            {
                case ExprKind.Const:
                    if (mentions.ContainsKey((int)n.A))
                    {
                        if (!IsUniformOccurrence(e, e, 0, nParams, depth, levels))
                            throw new InductiveException(InductiveErrorCode.NonUniformOccurrence,
                                "a type being declared occurs in a constructor without being applied to " +
                                "the declaration's parameters and universe parameters");
                    }
                    break;
                case ExprKind.App:
                    ExprId head = new ExprId(n.C);
                    ref readonly Node hn = ref _a[head];
                    if (hn.Tag == ExprKind.Const && mentions.ContainsKey((int)hn.A))
                    {
                        int argCount = 0;
                        for (ExprId cur = e; _a.Kind(cur) == ExprKind.App; cur = _a.AppFn(cur))
                            argCount++;
                        if (argCount <= nParams)
                        {
                            if (!IsUniformOccurrence(e, head, argCount, nParams, depth, levels))
                                throw new InductiveException(InductiveErrorCode.NonUniformOccurrence,
                                    "a type being declared occurs in a constructor without being applied to " +
                                    "the declaration's parameters and universe parameters");
                            continue;
                        }
                    }

                    walk.Push(((ulong)(uint)depth << 32) | n.B);
                    walk.Push(((ulong)(uint)depth << 32) | n.A);
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    walk.Push(((ulong)(uint)(depth + 1) << 32) | n.B);
                    walk.Push(((ulong)(uint)depth << 32) | n.A);
                    break;
                case ExprKind.LetE:
                    walk.Push(((ulong)(uint)(depth + 1) << 32) | n.C);
                    walk.Push(((ulong)(uint)depth << 32) | n.B);
                    walk.Push(((ulong)(uint)depth << 32) | n.A);
                    break;
                case ExprKind.Proj:
                    walk.Push(((ulong)(uint)depth << 32) | n.C);
                    break;
            }
        }

        walk.End();
    }
#else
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
#endif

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
#if DIESIS_V5
        return _lv.IsAlwaysPositive(level);
#else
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
#endif
    }

    /// <summary>
    /// Whether a term is a family member applied to exactly the family's parameters, with no
    /// member of the family occurring inside its indices.
    /// </summary>
    /// <returns>The member's position in the family, or -1.</returns>
#if DIESIS_V5
    private bool ValidSingleApplication(
        ExprId term,
        NameId targetName,
        ExprId memberConstant,
        uint indexCount,
        List<Binder> parameters)
    {
        using Spine args = SpineOf(term);
        ExprId head = args.Head;
        if (_a.Kind(head) != ExprKind.Const
            || _a.ConstName(head) != targetName
            || !_a.SameLeaf(head, memberConstant)
            || args.Count != parameters.Count + indexCount)
            return false;

        for (int i = 0; i < parameters.Count; i++)
            if (args[i] != parameters[i].FVar) return false;

        for (int i = parameters.Count; i < args.Count; i++)
            if (OccursSingle(targetName, args[i])) return false;

        return true;
    }

    private bool CheckSingleFieldPositivity(
        ExprId fieldType,
        NameId targetName,
        ExprId memberConstant,
        uint indexCount,
        List<Binder> parameters)
    {
        // Reduction cannot bring in a type being declared: no constant it unfolds was
        // declared with that name, so a term that does not name it now never will.
        if (!OccursSingle(targetName, fieldType)) return false;
        ExprId cur = WhnfUnlessBinderOrSort(fieldType);
        if (!OccursSingle(targetName, cur)) return false;

        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            Burn();
            ExprId dom = _a.BindingDomain(cur);
            if (OccursSingle(targetName, dom))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "the inductive occurs to the left of an arrow in a constructor argument");

            ExprId fv = PushLocal(dom);
            ExprId opened = Subst.Instantiate1(_a, _a.BindingBody(cur), fv);
            if (!OccursSingle(targetName, opened)) return false;
            cur = WhnfUnlessBinderOrSort(opened);
            if (!OccursSingle(targetName, cur)) return false;
        }

        if (!ValidSingleApplication(cur, targetName, memberConstant, indexCount, parameters))
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "the inductive occurs in a position that is not strictly positive");
        return true;
    }
#else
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
            || !_a.SameLeaf(head, memberConstants[target])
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
#if DIESIS_V5
        // Reduction cannot bring in a type being declared: no constant it unfolds was
        // declared with those names, so a term that does not name them now never will.
        if (!OccursAny(members, fieldType)) return -1;
        ExprId cur = WhnfUnlessBinderOrSort(fieldType);
#else
        ExprId cur = Whnf(fieldType);
#endif
        if (!OccursAny(members, cur)) return -1;

        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            Burn();
            ExprId dom = _a.BindingDomain(cur);
            if (OccursAny(members, dom))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "the inductive occurs to the left of an arrow in a constructor argument");

            ExprId fv = PushLocal(dom);
#if DIESIS_V5
            ExprId opened = Subst.Instantiate1(_a, _a.BindingBody(cur), fv);
            if (!OccursAny(members, opened)) return -1;
            cur = WhnfUnlessBinderOrSort(opened);
#else
            cur = Whnf(Subst.Instantiate1(_a, _a.BindingBody(cur), fv));
#endif
            if (!OccursAny(members, cur)) return -1;
        }

        int target = ValidFamilyApplication(cur, members, memberConstants, memberIndexCounts, parameters);
        if (target < 0)
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "the inductive occurs in a position that is not strictly positive");
        return target;
    }
#endif

    /// <summary>Rebuilds a lambda telescope around a body.</summary>
    private ExprId MkLambda(List<Binder> binders, ExprId body, ClosedDomains? shared = null)
        => CloseTelescope(binders, body, lambda: true, shared);

    // One recursor family shares a leading sequence of binders between
    // its type and its computation rules. Annotations can differ. Reuse
    // a domain only if it and every preceding free variable match.
    private sealed class ClosedDomains(int length)
    {
        public readonly (uint Id, ExprId Domain, ExprId Closed)[] Entries = new (uint, ExprId, ExprId)[length];
        public bool Ready;
    }

    // PushLocal gives each binder a distinct id. The body sees all of them,
    // whereas a domain sees only its predecessors. Abstract each expression
    // once instead of walking the growing telescope for every outer binder.
    private ExprId CloseTelescope(List<Binder> binders, ExprId body, bool lambda, ClosedDomains? shared = null)
    {
        int count = binders.Count;
        if (count == 0) return body;
        Unsafe.SkipInit(out Inline64<uint> idsFrame);
        Span<uint> ids = count <= 64 ? idsFrame[..count] : new uint[count];
        for (int i = 0; i < count; i++) ids[i] = _a.FVarId(binders[i].FVar);

        int agree = 0;
        if (shared is { Ready: true })
        {
            int limit = Math.Min(count, shared.Entries.Length);
            while (agree < limit && shared.Entries[agree].Id == ids[agree]
                && shared.Entries[agree].Domain == binders[agree].Domain)
                agree++;
        }

        body = Subst.Abstract(_a, body, ids);
        for (int i = count - 1; i >= 0; i--)
        {
            Binder b = binders[i];
            ExprId domain = i < agree ? shared!.Entries[i].Closed : Subst.Abstract(_a, b.Domain, ids[..i]);
            if (shared is { Ready: false } && i < shared.Entries.Length)
                shared.Entries[i] = (ids[i], b.Domain, domain);
            body = lambda ? _a.Lam(b.Name, domain, body, b.Info) : _a.Forall(b.Name, domain, body, b.Info);
        }
        if (shared is not null && count >= shared.Entries.Length) shared.Ready = true;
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
        ExprId head = _a.AppHead(e);
        if (_a.Kind(head) != ExprKind.Const) return false;

        RecursorMeta? rec = FindRecursor(_a.ConstName(head));
        if (rec is null) return false;

        using Spine args = SpineOf(e);
        if ((LeanProfile.Renovated && rec.RuleRightHandSides.Length == 0) || args.Count < rec.Arity) return false;

        // As many universe levels as the recursor declares, or no reduction (Lean's
        // inductive_reduce_rec makes the same check).
        if (FindConstant(rec.Name) is not { } recInfo || _a.ConstLevels(head).Length != recInfo.LevelParams.Length)
            return false;

        if (rec.ConstantMinorArity != 0
            && rec.TryConstantMinor(_a, args[rec.MajorPosition - 1], out ExprId bodyResult))
        {
            result = Apply(bodyResult, in args, rec.Arity, args.Count - rec.Arity);
            return true;
        }

        ExprId major = args[rec.MajorPosition];

        // K first, and on the major premise as it stands. For a type such as Eq there is one
        // constructor and it has no fields, so any proof of `a = a` is the reflexivity proof
        // whether or not it is written as one. Deciding that from the type means the proof
        // itself is never normalised, and a proof need not have a normal form.
        if (rec.IsK && TryCanonicalConstructor(rec, major, out ExprId canonical))
            major = canonical;

        major = IsWrittenProof(rec, major) ? HeadBeta(major) : Whnf(major);

        // A numeral is rewritten one constructor deep and used as it is: normalising it
        // again would fold it straight back into a numeral.
        if (TryExpandNatLit(major, out ExprId expandedMajor)) major = expandedMajor;
        else if (TryExpandStrLit(major, out ExprId expandedStr)) major = Whnf(expandedStr);

        // Structure eta on the major premise: a value of a structure type is its own
        // reassembly, so a recursor applied to an opaque `u : Unit` still computes. For a
        // proof only where Lean does it (RecursorMeta.TakesProofsApart).
        else if (!IsConstructorApplication(major)
            && TryEtaExpandStructure(rec, major, out ExprId reassembled))
            major = reassembled;

        using Spine ctorArgs = SpineOf(major);
        ExprId ctorHead = ctorArgs.Head;
        if (_a.Kind(ctorHead) != ExprKind.Const) return false;

        ConstructorMeta? ctor = FindConstructor(_a.ConstName(ctorHead));
        if (ctor is null || ctor.InductiveName != rec.InductiveName) return false;
        if (ctorArgs.Count != ctor.NumParams + ctor.NumFields) return false;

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
            (List<Binder> ys, ExprId body) = OpenTelescope(InferOnly(field));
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
    private bool TryEtaExpandStructure(RecursorMeta rec, ExprId value, out ExprId rebuilt)
    {
        rebuilt = default;
        NameId inductiveName = rec.InductiveName;
        if (!TryEtaStructureConstructor(inductiveName, out NameId ctorName)) return false;

        ConstructorMeta? meta = FindConstructor(ctorName);
        if (meta is null) return false;

        // The value must actually inhabit this structure; the parameters come from its type.
        ExprId type;
        try { type = Whnf(InferOnly(value)); }
        catch (TypeCheckException) { return false; }

        using Spine spine = SpineOf(type);
        ExprId head = spine.Head;
        if (_a.Kind(head) != ExprKind.Const || _a.ConstName(head) != inductiveName) return false;
        if (spine.Count < meta.NumParams) return false;

        // `Exists` has one constructor and no indices, so it is shaped like a structure, but
        // reassembling `h : ∃ x, p x` as `⟨h.1, h.2⟩` would put a witness on the table that no
        // rule allows anyone to extract. A recursor into every sort says that all fields are
        // proofs. Lean takes a proof apart there from 4.37 on, and never before.
        if (!rec.TakesProofsApart && IsProp(type)) return false;

        ExprId result = _a.Const(ctorName, _a.ConstLevels(head));
        for (int i = 0; i < meta.NumParams; i++) result = _a.App(result, spine[i]);
        for (uint i = 0; i < meta.NumFields; i++)
            result = _a.App(result, _a.Proj(inductiveName, i, value));

        rebuilt = result;
        return true;
    }

    private ProofMajor ProofMajorAt(LevelId level)
        => !LeanProfile.ProofMajorsAsWritten || IsNeverZero(level) ? ProofMajor.Never
            : _lv.IsZero(_lv.Normalize(level, _levelStep)) ? ProofMajor.Always
            : ProofMajor.AtSomeUniverses;

    /// <summary>Whether a major premise is a proof that is not reduced to find its constructor.</summary>
    private bool IsWrittenProof(RecursorMeta rec, ExprId major)
    {
        if (rec.WrittenProof != ProofMajor.AtSomeUniverses) return rec.WrittenProof == ProofMajor.Always;
        try { return IsProp(InferOnly(major)); }
        catch (TypeCheckException) { return false; }
    }

    // The value checker evaluates every argument, so it never sees a beta redex or a let at the
    // head of a proof. Contracting them here gives both checkers one answer.
    private ExprId HeadBeta(ExprId e)
    {
        while (true)
        {
            if (_a.Kind(e) == ExprKind.LetE)
            {
                Burn();
                e = Subst.Instantiate1(_a, _a.LetBody(e), _a.LetValue(e));
                continue;
            }
            if (_a.Kind(e) != ExprKind.App || _a.Kind(_a.AppHead(e)) is not (ExprKind.Lam or ExprKind.LetE)) return e;

            using Spine args = SpineOf(e);
            ExprId fn = args.Head;
            int used = 0;
            while (true)
            {
                if (_a.Kind(fn) == ExprKind.LetE) fn = Subst.Instantiate1(_a, _a.LetBody(fn), _a.LetValue(fn));
                else if (used < args.Count && _a.Kind(fn) == ExprKind.Lam)
                    fn = Subst.Instantiate1(_a, _a.BindingBody(fn), args[used++]);
                else break;
                Burn();
            }
            e = Apply(fn, in args, used, args.Count - used);
        }
    }

    private bool IsConstructorApplication(ExprId e)
    {
        ExprId head = _a.AppHead(e);
        return _a.Kind(head) == ExprKind.Const && FindConstructor(_a.ConstName(head)) is not null;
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
        try { majorType = Whnf(InferOnly(major)); }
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
            if (!IsDefEq(InferOnly(ctorApp), majorType)) return false;
        }
        catch (TypeCheckException) { return false; }

        canonical = ctorApp;
        return true;
    }

    /// <summary>Rebuilds a pi telescope around a body, abstracting the free variables back out.</summary>
    private ExprId MkForall(List<Binder> binders, ExprId body, ClosedDomains? shared = null)
        => CloseTelescope(binders, body, lambda: false, shared);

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
#if DIESIS_V5
    {
        TermWalk walk = (_walkA ??= new()).Begin();
        walk.Push(root.Value);
        while (walk.Pending > 0)
        {
            ExprId e = new((uint)walk.Pop());
            if (!walk.Add(e.Value)) continue;

            switch (_a.Kind(e))
            {
                case ExprKind.Const:
                    if (_a.ConstName(e) == name) { walk.End(); return true; }
                    break;
                case ExprKind.App:
                    walk.Push(_a.AppFn(e).Value);
                    walk.Push(_a.AppArg(e).Value);
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    walk.Push(_a.BindingDomain(e).Value);
                    walk.Push(_a.BindingBody(e).Value);
                    break;
                case ExprKind.LetE:
                    walk.Push(_a.LetType(e).Value);
                    walk.Push(_a.LetValue(e).Value);
                    walk.Push(_a.LetBody(e).Value);
                    break;
                case ExprKind.Proj:
                    walk.Push(_a.ProjExpr(e).Value);
                    break;
            }
        }

        walk.End();
        return false;
    }
#else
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
#endif

    // ---- admission -------------------------------------------------------

    /// <summary>The constants admitted while an admission is open, in order.</summary>
    private readonly List<NameId> _admitted = [];
    private int _openAdmissions;

    /// <summary>
    /// Opens an admission: every declaration admitted until it is disposed is withdrawn again
    /// unless <see cref="InductiveAdmission.Commit"/> was called. A declaration cannot be
    /// registered for a later check, nor a quotient constant admitted, while one is open.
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
        if (_runIdle) EndRun();
        _openAdmissions++;
        return new InductiveAdmission(this, _admitted.Count);
    }

    internal void CloseAdmission(int mark, bool committed)
    {
        _openAdmissions--;
        if (!committed) Withdraw(mark);
        if (_openAdmissions == 0) _admitted.Clear();
    }

    /// <summary>Admits one constant while an admission is open, to be withdrawn with it if it is not kept.</summary>
    private void Admit(ConstantInfo info)
    {
        _env.Add(info);
        _admitted.Add(info.Name);
        InvalidateEnvironmentCaches();
    }

    /// <summary>
    /// Admits a constant that is not part of an inductive declaration. While an admission is
    /// open it is withdrawn with the rest if the admission is not committed.
    /// </summary>
    /// <remarks>
    /// It was checked against an environment that held what the open admission had admitted,
    /// and may name it. Left behind by a withdrawal it would go on being read as checked,
    /// while the names it uses are free to be declared again as something else.
    /// </remarks>
    private void AdmitOrdinary(ConstantInfo info)
    {
        if (_openAdmissions != 0)
        {
            Admit(info);
            return;
        }

        _env.Add(info);
        InvalidateEnvironmentCaches();
    }

    /// <summary>Withdraws every constant admitted since <paramref name="mark"/>, with what is kept about it.</summary>
    private void Withdraw(int mark)
    {
        for (int i = _admitted.Count - 1; i >= mark; i--)
        {
            NameId name = _admitted[i];
            uint u = (uint)name.Value;
            uint page = u >> MetaPageShift;
            int slot = (int)(u & MetaPageMask);
            _env.Withdraw(name);
            _ctorMeta.Remove(name.Value);
            if (page < (uint)_ctorPages.Length && _ctorPages[page] is { } cp) cp[slot] = null;
            _recMeta.Remove(name.Value);
            if (page < (uint)_recPages.Length && _recPages[page] is { } rp) rp[slot] = null;
            _inductives.Remove(name.Value);
            _structures.Remove(name.Value);
            if (page < (uint)_structPages.Length && _structPages[page] is { } sp) sp[slot] = default;
            ForgetBuiltin(name);
        }

        _admitted.RemoveRange(mark, _admitted.Count - mark);

        // The walk for what an admission reads skips a term it has been over, on the ground
        // that every registered constant under it was scheduled then. A name withdrawn here
        // can be registered again, under a term walked while it was something else.
        if (_coneWalked is not null) Array.Clear(_coneWalked);

        // Every memo may hold an answer that relied on a withdrawn constant, the ones kept from
        // one declaration to the next included: they rest on the environment only growing, and
        // here it shrinks.
        InvalidateEnvironmentCaches();
        EmptyCache(ref _inferCache);
        EmptyCache(ref _inferOnlyCache);
        EmptyCache(ref _constLevelCache);
        EmptyCache(ref _scratchConstTypes);
        EmptySet(ref _verifiedTerms);
        EmptyCache(ref _constTypeHits);
        EmptyCache(ref _unfoldHits);
        EmptySet(ref _projSeenOnce);
        _proofArgumentMasks.Clear();
#if DIESIS_V5
        _lastRuleRec = null;
#endif
        _valueChecker?.InvalidateEnvironmentCaches();
#if DIESIS_V5
        _directChecker?.InvalidateEnvironmentCaches();
#endif
        DropKeptCaches();
    }

    // V5 assigns zero to opaque family members. This also keeps them
    // from raising the inferred height of definitions that refer to them.
#if DIESIS_V5
    private static uint FamilyHeight(ExprId _) => 0;
#else
    private uint FamilyHeight(ExprId type) => _env.HeightOf(_a, type);
#endif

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
    /// <param name="stated">
    /// For a family of one type, the recursor the caller will compare with the derived one. It
    /// saves making terms that are already in the arena and has no part in what is derived.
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
        Func<int, NameId>? auxiliaryRecursorName = null,
        StatedRecursor? stated = null)
    {
        ArgumentNullException.ThrowIfNull(members);
        ArgumentNullException.ThrowIfNull(recursorNames);
        if (members.Length == 0 || members.Length != recursorNames.Length)
            throw new ArgumentException("a family needs one recursor name per member");

        // Check the original telescopes before a nested occurrence can be abstracted
        // away. Loose indices are invalid on both lines (explicit in Lean since 4.37).
        foreach (InductiveDecl member in members)
        {
            if (_a.LooseBVars(member.Type) != 0)
                throw new TypeCheckException("Loose bound variable in an inductive type.");
            foreach (ConstructorDecl ctor in member.Ctors)
                if (_a.LooseBVars(ctor.Type) != 0)
                    throw new TypeCheckException("Loose bound variable in a constructor type.");
        }

        // All or nothing: a declaration that fails any check leaves no constant behind.
        _classicDepth++;
        try
        {
            using InductiveAdmission admission = OpenAdmission();
            int firstAdmitted = _admitted.Count;
#if DIESIS_V5
            RecursorMeta[] result = members.Length == 1 && !HasNestedOccurrenceSingle(members[0])
                ? [AddInductiveSingle(members[0], recursorNames[0], stated)]
#else
            RecursorMeta[] result = members.Length == 1 && !HasNestedOccurrence(members[0])
                ? [AddInductiveSingle(members[0], recursorNames[0])]
#endif
                : AddInductiveFamilyCore(members, recursorNames, auxiliaryRecursorName);

            // A reserved name is admitted only as the built-in it is reserved for.
            Builtin? builtin = _reservedNames.Count == 0 ? null : CheckReservedFamily(members, firstAdmitted);
            admission.Commit();
            if (builtin is { } admitted) MarkValidated(admitted);
            return result;
        }
        finally { _classicDepth--; }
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
            RefuseFreeVariables(member.Type, null);
            CheckLevelParamsDeclared(levelParams, member.Type);
            foreach (ConstructorDecl ctorDecl in member.Ctors)
            {
                RefuseFreeVariables(ctorDecl.Type, null);
                CheckLevelParamsDeclared(levelParams, ctorDecl.Type);
            }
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
#if DIESIS_V5
        CheckUniformOccurrences(members, nParams, indLevels, declared);
#else
        CheckUniformOccurrences(members, nParams, indLevels);
#endif

        // One parameter telescope for the whole family, taken from the first member as
        // written. Every other type must begin with the same parameters up to definitional
        // equality and weak head normal form, and every constructor with the same parameters
        // as written.
#if DIESIS_V5
        var memberTypes = new ExprId[members.Length];
        for (int i = 0; i < members.Length; i++) memberTypes[i] = members[i].Type;
        bool memberTypesChecked = ValueKernelChecksTypes(memberTypes, levelParams);
        if (!memberTypesChecked)
#endif
            EnsureSort(members[0].Type);
        (List<Binder> sharedParams, ExprId afterParams) = OpenFirstTypeParameters(members[0].Type, nParams);

        var context = new FamilyContext(declared, sharedParams);
        List<FamilyMember> family = context.Members;
        for (int i = 0; i < members.Length; i++)
        {
            InductiveDecl member = members[i];
            if (i > 0)
            {
#if DIESIS_V5
                if (!memberTypesChecked)
#endif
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
                member.Type, null, ReducibilityKind.Opaque, FamilyHeight(member.Type)));

#if DIESIS_V5
        var ctorTypes = new List<ExprId>();
        foreach (InductiveDecl member in members)
            foreach (ConstructorDecl ctor in member.Ctors) ctorTypes.Add(ctor.Type);
        bool ctorTypesChecked = ValueKernelChecksTypes(System.Runtime.InteropServices.CollectionsMarshal.AsSpan(ctorTypes), levelParams);
#endif
        for (int i = 0; i < members.Length; i++)
        {
            foreach (ConstructorDecl ctor in members[i].Ctors)
            {
#if DIESIS_V5
                if (!ctorTypesChecked)
#endif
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
        LevelId familyLevel = _lv.Normalize(family[0].Level, _levelStep);
        for (int i = 1; i < family.Count; i++)
            if (!_lv.Equiv(family[i].Level, familyLevel, _levelStep))
                throw new InductiveException(InductiveErrorCode.BadElimination,
                    "the members of a family, including the inductives it is nested in, must live in one universe");
        InductiveFeatures? flags = members[0].Features;
        foreach (InductiveDecl member in members)
            if (member.Features?.Impredicative != flags?.Impredicative || member.Features?.LargeElim != flags?.LargeElim)
                throw new InductiveException(InductiveErrorCode.MalformedRecord, "inconsistent mutual inductive flags");
        bool familyIsProp = flags?.Impredicative ?? _lv.IsZero(familyLevel);

        // Check every constructor, the auxiliary members' included. A container that is not
        // positive in its parameter is caught here, on the constructor that makes it so.
        var constructors = new List<FamilyConstructorState>();
        var pendingConstructors = new List<(ConstantInfo Info, ConstructorMeta Meta)>();
        bool familyIsRecursive = false;
        for (int owner = 0; owner < family.Count; owner++)
        {
            FamilyMember member = family[owner];
            // An auxiliary member takes impredicativity and elimination from the enclosing
            // family, and K from its container, which no family of several types may have. It
            // has neither projections nor eta (lean4#17366): those belong to the container,
            // whose own declaration was checked for them.
            if (member.IsAuxiliary && flags is not null
                && _inductives[member.InductiveName.Value].Features is { K: true })
                throw new InductiveException(InductiveErrorCode.MalformedRecord, "invalid nested inductive flags");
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
                        if (!_lv.Leq(fieldLevel, member.Level, _levelStep))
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
                            ctor.DeclaredType, null, ReducibilityKind.Opaque, FamilyHeight(ctor.DeclaredType)),
                        new ConstructorMeta(ctor.Name, member.InductiveName, (uint)cidx, (uint)nParams,
                            (uint)fields.Count)));
            }
        }

        if (auxiliaryCount > 0) CheckOpaqueOccurrences(context, levelParams);

        // As in Lean, no constructor exists until every constructor has been checked, so a
        // constructor type cannot mention one.
        foreach ((ConstantInfo info, ConstructorMeta meta) in pendingConstructors)
        {
            Admit(info);
            SetCtorMeta(info.Name, meta);
        }

        // A family of more than one type eliminates into every universe only when it is
        // certainly not a proposition: subsingleton elimination is never granted to several
        // types at once, and an auxiliary member counts as one.
        foreach (InductiveDecl member in members)
            ValidateFeatures(member, familyLevel, familyIsRecursive, true, false);
        bool largeElim = flags?.LargeElim ?? IsNeverZero(family[0].Level);
        NameId motiveUniverse = largeElim ? MotiveUniverseName() : NameId.None;
        LevelId motiveLevel = largeElim ? _lv.Param(motiveUniverse) : LevelArena.Zero;
        NameId[] recLevels = largeElim ? RecursorLevels(motiveUniverse, levelParams) : levelParams;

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
#if DIESIS_V5
        var sharedPrefix = new ClosedDomains(rulePrefix.Count);
#else
        ClosedDomains? sharedPrefix = null;
#endif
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
                RuleRightHandSide(rulePrefix, minors[i].FVar, constructor.Fields, hypotheses, sharedPrefix));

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
            ExprId recType = MkForall(InferImplicit(telescope), recResult, sharedPrefix);
#if DIESIS_V5
            if (IsReservedName(allRecursorNames[i]) || Array.Exists(members, m => IsReservedName(m.Name))
                || !ValueKernelChecksTypes([recType], recLevels))
#endif
                EnsureSort(recType);

            if (!member.IsAuxiliary)
            {
                InductiveDecl decl = members[i];
                if (decl.Features?.Projections ?? (decl.Ctors.Length == 1 && decl.NumIndices == 0))
                    RegisterStructure(decl.Name, decl.Ctors[0].Name, supportsEta: decl.Features?.Eta ?? !familyIsRecursive);

                var memberNames = new NameId[members.Length];
                for (int m = 0; m < members.Length; m++) memberNames[m] = members[m].Name;
                _inductives[decl.Name.Value] = new InductiveMeta(decl.Name, levelParams, decl.NumParams,
                    decl.NumIndices, memberNames, [.. ownNames[i]], (uint)auxiliaryCount, decl.Features);
            }

            var rec = new RecursorMeta(allRecursorNames[i], member.InductiveName, (uint)nParams,
                (uint)member.Indices.Count, (uint)family.Count, (uint)constructors.Count,
                [.. ownNames[i]], [.. ownFieldCounts[i]], [.. ownRecursive[i]], isK: false,
                majorTypeParameterCount: member.TypeParameterCount)
            {
                MutualCases = cases[i],
                WrittenProof = ProofMajorAt(familyLevel),
                RuleRightHandSides = flags is { LargeElim: false } ? [] : [.. ownRules[i]],
            };
            Admit(new ConstantInfo(ConstantKind.Recursor, allRecursorNames[i], recLevels,
                recType, null, ReducibilityKind.Opaque, FamilyHeight(recType)));
            SetRecMeta(allRecursorNames[i], rec);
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

#if DIESIS_V5
    /// <summary>
    /// Queues a child whose answer needs a walk, and answers a leaf at once. A parent only
    /// takes the "or" of its children's answers, so the order they are given in is free.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private void VisitForMention(uint child, uint targetRaw, TermWalk memo)
    {
        if (child < _mentionFloor)
        {
            memo.PushBit(false);
            return;
        }
        ref readonly Node n = ref _a[new ExprId(child)];
        switch (n.Tag)
        {
            case ExprKind.App:
            case ExprKind.Lam:
            case ExprKind.ForallE:
            case ExprKind.LetE:
            case ExprKind.Proj:
                memo.Push(child);
                break;
            default:
                memo.PushBit(n.Tag == ExprKind.Const && n.A == targetRaw);
                break;
        }
    }

    /// <summary>
    /// Single-pass bottom-up check for nested occurrences of a single declared type,
    /// populating the shared mention memo for every compound subterm visited.
    /// </summary>
    private bool HasNestedOccurrenceSingle(InductiveDecl decl)
    {
        _mentionSet = null;
        _mentionSingle = decl.Name;
        _mentionFloor = _a.MentionFloor(decl.Name);
        _mentionCount = 1;
        _mentionEpoch = _a.Epoch;
        _fieldMemo?.End();
        TermWalk memo = (_fieldMemo ??= new()).Begin();

        uint targetRaw = (uint)decl.Name.Value;
        const ulong Expanded = 1UL << 63;

        foreach (ConstructorDecl ctor in decl.Ctors)
        {
            memo.Push(ctor.Type.Value);
            while (memo.Pending > 0)
            {
                ulong key = memo.Pop();
                bool expanded = (key & Expanded) != 0;
                ExprId e = new((uint)key);
                ref readonly Node n = ref _a[e];
                if (!expanded)
                {
                    switch (n.Tag)
                    {
                        case ExprKind.Const:
                            memo.PushBit(n.A == targetRaw);
                            break;
                        case ExprKind.App:
                        case ExprKind.Lam:
                        case ExprKind.ForallE:
                            if (memo.TryGet(e.Value, out bool known2)) memo.PushBit(known2);
                            else
                            {
                                memo.Push(e.Value | Expanded);
                                VisitForMention(n.B, targetRaw, memo);
                                VisitForMention(n.A, targetRaw, memo);
                            }
                            break;
                        case ExprKind.LetE:
                            if (memo.TryGet(e.Value, out bool known3)) memo.PushBit(known3);
                            else
                            {
                                memo.Push(e.Value | Expanded);
                                memo.Push(n.C);
                                memo.Push(n.B);
                                memo.Push(n.A);
                            }
                            break;
                        case ExprKind.Proj:
                            if (memo.TryGet(e.Value, out bool known1)) memo.PushBit(known1);
                            else
                            {
                                memo.Push(e.Value | Expanded);
                                memo.Push(n.C);
                            }
                            break;
                        default:
                            memo.PushBit(false);
                            break;
                    }
                    continue;
                }

                bool res;
                switch (n.Tag)
                {
                    case ExprKind.App:
                    {
                        bool b = memo.PopBit();
                        bool a = memo.PopBit();
                        res = a | b;
                        memo.Set(e.Value, res);
                        memo.PushBit(res);
                        if (res)
                        {
                            ExprId head = new ExprId(n.C);
                            ref readonly Node hn = ref _a[head];
                            if (hn.Tag == ExprKind.Const
                                && hn.A != targetRaw
                                && _inductives.TryGetValue((int)hn.A, out InductiveMeta? meta)
                                && meta.NumParams > 0
                                && _a.ConstLevels(head).Length == meta.LevelParams.Length)
                            {
                                int argCount = 0;
                                for (ExprId cur = e; _a.Kind(cur) == ExprKind.App; cur = _a.AppFn(cur))
                                    argCount++;
                                if (argCount >= meta.NumParams)
                                {
                                    ExprId cur = e;
                                    for (int skip = argCount - (int)meta.NumParams; skip > 0; skip--)
                                        cur = _a.AppFn(cur);
                                    for (int i = 0; i < meta.NumParams; i++)
                                    {
                                        if (MentionsKnownSingle(targetRaw, _a.AppArg(cur), memo))
                                        {
                                            _mentionEpoch = -1;
                                            memo.ClearStacks();
                                            return true;
                                        }
                                        cur = _a.AppFn(cur);
                                    }
                                }
                            }
                        }
                        break;
                    }
                    case ExprKind.Lam:
                    case ExprKind.ForallE:
                    {
                        bool b = memo.PopBit();
                        bool a = memo.PopBit();
                        res = a | b;
                        memo.Set(e.Value, res);
                        memo.PushBit(res);
                        break;
                    }
                    case ExprKind.LetE:
                    {
                        bool c = memo.PopBit();
                        bool b = memo.PopBit();
                        bool a = memo.PopBit();
                        res = a | b | c;
                        memo.Set(e.Value, res);
                        memo.PushBit(res);
                        break;
                    }
                    default:
                    {
                        res = memo.PopBit();
                        memo.Set(e.Value, res);
                        memo.PushBit(res);
                        break;
                    }
                }
            }
            memo.PopBit();
        }

        return false;
    }

    private bool MentionsKnownSingle(uint targetRaw, ExprId e, TermWalk memo)
    {
        // The search did not visit a term this old, because it cannot mention the type.
        if (e.Value < _mentionFloor) return false;
        ref readonly Node n = ref _a[e];
        return n.Tag switch
        {
            ExprKind.Const => n.A == targetRaw,
            ExprKind.App or ExprKind.Lam or ExprKind.ForallE or ExprKind.LetE or ExprKind.Proj => Known(memo, e),
            _ => false,
        };
    }

    private bool MentionsSingle(uint targetRaw, ExprId root, TermWalk memo)
    {
        ref readonly Node rn = ref _a[root];
        switch (rn.Tag)
        {
            case ExprKind.Const:
                return rn.A == targetRaw;
            case ExprKind.App:
            case ExprKind.Lam:
            case ExprKind.ForallE:
            case ExprKind.LetE:
            case ExprKind.Proj:
                if (memo.TryGet(root.Value, out bool known)) return known;
                break;
            default:
                return false;
        }

        const ulong Expanded = 1UL << 63;
        memo.Push(root.Value);
        while (memo.Pending > 0)
        {
            ulong key = memo.Pop();
            bool expanded = (key & Expanded) != 0;
            ExprId e = new((uint)key);
            ref readonly Node n = ref _a[e];
            if (!expanded)
            {
                switch (n.Tag)
                {
                    case ExprKind.Const:
                        memo.PushBit(n.A == targetRaw);
                        break;
                    case ExprKind.App:
                    case ExprKind.Lam:
                    case ExprKind.ForallE:
                        if (memo.TryGet(e.Value, out bool known2)) memo.PushBit(known2);
                        else
                        {
                            memo.Push(e.Value | Expanded);
                            VisitForMention(n.B, targetRaw, memo);
                            VisitForMention(n.A, targetRaw, memo);
                        }
                        break;
                    case ExprKind.LetE:
                        if (memo.TryGet(e.Value, out bool known3)) memo.PushBit(known3);
                        else
                        {
                            memo.Push(e.Value | Expanded);
                            memo.Push(n.C);
                            memo.Push(n.B);
                            memo.Push(n.A);
                        }
                        break;
                    case ExprKind.Proj:
                        if (memo.TryGet(e.Value, out bool known1)) memo.PushBit(known1);
                        else
                        {
                            memo.Push(e.Value | Expanded);
                            memo.Push(n.C);
                        }
                        break;
                    default:
                        memo.PushBit(false);
                        break;
                }
                continue;
            }

            bool res;
            switch (n.Tag)
            {
                case ExprKind.App:
                case ExprKind.Lam:
                case ExprKind.ForallE:
                {
                    bool b = memo.PopBit();
                    bool a = memo.PopBit();
                    res = a | b;
                    break;
                }
                case ExprKind.LetE:
                {
                    bool c = memo.PopBit();
                    bool b = memo.PopBit();
                    bool a = memo.PopBit();
                    res = a | b | c;
                    break;
                }
                default:
                    res = memo.PopBit();
                    break;
            }
            memo.Set(e.Value, res);
            memo.PushBit(res);
        }

        return memo.PopBit();
    }

    /// <summary>
    /// What <see cref="OccursAny"/> answers, remembered for every compound subterm it visits.
    /// </summary>
    private bool MentionsAny(Dictionary<int, int> members, ExprId root, TermWalk memo)
    {
        ref readonly Node rn = ref _a[root];
        switch (rn.Tag)
        {
            case ExprKind.Const:
                return members.ContainsKey((int)rn.A);
            case ExprKind.App:
            case ExprKind.Lam:
            case ExprKind.ForallE:
            case ExprKind.LetE:
            case ExprKind.Proj:
                if (memo.TryGet(root.Value, out bool known)) return known;
                break;
            default:
                return false;
        }

        const ulong Expanded = 1UL << 63;
        memo.Push(root.Value);
        while (memo.Pending > 0)
        {
            ulong key = memo.Pop();
            bool expanded = (key & Expanded) != 0;
            ExprId e = new((uint)key);
            ref readonly Node n = ref _a[e];
            if (!expanded)
            {
                switch (n.Tag)
                {
                    case ExprKind.Const:
                        memo.PushBit(members.ContainsKey((int)n.A));
                        break;
                    case ExprKind.App:
                    case ExprKind.Lam:
                    case ExprKind.ForallE:
                        if (memo.TryGet(e.Value, out bool known2)) memo.PushBit(known2);
                        else
                        {
                            memo.Push(e.Value | Expanded);
                            memo.Push(n.B);
                            memo.Push(n.A);
                        }
                        break;
                    case ExprKind.LetE:
                        if (memo.TryGet(e.Value, out bool known3)) memo.PushBit(known3);
                        else
                        {
                            memo.Push(e.Value | Expanded);
                            memo.Push(n.C);
                            memo.Push(n.B);
                            memo.Push(n.A);
                        }
                        break;
                    case ExprKind.Proj:
                        if (memo.TryGet(e.Value, out bool known1)) memo.PushBit(known1);
                        else
                        {
                            memo.Push(e.Value | Expanded);
                            memo.Push(n.C);
                        }
                        break;
                    default:
                        memo.PushBit(false);
                        break;
                }
                continue;
            }

            bool res;
            switch (n.Tag)
            {
                case ExprKind.App:
                case ExprKind.Lam:
                case ExprKind.ForallE:
                {
                    bool b = memo.PopBit();
                    bool a = memo.PopBit();
                    res = a | b;
                    break;
                }
                case ExprKind.LetE:
                {
                    bool c = memo.PopBit();
                    bool b = memo.PopBit();
                    bool a = memo.PopBit();
                    res = a | b | c;
                    break;
                }
                default:
                    res = memo.PopBit();
                    break;
            }
            memo.Set(e.Value, res);
            memo.PushBit(res);
        }

        return memo.PopBit();
    }

    /// <summary>The answer already remembered for a compound subterm that was visited.</summary>
    private static bool Known(TermWalk memo, ExprId e)
    {
        if (!memo.TryGet(e.Value, out bool bit)) throw new InvalidOperationException("A subterm was left unvisited.");
        return bit;
    }
#else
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
#endif

#if DIESIS_V5
    /// <summary>Pushes a term's children so that they are visited left to right.</summary>
    private void PushChildren(TermWalk walk, ExprId e)
    {
        switch (_a.Kind(e))
        {
            case ExprKind.App:
                walk.Push(_a.AppArg(e).Value);
                walk.Push(_a.AppFn(e).Value);
                break;
            case ExprKind.Lam:
            case ExprKind.ForallE:
                walk.Push(_a.BindingBody(e).Value);
                walk.Push(_a.BindingDomain(e).Value);
                break;
            case ExprKind.LetE:
                walk.Push(_a.LetBody(e).Value);
                walk.Push(_a.LetValue(e).Value);
                walk.Push(_a.LetType(e).Value);
                break;
            case ExprKind.Proj:
                walk.Push(_a.ProjExpr(e).Value);
                break;
        }
    }

    // The storage of the walks over a term that these checks make, taken again by each walk. A
    // walk that runs inside another takes a different one: the leaf scans use A and the walks
    // that call them B. The mention memo of OccursAny has its own.
    private TermWalk? _walkA, _walkB;
#endif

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
#if DIESIS_V5
    {
        TermWalk walk = (_walkB ??= new()).Begin();
        walk.Push(root.Value);

        while (walk.Pending > 0)
        {
            Burn();
            ExprId e = new((uint)walk.Pop());
            if (!walk.Add(e.Value)) continue;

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
                if (!TryFindAuxiliary(context, key, out _))
                    AddAuxiliaryMembers(context, container, in args);
                continue;
            }

            PushChildren(walk, e);
        }

        walk.End();
    }
#else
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
                if (!TryFindAuxiliary(context, key, out _))
                    AddAuxiliaryMembers(context, container, in args);
                continue;
            }

            PushChildren(stack, e);
        }
    }
#endif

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
            // The auxiliary type former must be well formed *before* any
            // member of the new block is in scope. Substituting T for A in
            // Fam (A : Type) : A → Type would make the index range over T.
            if (OccursAny(context.Declared, type))
                throw new InductiveException(InductiveErrorCode.BadTelescope,
                    "a nested auxiliary type depends on a member of the family being declared");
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
            if (!_a.SameLeaf(head, member.Head) || args.Count != typeParameters + member.Indices.Count) return -1;
            for (int i = 0; i < typeParameters; i++)
                if (args[i] != context.Parameters[i].FVar) return -1;
        }
        else
        {
            if (!_inductives.TryGetValue(name.Value, out InductiveMeta? container)
                || args.Count != container.NumParams + container.NumIndices)
                return -1;
            typeParameters = (int)container.NumParams;
            if (!TryFindAuxiliary(context, Apply(head, in args, 0, typeParameters), out target))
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
#if DIESIS_V5
        if (!OccursAny(context.Declared, fieldType)) return -1;
        ExprId cur = WhnfUnlessBinderOrSort(fieldType);
#else
        ExprId cur = Whnf(fieldType);
#endif
        if (!OccursAny(context.Declared, cur)) return -1;

        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            Burn();
            ExprId dom = _a.BindingDomain(cur);
            if (OccursAny(context.Declared, dom))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "the inductive occurs to the left of an arrow in a constructor argument");

            ExprId fv = PushLocal(dom);
#if DIESIS_V5
            ExprId opened = Subst.Instantiate1(_a, _a.BindingBody(cur), fv);
            if (!OccursAny(context.Declared, opened)) return -1;
            cur = WhnfUnlessBinderOrSort(opened);
#else
            cur = Whnf(Subst.Instantiate1(_a, _a.BindingBody(cur), fv));
#endif
            if (!OccursAny(context.Declared, cur)) return -1;
        }

        int target = FamilyApplication(context, cur);
        if (target < 0)
            throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                "the inductive occurs in a position that is not strictly positive");
        return target;
    }

    /// <summary>
    /// Checks every constructor of a nested family once more with each nested occurrence
    /// <c>J As</c> replaced by a type nothing is known about.
    /// </summary>
    /// <remarks>
    /// Lean replaces the occurrences by auxiliary types (<c>elim_nested_inductive_fn</c>) and
    /// only then checks the constructors, those of the auxiliary types included. So a field of
    /// type <c>J As</c> has no projection, and no function that takes a <c>J As</c> applies to
    /// it. An occurrence is found in the term as written: one that appears only by reduction
    /// is not a member of the family, even where the same <c>J As</c> is written elsewhere.
    /// A local variable stands for each auxiliary type, so nothing enters the environment.
    /// </remarks>
    private void CheckOpaqueOccurrences(FamilyContext context, NameId[] levelParams)
    {
        List<FamilyMember> family = context.Members;
        int declared = context.Declared.Count;
        var standIns = new List<Binder>(family.Count - declared);
        for (int i = declared; i < family.Count; i++)
        {
            ExprId type = MkForall(family[i].Indices, _a.Sort(family[i].Level));
            standIns.Add(new Binder(PushLocal(type), type, family[i].InductiveName, BinderInfo.Default));
        }

        var replaced = new Dictionary<uint, ExprId>();
        var bodies = new List<(int Owner, ExprId Body)>();
        var types = new List<ExprId>();
        List<Binder> prefix = [.. context.Parameters, .. standIns];
        for (int owner = 0; owner < family.Count; owner++)
        {
            foreach (FamilyConstructor ctor in family[owner].Constructors)
            {
                ExprId body = ReplaceOccurrences(context, standIns, ctor.Body, replaced);
                bodies.Add((owner, body));
                // One without an occurrence was checked as it stands.
                if (body != ctor.Body) types.Add(MkForall(prefix, body));
            }
        }

#if DIESIS_V5
        if (!ValueKernelChecksTypes(System.Runtime.InteropServices.CollectionsMarshal.AsSpan(types), levelParams))
#endif
            foreach (ExprId type in types) EnsureSort(type);

        foreach ((int owner, ExprId body) in bodies)
        {
            (List<Binder> fields, ExprId conclusion) = OpenManifestTelescope(body);
            foreach (Binder field in fields) CheckOpaqueFieldPositivity(context, standIns, field.Domain);
            if (OpaqueApplication(context, standIns, conclusion) != owner)
                throw new InductiveException(InductiveErrorCode.BadConclusion,
                    "a constructor of a nested family must conclude in the member it belongs to, as written");
        }
    }

    /// <summary>The term with the variable of its auxiliary member for each occurrence, outermost first.</summary>
    /// <remarks>As in Lean, the parameters go with the occurrence and its indices are left as they are.</remarks>
    private ExprId ReplaceOccurrences(
        FamilyContext context, List<Binder> standIns, ExprId root, Dictionary<uint, ExprId> replaced)
    {
        var stack = new Stack<ExprId>();
        stack.Push(root);
        while (stack.Count > 0)
        {
            ExprId e = stack.Peek();
            if (replaced.ContainsKey(e.Value))
            {
                stack.Pop();
                continue;
            }

            Burn();
            ExprKind kind = _a.Kind(e);
            if (kind == ExprKind.App && IsNestedOccurrence(context.Declared, e, out InductiveMeta? container))
            {
                using Spine args = SpineOf(e);
                int np = (int)container!.NumParams;
                if (!TryFindAuxiliary(context, Apply(args.Head, in args, 0, np), out int target))
                    throw new InvalidOperationException("A nested occurrence was not registered.");
                replaced.Add(e.Value,
                    Apply(standIns[target - context.Declared.Count].FVar, in args, np, args.Count - np));
                continue;
            }

            int waiting = stack.Count;
            ExprId Child(ExprId child)
            {
                if (replaced.TryGetValue(child.Value, out ExprId done)) return done;
                stack.Push(child);
                return child;
            }

            ExprId result = e;
            switch (kind)
            {
                case ExprKind.App:
                {
                    ExprId f = Child(_a.AppFn(e)), x = Child(_a.AppArg(e));
                    if (stack.Count == waiting && (f != _a.AppFn(e) || x != _a.AppArg(e))) result = _a.App(f, x);
                    break;
                }
                case ExprKind.Lam:
                case ExprKind.ForallE:
                {
                    ExprId d = Child(_a.BindingDomain(e)), b = Child(_a.BindingBody(e));
                    if (stack.Count == waiting && (d != _a.BindingDomain(e) || b != _a.BindingBody(e)))
                        result = kind == ExprKind.Lam
                            ? _a.Lam(_a.BinderName(e), d, b, _a.Binder(e))
                            : _a.Forall(_a.BinderName(e), d, b, _a.Binder(e));
                    break;
                }
                case ExprKind.LetE:
                {
                    ExprId t = Child(_a.LetType(e)), v = Child(_a.LetValue(e)), b = Child(_a.LetBody(e));
                    if (stack.Count == waiting && (t != _a.LetType(e) || v != _a.LetValue(e) || b != _a.LetBody(e)))
                        result = _a.Let(_a.BinderName(e), t, v, b);
                    break;
                }
                case ExprKind.Proj:
                {
                    ExprId x = Child(_a.ProjExpr(e));
                    if (stack.Count == waiting && x != _a.ProjExpr(e))
                        result = _a.Proj(_a.ProjStruct(e), _a.ProjIndex(e), x);
                    break;
                }
            }

            if (stack.Count == waiting) replaced.Add(e.Value, result);
        }

        return replaced[root.Value];
    }

    /// <summary>Whether a term with its occurrences replaced mentions any member of the family.</summary>
    private bool MentionsMember(FamilyContext context, List<Binder> standIns, ExprId root)
    {
        if (OccursAny(context.Declared, root)) return true;
        // The variables were made one after the other.
        uint first = _a.FVarId(standIns[0].FVar);
        var seen = new HashSet<uint>();
        var stack = new Stack<ExprId>();
        stack.Push(root);
        while (stack.Count > 0)
        {
            ExprId e = stack.Pop();
            if (!_a.HasFVar(e) || !seen.Add(e.Value)) continue;
            if (_a.Kind(e) == ExprKind.FVar)
            {
                if (_a.FVarId(e) - first < (uint)standIns.Count) return true;
                continue;
            }

            Burn();
            PushChildren(stack, e);
        }

        return false;
    }

    /// <summary><see cref="FamilyApplication"/> for a term with its occurrences replaced.</summary>
    private int OpaqueApplication(FamilyContext context, List<Binder> standIns, ExprId term)
    {
        using Spine args = SpineOf(term);
        ExprId head = args.Head;
        int target, parameters = 0;
        if (_a.Kind(head) == ExprKind.FVar)
        {
            uint standIn = _a.FVarId(head) - _a.FVarId(standIns[0].FVar);
            if (standIn >= (uint)standIns.Count) return -1;
            target = context.Declared.Count + (int)standIn;
        }
        else
        {
            if (_a.Kind(head) != ExprKind.Const
                || !context.Declared.TryGetValue(_a.ConstName(head).Value, out target)
                || !_a.SameLeaf(head, context.Members[target].Head))
                return -1;
            parameters = context.Parameters.Count;
        }

        if (args.Count != parameters + context.Members[target].Indices.Count) return -1;
        for (int i = 0; i < parameters; i++)
            if (args[i] != context.Parameters[i].FVar) return -1;
        for (int i = parameters; i < args.Count; i++)
            if (MentionsMember(context, standIns, args[i])) return -1;
        return target;
    }

    /// <summary><see cref="CheckFamilyFieldPositivity"/> for a field with its occurrences replaced.</summary>
    private void CheckOpaqueFieldPositivity(FamilyContext context, List<Binder> standIns, ExprId fieldType)
    {
        ExprId cur = fieldType;
        while (MentionsMember(context, standIns, cur))
        {
            Burn();
            cur = Whnf(cur);
            if (!MentionsMember(context, standIns, cur)) return;
            if (_a.Kind(cur) != ExprKind.ForallE)
            {
                if (OpaqueApplication(context, standIns, cur) < 0)
                    throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                        "the inductive occurs in a position that is not strictly positive, or in one that " +
                        "is not an occurrence in another inductive as written");
                return;
            }

            ExprId dom = _a.BindingDomain(cur);
            if (MentionsMember(context, standIns, dom))
                throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                    "the inductive occurs to the left of an arrow in a constructor argument");
            cur = Subst.Instantiate1(_a, _a.BindingBody(cur), PushLocal(dom));
        }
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

#if DIESIS_V5
    /// <summary>
    /// Whether the value kernel found each closed term to be a type, drawing on this
    /// declaration's steps. On false the caller makes its own checks, which then decide.
    /// </summary>
    private bool ValueKernelChecksTypes(ReadOnlySpan<ExprId> types, NameId[] levelParams, LevelId[]?[]? binderLevels = null)
    {
        // A finite traversal budget spans all phases of admission. Keep
        // its single counter in the term checker throughout the declaration.
        if (!UseValueChecker || _isFork || !RollbackScratchPerDeclaration
            || MaxTraverseStepsPerDeclaration != NoLimit) return false;
        foreach (ExprId type in types)
            if (_a.HasFVar(type) || _a.LooseBVars(type) != 0) return false;

        ValueChecker vc = GetValueChecker();
        long prevFuel = vc.FuelBurned;
        long prevPi = vc.ProofIrrelevanceChecks;
        long prevShc = vc.SameHeadArgumentChecks;
        long prevShe = vc.SameHeadArgumentsEqual;
        long prevSha = vc.SameHeadArgumentsAbandoned;
        long prevPnc = vc.ProofArgumentsNotCompared;
        ValueCheckerDirectCalls++;
        _threadValueCheckerOps++;
        try
        {
            vc.CheckClosedTypes(types, binderLevels, levelParams,
                order: _env.NextOrder,
                builtinsMask: BuiltinsMaskAsOf(int.MaxValue),
                checkState: _checkState,
                readableState: _readableState,
                cancellation: _cancellation,
                resourceBudget: _resourceBudget,
                nat: _nat,
                str: _str,
                natName: NatName,
                stringName: StringName,
                ref _fuel);
            return true;
        }
        catch (TypeCheckException)
        {
            return false;
        }
        finally
        {
            FuelBurned += vc.FuelBurned - prevFuel;
            ProofIrrelevanceChecks += vc.ProofIrrelevanceChecks - prevPi;
            SameHeadArgumentChecks += vc.SameHeadArgumentChecks - prevShc;
            SameHeadArgumentsEqual += vc.SameHeadArgumentsEqual - prevShe;
            SameHeadArgumentsAbandoned += vc.SameHeadArgumentsAbandoned - prevSha;
            ProofArgumentsNotCompared += vc.ProofArgumentsNotCompared - prevPnc;
        }
    }

#endif
    private void ValidateFeatures(InductiveDecl decl, LevelId level, bool recursive, bool mutual, bool noFields)
    {
        if (decl.Features is not { } f) return;
        bool prop = _lv.IsZero(_lv.Normalize(level, _levelStep));
        bool one = decl.Ctors.Length == 1;
        if (!LeanProfile.Renovated || (f.Impredicative && !prop)
            || (f.K && (mutual || !prop || !one || !noFields))
            || (f.Projections && (!one || decl.NumIndices != 0 || f.Impredicative))
            || (f.Eta && (!f.Projections || recursive))
            || (f.LargeElim && (f.Impredicative || (!IsNeverZero(level)
                && (mutual || (decl.Ctors.Length != 0 && !f.K && !f.Eta))))))
            throw new InductiveException(InductiveErrorCode.MalformedRecord, "invalid inductive feature flags");
    }

#if DIESIS_V5
    private struct LiftFrame
    {
        public ExprId Like1, Like2;
        internal ExprId Node;
        internal uint Cutoff;
        internal int Done;

        /// <summary>The lifted children so far, each a pair packed as <see cref="Pair"/> does.</summary>
        internal ulong First, Second;
    }

    // Kept between calls, and only used within one. A new stamp empties the table, so nothing
    // an earlier call remembered is ever found, whether it ended or was thrown out of.
    private LiftFrame[] _liftFrames = [];
    private readonly ulong[] _liftedVariables = new ulong[64];
    private ulong[] _liftKeys = [];
    private ulong[] _liftPairs = [];
    private uint[] _liftStamps = [];
    private uint _liftStamp;
    private const int LiftVisitsBeforeMemo = 32;
    private const int LiftEntriesKept = 1 << 14;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong Pair(ExprId first, ExprId second) => ((ulong)second.Value << 32) | first.Value;

    /// <summary>
    /// What <see cref="Subst.LiftAt"/> gives for two amounts at one cutoff, in one walk.
    /// </summary>
    /// <remarks>
    /// The walk is over the term and keeps its own stack, so depth is no concern. It is taken
    /// only by a run without a step ceiling or a resource budget. The steps the two separate
    /// walks would have counted are added to the declaration's count.
    /// <paramref name="known"/> has a bit for each of the first 64 variables whose lifted pair is
    /// already in <see cref="_liftedVariables"/>. The caller starts it at zero and passes it on
    /// only between calls with the same two amounts and no other lift or arena mark between them.
    /// </remarks>
    internal (ExprId First, ExprId Second) LiftTwice(
        ExprId root, int cutoff, int first, int second, ref ulong known)
        => LiftTwice(root, cutoff, first, second, ref known, root, root);

    /// <param name="likeFirst">A term that may be the first answer already (see <see cref="ExprArena.AppLike"/>).</param>
    /// <param name="likeSecond">The same for the second.</param>
    internal (ExprId First, ExprId Second) LiftTwice(
        ExprId root, int cutoff, int first, int second, ref ulong known, ExprId likeFirst, ExprId likeSecond)
    {
        if (_a.LooseBVars(root) <= (uint)cutoff) return (root, root);

        LiftFrame[] frames = _liftFrames;
        if (frames.Length == 0) _liftFrames = frames = new LiftFrame[64];
        int top = 0, visits = 0, remembered = 0;
        long steps = 0;
        ExprId n = root;
        uint at = (uint)cutoff;
        ExprId l1 = likeFirst, l2 = likeSecond;
        while (true)
        {
            steps += 2;
            ulong result;
            ref readonly Node node = ref _a[n];
            if (node.LooseBVars <= at) result = Pair(n, n);
            else if (node.Tag == ExprKind.BVar)
            {
                uint index = node.A;
                if (index < 64 && (known >> (int)index & 1) != 0) result = _liftedVariables[index];
                else
                {
                    result = Pair(_a.BVarLike(l1, checked(index + (uint)first)), _a.BVarLike(l2, checked(index + (uint)second)));
                    if (index < 64)
                    {
                        _liftedVariables[index] = result;
                        known |= 1UL << (int)index;
                    }
                }
            }
            else if (++visits <= LiftVisitsBeforeMemo || !TryGetLifted(n, at, out result))
            {
                if (visits == LiftVisitsBeforeMemo) StartLiftMemo();
                if (top == frames.Length)
                {
                    Array.Resize(ref frames, checked(top * 2));
                    _liftFrames = frames;
                }
                frames[top++] = new LiftFrame { Node = n, Cutoff = at, Like1 = l1, Like2 = l2 };
                n = new ExprId(node.Tag == ExprKind.Proj ? node.C : node.A);
                l1 = FirstChildOfLike(l1, node.Tag);
                l2 = FirstChildOfLike(l2, node.Tag);
                continue;
            }

            // Hands the result up until a parent has another child to visit.
            while (true)
            {
                if (top == 0)
                {
                    _traverseBase -= steps;
                    if (frames.Length > LiftEntriesKept) _liftFrames = [];
                    if (_liftKeys.Length > LiftEntriesKept)
                    {
                        _liftKeys = _liftPairs = [];
                        _liftStamps = [];
                    }
                    return (new ExprId((uint)result), new ExprId((uint)(result >> 32)));
                }

                ref LiftFrame f = ref frames[top - 1];
                ref readonly Node p = ref _a[f.Node];
                ExprKind tag = p.Tag;
                if (f.Done == 0 && tag != ExprKind.Proj)
                {
                    f.First = result;
                    f.Done = 1;
                    n = new ExprId(p.B);
                    at = tag is ExprKind.Lam or ExprKind.ForallE ? f.Cutoff + 1 : f.Cutoff;
                    l1 = SecondChildOfLike(f.Like1, tag);
                    l2 = SecondChildOfLike(f.Like2, tag);
                    break;
                }
                if (f.Done == 1 && tag == ExprKind.LetE)
                {
                    f.Second = result;
                    f.Done = 2;
                    n = new ExprId(p.C);
                    at = f.Cutoff + 1;
                    l1 = l2 = n;
                    break;
                }

                steps += 2;
                result = Pair(
                    WithLiftedChildren(f.Node, in p, (uint)f.First, (uint)f.Second, (uint)result, f.Like1),
                    WithLiftedChildren(f.Node, in p, (uint)(f.First >> 32), (uint)(f.Second >> 32), (uint)(result >> 32), f.Like2));
                if (visits >= LiftVisitsBeforeMemo) RememberLifted(f.Node, f.Cutoff, result, ref remembered);
                top--;
            }
        }
    }

    // The matching child of a term beside the one being lifted. A let or projection there is
    // not followed: they are rare, and any live term will do.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ExprId FirstChildOfLike(ExprId like, ExprKind tag)
    {
        ref readonly Node n = ref _a[like];
        return n.Tag == tag && tag != ExprKind.Proj ? new ExprId(n.A) : like;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ExprId SecondChildOfLike(ExprId like, ExprKind tag)
    {
        ref readonly Node n = ref _a[like];
        return n.Tag == tag ? new ExprId(n.B) : like;
    }

    // The last child is the one that was visited last.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ExprId WithLiftedChildren(ExprId parent, in Node p, uint first, uint second, uint last, ExprId like)
        => p.Tag switch
        {
            ExprKind.App => _a.AppLike(like, new(first), new(last)),
            ExprKind.Lam or ExprKind.ForallE
                => _a.BinderLike(like, p.Tag, new NameId((int)p.C), new(first), new(last), p.Binder),
            ExprKind.LetE => _a.Let(_a.BinderName(parent), new(first), new(second), new(last)),
            ExprKind.Proj => _a.Proj(new NameId((int)p.A), p.B, new(last)),
            _ => throw new InvalidOperationException($"Cannot rebuild kind {p.Tag}."),
        };

    private void StartLiftMemo()
    {
        if (_liftKeys.Length == 0)
        {
            _liftKeys = new ulong[256];
            _liftPairs = new ulong[256];
            _liftStamps = new uint[256];
            _liftStamp = 0;
        }
        if (++_liftStamp == 0)
        {
            Array.Clear(_liftStamps);
            _liftStamp = 1;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int LiftHome(ulong key, int mask) => (int)((key * 0x9E3779B97F4A7C15UL) >> 32) & mask;

    private bool TryGetLifted(ExprId n, uint cutoff, out ulong pair)
    {
        ulong key = ((ulong)cutoff << 32) | n.Value;
        ulong[] keys = _liftKeys;
        uint[] stamps = _liftStamps;
        int mask = keys.Length - 1;
        for (int at = LiftHome(key, mask); stamps[at] == _liftStamp; at = (at + 1) & mask)
            if (keys[at] == key)
            {
                pair = _liftPairs[at];
                return true;
            }
        pair = 0;
        return false;
    }

    private void RememberLifted(ExprId n, uint cutoff, ulong pair, ref int remembered)
    {
        if (remembered * 2 >= _liftKeys.Length) GrowLiftMemo();
        ulong key = ((ulong)cutoff << 32) | n.Value;
        int mask = _liftKeys.Length - 1;
        int at = LiftHome(key, mask);
        while (_liftStamps[at] == _liftStamp)
        {
            if (_liftKeys[at] == key) return;
            at = (at + 1) & mask;
        }
        _liftPairs[at] = pair;
        _liftKeys[at] = key;
        _liftStamps[at] = _liftStamp;
        remembered++;
    }

    private void GrowLiftMemo()
    {
        ulong[] keys = _liftKeys, pairs = _liftPairs;
        uint[] stamps = _liftStamps;
        int length = checked(keys.Length * 2), mask = length - 1;
        var newKeys = new ulong[length];
        var newPairs = new ulong[length];
        var newStamps = new uint[length];
        for (int i = 0; i < keys.Length; i++)
        {
            if (stamps[i] != _liftStamp) continue;
            int at = LiftHome(keys[i], mask);
            while (newStamps[at] != 0) at = (at + 1) & mask;
            newKeys[at] = keys[i];
            newPairs[at] = pairs[i];
            newStamps[at] = _liftStamp;
        }
        _liftKeys = newKeys;
        _liftPairs = newPairs;
        _liftStamps = newStamps;
    }

    private RecursorMeta AddInductiveSingle(InductiveDecl decl, NameId recursorName, StatedRecursor? stated)
    {
        ArgumentNullException.ThrowIfNull(decl);
        ResetFuel();

        // Sizes in an export are claims. Allocate storage only as we encounter
        // binders, including when a definition hides the remaining indices.
        if (decl.NumParams > int.MaxValue || decl.NumIndices > int.MaxValue)
            throw new InductiveException(InductiveErrorCode.BadTelescope,
                "the declared binder count cannot fit in a telescope");

        CheckNoDuplicateLevelParams(decl.LevelParams);

        // Every universe in the declared types must be declared. The value kernel checks that
        // too, at each universe it meets while it types the same terms, as it does alone for
        // definitions and theorems. So the walk here is left until it is known whether the
        // value kernel accepted them all (`universesChecked`), and is made when it did not.
        // It used to come first, so a failure before that point makes it too, and what it
        // finds is reported instead, as before.
        bool universesChecked = !ValueKernelMayCheckTypes || HasFreeVariable(decl);
        if (universesChecked) CheckDeclaredUniverses(decl);
        try
        {
            return AddInductiveSingle(decl, recursorName, stated, ref universesChecked);
        }
        catch when (!universesChecked)
        {
            CheckDeclaredUniverses(decl);
            throw;
        }
    }

    /// <summary>The conditions on this checker under which <see cref="ValueKernelChecksTypes"/> decides anything.</summary>
    private bool ValueKernelMayCheckTypes
        => UseValueChecker && !_isFork && RollbackScratchPerDeclaration && MaxTraverseStepsPerDeclaration == NoLimit;

    private bool HasFreeVariable(InductiveDecl decl)
    {
        if (_a.HasFVar(decl.Type)) return true;
        foreach (ConstructorDecl ctor in decl.Ctors)
            if (_a.HasFVar(ctor.Type)) return true;
        return false;
    }

    /// <summary>Refuses a free variable or an undeclared universe parameter in the declared types.</summary>
    private void CheckDeclaredUniverses(InductiveDecl decl)
    {
        RefuseFreeVariables(decl.Type, null);
        CheckLevelParamsDeclared(decl.LevelParams, decl.Type);
        foreach (ConstructorDecl ctorDecl in decl.Ctors)
        {
            RefuseFreeVariables(ctorDecl.Type, null);
            CheckLevelParamsDeclared(decl.LevelParams, ctorDecl.Type);
        }
    }

    private RecursorMeta AddInductiveSingle(
        InductiveDecl decl, NameId recursorName, StatedRecursor? stated, ref bool universesChecked)
    {
        int nParams = (int)decl.NumParams;
        int nIndices = (int)decl.NumIndices;
        CheckSingleNamesAreNew(decl, recursorName);

        var indLevels = new LevelId[decl.LevelParams.Length];
        for (int i = 0; i < decl.LevelParams.Length; i++)
            indLevels[i] = _lv.Param(decl.LevelParams[i]);
        CheckUniformOccurrencesSingle(decl, nParams, indLevels);

        // The type former must be a type: its parameters written out, then exactly the indices
        // it claims and a universe, each found after weak head normalisation.
        bool typeChecked = ValueKernelChecksTypes([decl.Type], decl.LevelParams);
        if (!typeChecked)
        {
            if (!universesChecked) CheckDeclaredUniverses(decl);
            universesChecked = true;
            EnsureSort(decl.Type);
        }

        // Read the parameter telescope directly without allocating free variables unless
        // a later step needs an open local context (hidden indices, nontrivial parameter
        // conversion, fallback universe check, recursive field positivity, or fallback Prop).
        var rawParams = new List<RawBinder>();
        ExprId typeCur = decl.Type;
        for (int i = 0; i < nParams; i++)
        {
            if (_a.Kind(typeCur) != ExprKind.ForallE)
                throw new InductiveException(InductiveErrorCode.BadTelescope,
                    $"declared {nParams} parameters but the type has {i} leading binders");
            Burn();
            rawParams.Add(new RawBinder(_a.BindingDomain(typeCur), _a.BinderName(typeCur), _a.Binder(typeCur)));
            typeCur = _a.BindingBody(typeCur);
        }
        ExprId rawAfterParams = typeCur;

        List<Binder>? paramBinders = null;
        List<ExprId>? paramLocals = null;
        ExprId[]? paramArgsRev = null;

        void EnsureParamBinders()
        {
            if (paramBinders is not null) return;
            paramBinders = new List<Binder>(nParams);
            paramLocals = new List<ExprId>(nParams);
            for (int i = 0; i < nParams; i++)
            {
                ExprId dom = InstantiateRev(rawParams[i].Domain, paramLocals);
                ExprId fv = PushLocal(dom);
                paramBinders.Add(new Binder(fv, dom, rawParams[i].Name, rawParams[i].Info));
                paramLocals.Add(fv);
            }
            paramArgsRev = new ExprId[nParams];
            for (int i = 0; i < nParams; i++) paramArgsRev[nParams - 1 - i] = paramBinders[i].FVar;
        }

        // Manifest indices ending in a Sort need no WHNF or FVar round-trip. Any hidden
        // index, extra binder, or reducible result falls back to OpenIndicesAndSort.
        var indices = new List<RawBinder>();
        LevelId indLevel;
        bool manifestIndices = true;
        ExprId idxCur = rawAfterParams;
        for (int i = 0; i < nIndices; i++)
        {
            if (_a.Kind(idxCur) != ExprKind.ForallE) { manifestIndices = false; break; }
            indices.Add(new RawBinder(ConsumeTypeAnnotations(_a.BindingDomain(idxCur)),
                _a.BinderName(idxCur), _a.Binder(idxCur)));
            idxCur = _a.BindingBody(idxCur);
        }
        if (manifestIndices && _a.Kind(idxCur) == ExprKind.Sort)
        {
            for (int i = 0; i <= nIndices; i++) Burn();
            indLevel = _a.SortLevel(idxCur);
        }
        else
        {
            EnsureParamBinders();
            ExprId afterParams = InstantiateRev(rawAfterParams, paramLocals!);
            (List<Binder> indexBinders, indLevel) = OpenIndicesAndSort(afterParams, decl.NumIndices);
            indices.Clear();
            int totalIdxIds = checked(nParams + nIndices);
            Inline64<uint> idxIdsFrame = default;
            Span<uint> idxIds = totalIdxIds <= 64 ? idxIdsFrame[..totalIdxIds] : new uint[totalIdxIds];
            for (int i = 0; i < nParams; i++) idxIds[i] = _a.FVarId(paramBinders![i].FVar);
            for (int i = 0; i < nIndices; i++)
            {
                idxIds[nParams + i] = _a.FVarId(indexBinders[i].FVar);
                ExprId domain = Subst.Abstract(_a, ConsumeTypeAnnotations(indexBinders[i].Domain), idxIds[..(nParams + i)]);
                indices.Add(new RawBinder(domain, indexBinders[i].Name, indexBinders[i].Info));
            }
        }

        // The inductive itself is admitted before its constructors are checked, because their
        // types refer to it. Nothing is trusted by this: the constructors are checked against
        // the type just validated, and positivity is what rules out the vicious cases.
        Admit(new ConstantInfo(ConstantKind.Inductive, decl.Name, decl.LevelParams,
            decl.Type, null, ReducibilityKind.Opaque, FamilyHeight(decl.Type)));

        ExprId indConst = _a.Const(decl.Name, indLevels);
        bool indIsProp = _lv.IsZero(_lv.Normalize(indLevel, _levelStep));

        int nCtors = decl.Ctors.Length;
        var ctorMetas = new ConstructorMeta[nCtors];
        var rawCtorFields = new List<RawBinder>[nCtors];
        var openCtorFields = new List<Binder>?[nCtors];
        var rawCtorIndices = new List<ExprId>[nCtors];
        var ctorRecursive = new int[nCtors][];
        var ctorFieldLevels = new LevelId[]?[nCtors];
        bool isRec = false;

        List<Binder> EnsureOpenFields(int ci)
        {
            if (openCtorFields[ci] is { } existing) return existing;
            EnsureParamBinders();
            List<RawBinder> raw = rawCtorFields[ci];
            var opened = new List<Binder>(raw.Count);
            var locals = new List<ExprId>(nParams + raw.Count);
            locals.AddRange(paramLocals!);
            for (int j = 0; j < raw.Count; j++)
            {
                ExprId dom = InstantiateRev(raw[j].Domain, locals);
                ExprId fv = PushLocal(dom);
                opened.Add(new Binder(fv, dom, raw[j].Name, raw[j].Info));
                locals.Add(fv);
            }
            openCtorFields[ci] = opened;
            return opened;
        }

        var ctorTypes = new ExprId[nCtors];
        for (int ci = 0; ci < nCtors; ci++) ctorTypes[ci] = decl.Ctors[ci].Type;
        var ctorLevels = new LevelId[]?[nCtors];
        bool ctorTypesChecked = ValueKernelChecksTypes(ctorTypes, decl.LevelParams, ctorLevels);
        if (!ctorTypesChecked && !universesChecked) CheckDeclaredUniverses(decl);
        universesChecked = true;

        for (int ci = 0; ci < nCtors; ci++)
        {
            ConstructorDecl ctor = decl.Ctors[ci];
            if (!ctorTypesChecked)
                EnsureSort(ctor.Type);

            ExprId body = ctor.Type;
            bool sameParameterDomains = true;
            for (int i = 0; i < nParams; i++)
            {
                if (_a.Kind(body) != ExprKind.ForallE)
                    throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                        $"constructor has fewer than {nParams} parameter binders");

                if (_a.BindingDomain(body) == rawParams[i].Domain)
                {
                    body = _a.BindingBody(body);
                    continue;
                }

                EnsureParamBinders();
                ExprId domain = Subst.Instantiate(_a, _a.BindingDomain(body), paramArgsRev.AsSpan(nParams - i));
                sameParameterDomains &= domain == paramBinders![i].Domain;
                if (!IsDefEq(domain, paramBinders[i].Domain))
                    throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                        $"parameter {i} of the constructor does not match the inductive's");

                body = _a.BindingBody(body);
            }

            // Read manifest field binders directly without instantiating FVars.
            // Substituting FVars for BVars cannot expose a new ForallE or introduce a Const.
            var rawFields = new List<RawBinder>();
            ExprId fieldCur = body;
            while (_a.Kind(fieldCur) == ExprKind.ForallE)
            {
                Burn();
                rawFields.Add(new RawBinder(_a.BindingDomain(fieldCur), _a.BinderName(fieldCur), _a.Binder(fieldCur)));
                fieldCur = _a.BindingBody(fieldCur);
            }
            ExprId rawConclusion = fieldCur;
            rawCtorFields[ci] = rawFields;

            // After a nontrivial parameter conversion, check each field
            // again in the new context. Conversion need not be transitive.
            LevelId[]? fieldLevels = sameParameterDomains && ctorTypesChecked && ctorLevels[ci] is { } found
                && found.Length == nParams + rawFields.Count ? found : null;
            ctorFieldLevels[ci] = fieldLevels;

            // Every field must respect strict positivity and the universe bound.
            var recursive = new List<int>();
            bool checkFieldUniverse = !(decl.Features?.Impredicative ?? indIsProp);
            for (int fi = 0; fi < rawFields.Count; fi++)
            {
                ExprId rawFieldDom = rawFields[fi].Domain;
                bool fieldMentions = OccursSingle(decl.Name, rawFieldDom);
                isRec |= fieldMentions;

                if (checkFieldUniverse)
                {
                    LevelId fieldLevel = fieldLevels is null
                        ? EnsureSort(EnsureOpenFields(ci)[fi].Domain)
                        : fieldLevels[nParams + fi];
                    if (!_lv.Leq(fieldLevel, indLevel, _levelStep))
                        throw new InductiveException(InductiveErrorCode.UniverseTooLarge,
                            $"field {fi} of a constructor lives above the inductive's universe");
                }

                if (fieldMentions)
                {
                    List<Binder> openFields = EnsureOpenFields(ci);
                    if (CheckSingleFieldPositivity(openFields[fi].Domain, decl.Name, indConst, decl.NumIndices, paramBinders!))
                        recursive.Add(fi);
                }
            }

            // The conclusion must be, as written, this inductive applied to exactly the
            // declared parameters and to indices that do not mention the inductive itself.
            // Because ctor.Type has no FVars, an argument instantiates to param[i] iff it
            // is literally BVar(fieldCount + nParams - 1 - i).
            using Spine conclArgs = SpineOf(rawConclusion);
            ExprId conclHead = conclArgs.Head;
            if (_a.Kind(conclHead) != ExprKind.Const
                || _a.ConstName(conclHead) != decl.Name
                || !_a.SameLeaf(conclHead, indConst)
                || conclArgs.Count != nParams + nIndices)
                throw new InductiveException(InductiveErrorCode.BadConclusion,
                    "a constructor must conclude in the inductive being declared, applied to its " +
                    "parameters and to indices that do not mention the inductive");

            for (int i = 0; i < nParams; i++)
                if (_a.Kind(conclArgs[i]) != ExprKind.BVar
                    || _a.BVarIndex(conclArgs[i]) != (uint)(rawFields.Count + nParams - 1 - i))
                    throw new InductiveException(InductiveErrorCode.BadConclusion,
                        "a constructor must conclude in the inductive being declared, applied to its " +
                        "parameters and to indices that do not mention the inductive");

            for (int i = nParams; i < conclArgs.Count; i++)
                if (OccursSingle(decl.Name, conclArgs[i]))
                    throw new InductiveException(InductiveErrorCode.BadConclusion,
                        "a constructor must conclude in the inductive being declared, applied to its " +
                        "parameters and to indices that do not mention the inductive");

            rawCtorIndices[ci] = nIndices == 0 ? [] : Slice(in conclArgs, nParams, nIndices);
            ctorMetas[ci] = new ConstructorMeta(ctor.Name, decl.Name, (uint)ci, decl.NumParams, (uint)rawFields.Count);
            ctorRecursive[ci] = recursive.Count == 0 ? [] : [.. recursive];
        }

        // As in Lean, no constructor exists until every constructor has been checked, so a
        // constructor type cannot mention one.
        for (int ci = 0; ci < nCtors; ci++)
        {
            ConstructorDecl ctor = decl.Ctors[ci];
            Admit(new ConstantInfo(ConstantKind.Constructor, ctor.Name, decl.LevelParams,
                ctor.Type, null, ReducibilityKind.Opaque, FamilyHeight(ctor.Type)));
            SetCtorMeta(ctor.Name, ctorMetas[ci]);
        }

        // ---- eliminating universe ----

        ValidateFeatures(decl, indLevel, isRec, false, nCtors == 1 && rawCtorFields[0].Count == 0);
        bool largeElim;
        if (decl.Features?.LargeElim is { } explicitLargeElim)
            largeElim = explicitLargeElim;
        else if (IsNeverZero(indLevel))
            largeElim = true;
        else if (nCtors == 0)
            largeElim = true;
        else if (nCtors > 1)
            largeElim = false;
        else
        {
            List<RawBinder> fields0 = rawCtorFields[0];
            List<ExprId> indices0 = rawCtorIndices[0];
            LevelId[]? fieldLevels0 = ctorFieldLevels[0];
            largeElim = true;
            for (int fi = 0; fi < fields0.Count; fi++)
            {
                bool fieldIsProp = fieldLevels0 is not null
                    ? _lv.IsZero(_lv.Normalize(fieldLevels0[nParams + fi], _levelStep))
                    : IsProp(EnsureOpenFields(0)[fi].Domain);
                if (fieldIsProp) continue;

                uint fieldBVar = (uint)(fields0.Count - 1 - fi);
                bool isAnIndex = false;
                for (int k = 0; k < indices0.Count; k++)
                    if (_a.Kind(indices0[k]) == ExprKind.BVar && _a.BVarIndex(indices0[k]) == fieldBVar)
                    { isAnIndex = true; break; }

                if (!isAnIndex) { largeElim = false; break; }
            }
        }

        NameId motiveUniverse = largeElim ? MotiveUniverseName() : NameId.None;
        LevelId motiveLevel = largeElim ? _lv.Param(motiveUniverse) : LevelArena.Zero;

        NameId[] recLevelParams = largeElim
            ? RecursorLevels(motiveUniverse, decl.LevelParams)
            : decl.LevelParams;

        // ---- recursor type (built directly in closed BVar form) ----

        // Every term below is made from the declaration alone. `like` terms are the places in
        // the stated recursor where the same term may already be: they can spare a copy of it
        // and nothing else (ExprArena.AppLike). Without a stated recursor any live term serves.
        ExprId anyTerm = decl.Type;
        ExprId likeType = stated is null ? anyTerm : stated.Type;
        int typeBinders = nParams + 1 + nCtors + nIndices + 1;
        var likeBinders = new ExprId[typeBinders];
        for (int i = 0; i < typeBinders; i++)
        {
            likeBinders[i] = likeType;
            likeType = _a.BodyOfLike(likeType);
        }

        // Closed parameter domains: ConsumeTypeAnnotations on raw parameter domains preserves
        // the original ExprIds and avoids FVar instantiation/abstraction round-trips.
        var closedParamDoms = nParams == 0 ? [] : new ExprId[nParams];
        for (int i = 0; i < nParams; i++)
            closedParamDoms[i] = ConsumeTypeAnnotations(rawParams[i].Domain);

        // Closed motive domain under params: ∀ (indices) (t : I params indices), Sort motiveLevel
        ExprId likeMotive = _a.DomainOfLike(likeBinders[nParams]);
        var likeIndices = nIndices == 0 ? [] : new ExprId[nIndices];
        for (int k = 0; k < nIndices; k++)
        {
            likeIndices[k] = likeMotive;
            likeMotive = _a.BodyOfLike(likeMotive);
        }
        ExprId likeInd = _a.DomainOfLike(likeMotive);
        for (int k = 0; k < nParams + nIndices; k++) likeInd = _a.FnOfLike(likeInd);
        // One id for the type former and for the motive's universe, wherever they stand.
        ExprId ownInd = _a.LeafLike(likeInd, indConst);
        ExprId motiveMajor = _a.AppVarsLike(_a.DomainOfLike(likeMotive), ownInd, nParams + nIndices, 0);
        ExprId closedMotiveDom = _a.BinderLike(likeMotive, ExprKind.ForallE, decl.Name, motiveMajor,
            _a.LeafLike(_a.BodyOfLike(likeMotive), _a.Sort(motiveLevel)), BinderInfo.Default);
        for (int k = nIndices - 1; k >= 0; k--)
            closedMotiveDom = _a.BinderLike(likeIndices[k], ExprKind.ForallE, indices[k].Name,
                indices[k].Domain, closedMotiveDom, indices[k].Info);

        // Closed minor premise domains, one per constructor.
        var closedMinorDoms = new ExprId[nCtors];
        var consumedFieldDoms = new ExprId[nCtors][];
        // The minor premise and the rule of a constructor hold the same field types, each moved
        // under its own number of binders, so one walk over a field type makes both.
        bool liftTwice = decl.Features is not { LargeElim: false } && Subst.ResourceBudget is null
            && MaxTraverseStepsPerDeclaration == NoLimit;
        var recFieldAnalyses = new (List<Binder> Ys, List<ExprId> Indices)[]?[nCtors];
        uint[]? recIdBuf = null;

        // The binders of every stated rule, the whole prefix of one after that of another.
        int rulePrefix = nParams + 1 + nCtors;
        bool statedRules = stated is not null && stated.Rules.Length == nCtors;
        ExprId[] likeFields = [];
        var likeRuleFields = new ExprId[nCtors][];
        var likeRulePrefix = new ExprId[nCtors][];

        for (int ci = 0; ci < nCtors; ci++)
        {
            List<RawBinder> rawFields = rawCtorFields[ci];
            int fCount = rawFields.Count;
            int[] recFields = ctorRecursive[ci];
            int rCount = recFields.Length;
            int shift = 1 + ci;

            var consumed = fCount == 0 ? [] : new ExprId[fCount];
            for (int j = 0; j < fCount; j++)
                consumed[j] = ConsumeTypeAnnotations(rawFields[j].Domain);
            consumedFieldDoms[ci] = consumed;

            ExprId likeMinor = _a.DomainOfLike(likeBinders[nParams + 1 + ci]);
            if (likeFields.Length < fCount) likeFields = new ExprId[Math.Max(fCount, 16)];
            for (int j = 0; j < fCount; j++)
            {
                likeFields[j] = likeMinor;
                likeMinor = _a.BodyOfLike(likeMinor);
            }
            ExprId likeRule = statedRules ? stated!.Rules[ci] : anyTerm;
            var prefixBinders = new ExprId[rulePrefix];
            for (int j = 0; j < rulePrefix; j++)
            {
                prefixBinders[j] = likeRule;
                likeRule = _a.BodyOfLike(likeRule);
            }
            // One more than there are fields: the last is the body of the rule.
            var fieldBinders = new ExprId[fCount + 1];
            for (int j = 0; j < fCount; j++)
            {
                fieldBinders[j] = likeRule;
                likeRule = _a.BodyOfLike(likeRule);
            }
            fieldBinders[fCount] = likeRule;
            likeRulePrefix[ci] = prefixBinders;
            likeRuleFields[ci] = fieldBinders;
            var likeHypotheses = rCount == 0 ? [] : new ExprId[rCount];
            for (int r = 0; r < rCount; r++)
            {
                likeHypotheses[r] = likeMinor;
                likeMinor = _a.BodyOfLike(likeMinor);
            }

            ExprId[]? ihDoms = null;
            if (rCount > 0)
            {
                List<Binder> openFields = openCtorFields[ci]!;
                var analyses = new (List<Binder> Ys, List<ExprId> Indices)[rCount];
                recFieldAnalyses[ci] = analyses;
                ihDoms = new ExprId[rCount];

                for (int r = 0; r < rCount; r++)
                {
                    int fi = recFields[r];
                    (List<Binder> ys, ExprId rfBody) = OpenTelescope(openFields[fi].Domain);
                    using Spine rfArgs = SpineOf(Whnf(rfBody));
                    ExprId rfHead = rfArgs.Head;
                    if (_a.Kind(rfHead) != ExprKind.Const || _a.ConstName(rfHead) != decl.Name)
                        throw new InductiveException(InductiveErrorCode.NotStrictlyPositive,
                            "a recursive field must conclude in the inductive");

                    List<ExprId> ihIndices = nIndices == 0 && rfArgs.Count == nParams
                        ? []
                        : Slice(in rfArgs, nParams, rfArgs.Count - nParams);
                    analyses[r] = (ys, ihIndices);

                    int yCount = ys.Count;
                    int totalIds = nParams + shift + fCount + r + yCount;
                    if (recIdBuf is null || recIdBuf.Length < totalIds) recIdBuf = new uint[totalIds];
                    Span<uint> ids = recIdBuf.AsSpan(0, totalIds);
                    for (int i = 0; i < nParams; i++) ids[i] = _a.FVarId(paramBinders![i].FVar);
                    for (int i = 0; i < shift; i++) ids[nParams + i] = uint.MaxValue;
                    for (int i = 0; i < fCount; i++) ids[nParams + shift + i] = _a.FVarId(openFields[i].FVar);
                    for (int i = 0; i < r; i++) ids[nParams + shift + fCount + i] = uint.MaxValue;
                    for (int i = 0; i < yCount; i++) ids[nParams + shift + fCount + r + i] = _a.FVarId(ys[i].FVar);

                    ExprId ihTerm = _a.BVar((uint)(yCount + r + fCount + ci));
                    for (int m = 0; m < ihIndices.Count; m++)
                        ihTerm = _a.App(ihTerm, Subst.Abstract(_a, ihIndices[m], ids));
                    ExprId appliedField = _a.BVar((uint)(yCount + r + fCount - 1 - fi));
                    for (int m = 0; m < yCount; m++)
                        appliedField = _a.App(appliedField, _a.BVar((uint)(yCount - 1 - m)));
                    ihTerm = _a.App(ihTerm, appliedField);

                    for (int m = yCount - 1; m >= 0; m--)
                    {
                        ExprId yDom = Subst.Abstract(_a, ConsumeTypeAnnotations(ys[m].Domain),
                            ids[..(nParams + shift + fCount + r + m)]);
                        ihTerm = _a.Forall(ys[m].Name, yDom, ihTerm, ys[m].Info);
                    }
                    ihDoms[r] = ihTerm;
                }
            }

            // `likeMinor` is now the conclusion: the motive at the indices and the constructor.
            ExprId likeCtor = _a.ArgOfLike(likeMinor), likeParams = likeCtor;
            for (int j = 0; j < fCount; j++) likeParams = _a.FnOfLike(likeParams);
            ExprId likeCtorHead = likeParams;
            for (int k = 0; k < nParams; k++) likeCtorHead = _a.FnOfLike(likeCtorHead);
            ExprId ctorApp = _a.LeafLike(likeCtorHead, _a.Const(decl.Ctors[ci].Name, indLevels));
            ctorApp = _a.AppVarsLike(likeParams, ctorApp, nParams, (uint)(rCount + fCount + shift));
            ctorApp = _a.AppVarsLike(likeCtor, ctorApp, fCount, (uint)rCount);

            List<ExprId> ctorIndices = rawCtorIndices[ci];
            ExprId likeMotiveVar = _a.FnOfLike(likeMinor);
            for (int m = 0; m < ctorIndices.Count; m++) likeMotiveVar = _a.FnOfLike(likeMotiveVar);
            ExprId minorBody = _a.BVarLike(likeMotiveVar, (uint)(rCount + fCount + ci));
            for (int m = 0; m < ctorIndices.Count; m++)
            {
                ExprId idx = Subst.LiftAt(_a, ctorIndices[m], fCount, shift);
                if (rCount > 0) idx = Subst.Lift(_a, idx, rCount);
                minorBody = _a.App(minorBody, idx);
            }
            minorBody = _a.AppLike(likeMinor, minorBody, ctorApp);

            for (int r = rCount - 1; r >= 0; r--)
                minorBody = _a.BinderLike(likeHypotheses[r], ExprKind.ForallE, decl.Ctors[ci].Name,
                    ihDoms![r], minorBody, BinderInfo.Default);
            ulong liftedVariables = 0;
            for (int j = fCount - 1; j >= 0; j--)
            {
                ExprId domain;
                if (liftTwice)
                    (domain, consumed[j]) = LiftTwice(consumed[j], j, shift, 1 + nCtors, ref liftedVariables,
                        _a.DomainOfLike(likeFields[j]), _a.DomainOfLike(fieldBinders[j]));
                else domain = Subst.LiftAt(_a, consumed[j], j, shift);
                minorBody = _a.BinderLike(likeFields[j], ExprKind.ForallE, rawFields[j].Name, domain, minorBody, rawFields[j].Info);
            }
            closedMinorDoms[ci] = minorBody;
        }

        // For a single declared inductive, the major premise is explicit and applies the
        // inductive to every parameter and every trailing index. Thus InferImplicit always
        // marks every Default parameter and trailing index Implicit, marks the motive Implicit
        // iff there is at least one minor premise, and leaves every minor and major Default.
        int tailShift = 1 + nCtors;
        // The motive at the indices and the major premise, which are consecutive variables.
        ExprId likeResult = likeType;
        for (int k = 0; k <= nIndices; k++) likeResult = _a.FnOfLike(likeResult);
        ExprId recType = _a.AppVarsLike(likeType, _a.BVarLike(likeResult, (uint)(1 + nIndices + nCtors)), nIndices + 1, 0);

        ExprId likeMajor = _a.DomainOfLike(likeBinders[typeBinders - 1]), likeMajorParams = likeMajor;
        for (int k = 0; k < nIndices; k++) likeMajorParams = _a.FnOfLike(likeMajorParams);
        ExprId majorDom = _a.AppVarsLike(likeMajorParams, ownInd, nParams, (uint)(nIndices + tailShift));
        majorDom = _a.AppVarsLike(likeMajor, majorDom, nIndices, 0);
        recType = _a.BinderLike(likeBinders[typeBinders - 1], ExprKind.ForallE, decl.Name, majorDom, recType, BinderInfo.Default);

        for (int k = nIndices - 1; k >= 0; k--)
        {
            BinderInfo info = indices[k].Info == BinderInfo.Default ? BinderInfo.Implicit : indices[k].Info;
            recType = _a.BinderLike(likeBinders[nParams + tailShift + k], ExprKind.ForallE, indices[k].Name,
                Subst.LiftAt(_a, indices[k].Domain, k, tailShift), recType, info);
        }
        for (int ci = nCtors - 1; ci >= 0; ci--)
            recType = _a.BinderLike(likeBinders[nParams + 1 + ci], ExprKind.ForallE, decl.Ctors[ci].Name,
                closedMinorDoms[ci], recType, BinderInfo.Default);
        recType = _a.BinderLike(likeBinders[nParams], ExprKind.ForallE, decl.Name, closedMotiveDom, recType,
            nCtors > 0 ? BinderInfo.Implicit : BinderInfo.Default);
        for (int i = nParams - 1; i >= 0; i--)
        {
            BinderInfo info = rawParams[i].Info == BinderInfo.Default ? BinderInfo.Implicit : rawParams[i].Info;
            recType = _a.BinderLike(likeBinders[i], ExprKind.ForallE, rawParams[i].Name, closedParamDoms[i], recType, info);
        }

        // The generated type must itself be a type. A generation bug that produced garbage
        // would otherwise be admitted silently and only surface much later, in whatever
        // proof happened to use the eliminator.
        if (IsReservedName(decl.Name) || IsReservedName(recursorName)
            || !ValueKernelChecksTypes([recType], recLevelParams))
            EnsureSort(recType);

        // The computation rules, as Lean states them, so that the ones an export states can be
        // compared with them. Reduction does not use these: it builds the same reduct itself.
        ExprId[] rules;
        if (decl.Features is { LargeElim: false })
        {
            rules = [];
        }
        else
        {
            int prefixLen = nParams + 1 + nCtors;
            var recLevelArgs = new LevelId[recLevelParams.Length];
            for (int l = 0; l < recLevelParams.Length; l++) recLevelArgs[l] = _lv.Param(recLevelParams[l]);
            ExprId recConst = _a.Const(recursorName, recLevelArgs);
            rules = new ExprId[nCtors];

            for (int ci = 0; ci < nCtors; ci++)
            {
                List<RawBinder> rawFields = rawCtorFields[ci];
                int fCount = rawFields.Count;
                int[] recFields = ctorRecursive[ci];

                ExprId[] likeBody = likeRuleFields[ci];
                ExprId likeCall = likeBody[fCount];
                for (int k = 0; k < recFields.Length; k++) likeCall = _a.FnOfLike(likeCall);
                ExprId likeHead = likeCall;
                for (int j = 0; j < fCount; j++) likeHead = _a.FnOfLike(likeHead);
                ExprId ruleBody = _a.AppVarsLike(likeCall,
                    _a.BVarLike(likeHead, (uint)(fCount + (nCtors - 1 - ci))), fCount, 0);

                if (recFields.Length > 0)
                {
                    List<Binder> openFields = openCtorFields[ci]!;
                    (List<Binder> Ys, List<ExprId> Indices)[] analyses = recFieldAnalyses[ci]!;
                    for (int r = 0; r < recFields.Length; r++)
                    {
                        int fi = recFields[r];
                        (List<Binder> ys, List<ExprId> ihIndices) = analyses[r];
                        int yCount = ys.Count;
                        int totalIds = prefixLen + fCount + yCount;
                        if (recIdBuf is null || recIdBuf.Length < totalIds) recIdBuf = new uint[totalIds];
                        Span<uint> ids = recIdBuf.AsSpan(0, totalIds);
                        for (int i = 0; i < nParams; i++) ids[i] = _a.FVarId(paramBinders![i].FVar);
                        for (int i = nParams; i < prefixLen; i++) ids[i] = uint.MaxValue;
                        for (int i = 0; i < fCount; i++) ids[prefixLen + i] = _a.FVarId(openFields[i].FVar);
                        for (int i = 0; i < yCount; i++) ids[prefixLen + fCount + i] = _a.FVarId(ys[i].FVar);

                        ExprId call = recConst;
                        for (int q = 0; q < prefixLen; q++)
                            call = _a.App(call, _a.BVar((uint)(yCount + fCount + prefixLen - 1 - q)));
                        for (int m = 0; m < ihIndices.Count; m++)
                            call = _a.App(call, Subst.Abstract(_a, ihIndices[m], ids));
                        ExprId appliedField = _a.BVar((uint)(yCount + fCount - 1 - fi));
                        for (int m = 0; m < yCount; m++)
                            appliedField = _a.App(appliedField, _a.BVar((uint)(yCount - 1 - m)));
                        call = _a.App(call, appliedField);

                        for (int m = yCount - 1; m >= 0; m--)
                        {
                            ExprId yDom = Subst.Abstract(_a, ConsumeTypeAnnotations(ys[m].Domain),
                                ids[..(prefixLen + fCount + m)]);
                            call = _a.Lam(ys[m].Name, yDom, call, ys[m].Info);
                        }
                        ruleBody = _a.App(ruleBody, call);
                    }
                }

                ExprId[] consumed = consumedFieldDoms[ci];
                ExprId[] likePrefix = likeRulePrefix[ci];
                for (int j = fCount - 1; j >= 0; j--)
                {
                    ExprId domain = liftTwice ? consumed[j] : Subst.LiftAt(_a, consumed[j], j, tailShift);
                    ruleBody = _a.BinderLike(likeBody[j], ExprKind.Lam, rawFields[j].Name, domain, ruleBody, rawFields[j].Info);
                }
                for (int k = nCtors - 1; k >= 0; k--)
                    ruleBody = _a.BinderLike(likePrefix[nParams + 1 + k], ExprKind.Lam, decl.Ctors[k].Name,
                        closedMinorDoms[k], ruleBody, BinderInfo.Default);
                ruleBody = _a.BinderLike(likePrefix[nParams], ExprKind.Lam, decl.Name, closedMotiveDom, ruleBody, BinderInfo.Default);
                for (int i = nParams - 1; i >= 0; i--)
                    ruleBody = _a.BinderLike(likePrefix[i], ExprKind.Lam, rawParams[i].Name, closedParamDoms[i], ruleBody, rawParams[i].Info);
                rules[ci] = ruleBody;
            }
        }

        var fieldCounts = new uint[nCtors];
        var ctorNames = new NameId[nCtors];
        for (int i = 0; i < nCtors; i++)
        {
            fieldCounts[i] = (uint)rawCtorFields[i].Count;
            ctorNames[i] = decl.Ctors[i].Name;
        }

        var ownCtorNames = new NameId[nCtors];
        for (int i = 0; i < ownCtorNames.Length; i++) ownCtorNames[i] = decl.Ctors[i].Name;
        _inductives[decl.Name.Value] = new InductiveMeta(decl.Name, decl.LevelParams, decl.NumParams,
            decl.NumIndices, [decl.Name], ownCtorNames, NumNested: 0, Features: decl.Features);

        // A single-constructor family without indices supports projections, and eta when no
        // field mentions it (Lean's `is_non_rec_structure`).
        if (decl.Features?.Projections ?? (nCtors == 1 && nIndices == 0))
            RegisterStructure(decl.Name, decl.Ctors[0].Name, supportsEta: decl.Features?.Eta ?? !isRec);

        var recMeta = new RecursorMeta(recursorName, decl.Name, decl.NumParams, decl.NumIndices,
            1, (uint)nCtors, ctorNames, fieldCounts, ctorRecursive,
            isK: decl.Features?.K ?? (indIsProp
                 && nCtors == 1
                 && rawCtorFields[0].Count == 0))
        {
            // For a possible proposition without indices, large elimination guarantees
            // that every field is a proof. In particular this excludes Exists.
            // Lean 4.36 leaves a proof whole, so there the type must never be a proposition.
            ConstantMinorArity = largeElim && (LeanProfile.ProofMajorsAsWritten || IsNeverZero(indLevel))
                && (decl.Features?.Eta ?? !isRec) && nIndices == 0 && nCtors == 1
                ? rawCtorFields[0].Count : 0,
            WrittenProof = ProofMajorAt(indLevel),
            TakesProofsApart = LeanProfile.ProofMajorsAsWritten && largeElim
                && (decl.Features?.Eta ?? !isRec) && nIndices == 0 && nCtors == 1,
            RuleRightHandSides = rules,
        };

        Admit(new ConstantInfo(ConstantKind.Recursor, recursorName, recLevelParams,
            recType, null, ReducibilityKind.Opaque, FamilyHeight(recType)));
        SetRecMeta(recursorName, recMeta);
        // Preserve an open local context for subsequent rule comparisons
        // even when no fields needed opening. Use the first actual recursor
        // binder (a parameter or the motive), whose domain is closed.
        if (LocalCount == 0) PushLocal(_a.BindingDomain(recType));

        return recMeta;
    }
#else
    private RecursorMeta AddInductiveSingle(InductiveDecl decl, NameId recursorName)
    {
        ArgumentNullException.ThrowIfNull(decl);
        ResetFuel();

        int nParams = (int)decl.NumParams;
        int nIndices = (int)decl.NumIndices;

        CheckNoDuplicateLevelParams(decl.LevelParams);
        RefuseFreeVariables(decl.Type, null);
        CheckLevelParamsDeclared(decl.LevelParams, decl.Type);
        foreach (ConstructorDecl ctorDecl in decl.Ctors)
        {
            RefuseFreeVariables(ctorDecl.Type, null);
            CheckLevelParamsDeclared(decl.LevelParams, ctorDecl.Type);
        }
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
            decl.Type, null, ReducibilityKind.Opaque, FamilyHeight(decl.Type)));

        ExprId indConst = _a.Const(decl.Name, indLevels);
        bool indIsProp = _lv.IsZero(_lv.Normalize(indLevel, _levelStep));
        var members = new Dictionary<int, int> { [decl.Name.Value] = 0 };
        ExprId[] memberConstants = [indConst];
        uint[] memberIndexCounts = [decl.NumIndices];

        var ctorMetas = new List<ConstructorMeta>();
        var ctorFieldBinders = new List<List<Binder>>();
        var ctorIndexArgs = new List<List<ExprId>>();
        var ctorRecursive = new List<int[]>();
        bool isRec = false;

        // Instantiate expects the innermost argument first. A suffix of this
        // array supplies exactly the parameters in scope at each domain.
        var parameters = new ExprId[nParams];
        for (int i = 0; i < nParams; i++) parameters[nParams - 1 - i] = paramBinders[i].FVar;

        for (uint ci = 0; ci < decl.Ctors.Length; ci++)
        {
            ConstructorDecl ctor = decl.Ctors[ci];
                EnsureSort(ctor.Type);

            // Replace the constructor's own parameter binders with the inductive's, so that
            // everything downstream speaks about the same parameters.
            ExprId body = ctor.Type;
            for (int i = 0; i < nParams; i++)
            {
                if (_a.Kind(body) != ExprKind.ForallE)
                    throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                        $"constructor has fewer than {nParams} parameter binders");

                ExprId domain = Subst.Instantiate(_a, _a.BindingDomain(body), parameters.AsSpan(nParams - i));
                if (!IsDefEq(domain, paramBinders[i].Domain))
                    throw new InductiveException(InductiveErrorCode.ParameterMismatch,
                        $"parameter {i} of the constructor does not match the inductive's");

                body = _a.BindingBody(body);
            }

            body = Subst.Instantiate(_a, body, parameters);
            (List<Binder> fields, ExprId conclusion) = OpenManifestTelescope(body);
            isRec |= MentionsDeclaredType(members, fields);

            // Every field must respect strict positivity and the universe bound.
            var recursive = new List<int>();
            for (int fi = 0; fi < fields.Count; fi++)
            {
                ExprId fieldType = fields[fi].Domain;

                if (!(decl.Features?.Impredicative ?? indIsProp))
                {
                    LevelId fieldLevel = EnsureSort(fieldType);
                    if (!_lv.Leq(fieldLevel, indLevel, _levelStep))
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
                ctor.Type, null, ReducibilityKind.Opaque, FamilyHeight(ctor.Type)));
            SetCtorMeta(ctor.Name, ctorMetas[ci]);
        }

        // ---- eliminating universe ----

        // A family that is certainly not a proposition eliminates into every universe. One that
        // is, or may be for some universe assignment, does so only when it is a subsingleton.
        ValidateFeatures(decl, indLevel, isRec, false, ctorFieldBinders.Count == 1 && ctorFieldBinders[0].Count == 0);
        bool largeElim = decl.Features?.LargeElim
            ?? (IsNeverZero(indLevel) || IsSubsingleton(decl, ctorFieldBinders, ctorIndexArgs));
        NameId motiveUniverse = largeElim ? MotiveUniverseName() : NameId.None;
        LevelId motiveLevel = largeElim ? _lv.Param(motiveUniverse) : LevelArena.Zero;

        NameId[] recLevelParams = largeElim
            ? RecursorLevels(motiveUniverse, decl.LevelParams)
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
        ClosedDomains? sharedPrefix = null;
        List<Binder> recParams = RecursorParams(paramBinders);
        var recTelescope = new List<Binder>(recParams) { motiveBinder };
        recTelescope.AddRange(minorBinders);
        recTelescope.AddRange(tailIndexBinders);
        recTelescope.Add(majorBinder);

        ExprId recType = MkForall(InferImplicit(recTelescope), recResult, sharedPrefix);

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
            rules[ci] = RuleRightHandSide(rulePrefix, minorBinders[ci].FVar, ctorFieldBinders[ci], hypotheses, sharedPrefix);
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
            decl.NumIndices, [decl.Name], ownCtorNames, NumNested: 0, Features: decl.Features);

        // A single-constructor family without indices supports projections, and eta when no
        // field mentions it (Lean's `is_non_rec_structure`).
        if (decl.Features?.Projections ?? (decl.Ctors.Length == 1 && nIndices == 0))
            RegisterStructure(decl.Name, decl.Ctors[0].Name, supportsEta: decl.Features?.Eta ?? !isRec);

        var recMeta = new RecursorMeta(recursorName, decl.Name, decl.NumParams, decl.NumIndices,
            1, (uint)decl.Ctors.Length, ctorNames, fieldCounts, [.. ctorRecursive],
            // K is narrower than subsingleton elimination, and conflating them is a mistake
            // in the permissive direction. And, Iff and Subsingleton all eliminate largely --
            // their fields are proofs, so nothing is extracted that was not already there --
            // but none is K-like, because K rewrites the major premise to the bare
            // constructor applied to the parameters, which is only a well-formed term when
            // the constructor has no fields to supply. Checked against Lean's own k flag,
            // which disagreed on 22 recursors before this.
            isK: decl.Features?.K ?? (indIsProp
                 && decl.Ctors.Length == 1
                 && ctorFieldBinders[0].Count == 0))
        {
            // For a possible proposition without indices, large elimination guarantees
            // that every field is a proof. In particular this excludes Exists.
            // Lean 4.36 leaves a proof whole, so there the type must never be a proposition.
            ConstantMinorArity = largeElim && (LeanProfile.ProofMajorsAsWritten || IsNeverZero(indLevel))
                && (decl.Features?.Eta ?? !isRec) && nIndices == 0 && decl.Ctors.Length == 1
                ? ctorFieldBinders[0].Count : 0,
            WrittenProof = ProofMajorAt(indLevel),
            TakesProofsApart = LeanProfile.ProofMajorsAsWritten && largeElim
                && (decl.Features?.Eta ?? !isRec) && nIndices == 0 && decl.Ctors.Length == 1,
            RuleRightHandSides = decl.Features is { LargeElim: false } ? [] : rules,
        };

        Admit(new ConstantInfo(ConstantKind.Recursor, recursorName, recLevelParams,
            recType, null, ReducibilityKind.Opaque, FamilyHeight(recType)));
        SetRecMeta(recursorName, recMeta);

        return recMeta;
    }
#endif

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
    private ExprId RuleRightHandSide(List<Binder> prefix, ExprId minor, List<Binder> fields, List<ExprId> hypotheses, ClosedDomains? shared = null)
    {
        ExprId body = Apply(Apply(minor, FVarsOf(fields)), hypotheses);
        return MkLambda([.. prefix, .. Consumed(fields)], body, shared);
    }

    /// <summary>Rules whose stated right-hand side was the derived one, term for term.</summary>
    public int RulesIdentical { get; private set; }

    /// <summary>Rules whose stated right-hand side differed from the derived one only in binder types.</summary>
    public int RulesEqualUpToBinderTypes { get; private set; }

#if DIESIS_V5
    private RecursorMeta? _lastRuleRec;
    private int _lastRuleEpoch = -1;
    private int _lastRulePrefixLen;
    private ExprId[] _lastRulePrefixMine = [];
    private ExprId[] _lastRulePrefixStated = [];
    private byte[] _lastRulePrefixDiff = [];
#endif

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
        if (_runIdle) EndRun();
        ExprId mine = derived.RuleRightHandSides[rule];
        // The derived rule has no variable without a binder. A stated one that has is another
        // rule, and comparing it would make a local for every number up to that of the variable.
        if (_a.LooseBVars(stated) != 0) return false;
#if DIESIS_V5
        if (mine == stated)
        {
            RulesIdentical++;
            return true;
        }

        int prefixLen = (int)(derived.NumParams + derived.NumMotives + derived.NumMinors);
        if (prefixLen > 0 && prefixLen <= 4096 && derived.RuleRightHandSides.Length > 1
            && _a.Kind(mine) == ExprKind.Lam && _a.Kind(stated) == ExprKind.Lam)
        {
            bool sameRec = ReferenceEquals(_lastRuleRec, derived) && _lastRuleEpoch == _a.Epoch;
            if (!sameRec)
            {
                if (_lastRulePrefixMine.Length < prefixLen)
                {
                    _lastRulePrefixMine = new ExprId[prefixLen];
                    _lastRulePrefixStated = new ExprId[prefixLen];
                    _lastRulePrefixDiff = new byte[prefixLen];
                }
                _lastRuleRec = derived;
                _lastRuleEpoch = _a.Epoch;
                _lastRulePrefixLen = 0;
            }

            ExprId curMine = mine;
            ExprId curStated = stated;
            bool anyBinderDiff = false;
            bool structuralFailed = false;
            bool walkedPrefix = true;
            for (int i = 0; i < prefixLen; i++)
            {
                if (_a.Kind(curMine) != ExprKind.Lam || _a.Kind(curStated) != ExprKind.Lam)
                {
                    walkedPrefix = false;
                    break;
                }

                if (_a.Binder(curMine) != _a.Binder(curStated)) anyBinderDiff = true;
                ExprId dm = _a.BindingDomain(curMine);
                ExprId ds = _a.BindingDomain(curStated);
                if (sameRec && i < _lastRulePrefixLen && _lastRulePrefixMine[i] == dm && _lastRulePrefixStated[i] == ds)
                {
                    if (_lastRulePrefixDiff[i] != 0) anyBinderDiff = true;
                }
                else
                {
                    ExprArena.StructuralMatch domMatch = _a.StructurallyEqualMatch(dm, ds);
                    if (domMatch == ExprArena.StructuralMatch.Different)
                    {
                        structuralFailed = true;
                        break;
                    }
                    byte diff = domMatch == ExprArena.StructuralMatch.IgnoringBinderInfo ? (byte)1 : (byte)0;
                    if (diff != 0) anyBinderDiff = true;
                    _lastRulePrefixMine[i] = dm;
                    _lastRulePrefixStated[i] = ds;
                    _lastRulePrefixDiff[i] = diff;
                    if (i >= _lastRulePrefixLen) _lastRulePrefixLen = i + 1;
                }

                curMine = _a.BindingBody(curMine);
                curStated = _a.BindingBody(curStated);
            }

            if (walkedPrefix && !structuralFailed)
            {
                ExprArena.StructuralMatch bodyMatch = _a.StructurallyEqualMatch(curMine, curStated);
                if (bodyMatch == ExprArena.StructuralMatch.Exact && !anyBinderDiff)
                {
                    RulesIdentical++;
                    return true;
                }
                if (bodyMatch != ExprArena.StructuralMatch.Different)
                {
                    RulesEqualUpToBinderTypes++;
                    return true;
                }
                if (!SameUpToBinderTypes(mine, stated, skipStructural: true)) return false;
                RulesEqualUpToBinderTypes++;
                return true;
            }
            if (structuralFailed)
            {
                if (!SameUpToBinderTypes(mine, stated, skipStructural: true)) return false;
                RulesEqualUpToBinderTypes++;
                return true;
            }
        }

        ExprArena.StructuralMatch match = _a.StructurallyEqualMatch(mine, stated);
        if (match == ExprArena.StructuralMatch.Exact)
        {
            RulesIdentical++;
            return true;
        }
        if (match == ExprArena.StructuralMatch.IgnoringBinderInfo)
        {
            RulesEqualUpToBinderTypes++;
            return true;
        }

        if (!SameUpToBinderTypes(mine, stated, skipStructural: true)) return false;
        RulesEqualUpToBinderTypes++;
        return true;
#else
        if (_a.StructurallyEqual(mine, stated))
        {
            RulesIdentical++;
            return true;
        }

        if (!SameUpToBinderTypes(mine, stated)) return false;
        RulesEqualUpToBinderTypes++;
        return true;
#endif
    }

#if DIESIS_V5
    private bool SameUpToBinderTypes(ExprId x, ExprId y, bool skipStructural = false)
    {
        if (!skipStructural && _a.StructurallyEqualIgnoringBinderInfo(x, y)) return true;
#else
    private bool SameUpToBinderTypes(ExprId x, ExprId y)
    {
#endif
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
                    if (!_a.SameLeaf(l, r)) return false;
                    break;
            }
        }

        return true;
    }

    private bool TryFindAuxiliary(FamilyContext context, ExprId key, out int target)
    {
        if (context.Auxiliary.TryGetValue(key.Value, out target))
            return true;
        foreach (var kv in context.Auxiliary)
        {
            if (_a.StructurallyEqual(new ExprId(kv.Key), key))
            {
                target = kv.Value;
                return true;
            }
        }
        target = -1;
        return false;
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

#if DIESIS_V5
    private void CheckSingleNamesAreNew(InductiveDecl decl, NameId recursorName)
    {
        int total = decl.Ctors.Length + 2;
        if (total <= 16)
        {
            Inline16<int> seenFrame = default;
            Span<int> seen = seenFrame[..total];
            int n = 0;
            void ClaimSmall(NameId name, Span<int> buf, ref int count)
            {
                int raw = name.Value;
                if (_env.Contains(name))
                    throw new InductiveException(InductiveErrorCode.BadTelescope,
                        $"constant #{raw} is already declared");
                for (int i = 0; i < count; i++)
                    if (buf[i] == raw)
                        throw new InductiveException(InductiveErrorCode.BadTelescope,
                            $"constant #{raw} is already declared");
                buf[count++] = raw;
            }

            ClaimSmall(decl.Name, seen, ref n);
            foreach (ConstructorDecl ctor in decl.Ctors) ClaimSmall(ctor.Name, seen, ref n);
            ClaimSmall(recursorName, seen, ref n);
            return;
        }

        CheckFamilyNamesAreNew([decl], [recursorName]);
    }
#endif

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

#if DIESIS_V5
    private Dictionary<int, int>? _mentionSet;
    private NameId _mentionSingle;

    // No term below this id mentions `_mentionSingle`. Set with it, and for the same epoch.
    private uint _mentionFloor;
    private int _mentionCount;
    private int _mentionEpoch = -1;
    private TermWalk? _fieldMemo;

    private bool OccursSingle(NameId target, ExprId root)
    {
        if (_mentionSet is not null || _mentionSingle != target || _mentionEpoch != _a.Epoch)
        {
            _mentionSet = null;
            _mentionSingle = target;
            _mentionFloor = _a.MentionFloor(target);
            _mentionCount = 1;
            _mentionEpoch = _a.Epoch;
            _fieldMemo?.End();
            (_fieldMemo ??= new()).Begin();
        }
        return root.Value >= _mentionFloor && MentionsSingle((uint)target.Value, root, _fieldMemo!);
    }
#endif

    private bool OccursAny(Dictionary<int, int> members, ExprId root)
#if DIESIS_V5
    {
        if (!ReferenceEquals(_mentionSet, members) || _mentionCount != members.Count || _mentionEpoch != _a.Epoch)
        {
            _mentionSet = members;
            _mentionSingle = NameId.Anonymous;
            _mentionCount = members.Count;
            _mentionEpoch = _a.Epoch;
            _fieldMemo?.End();
            (_fieldMemo ??= new()).Begin();
        }
        return MentionsAny(members, root, _fieldMemo!);
    }
#else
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
#endif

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
#if DIESIS_V5
    {
        if (!_a.HasFVar(root)) return false;
        uint id = _a.FVarId(fvar);
        if (_a.MaxFVarPlus1(root) <= id) return false;

        TermWalk walk = (_walkA ??= new()).Begin();
        walk.Push(root.Value);

        while (walk.Pending > 0)
        {
            ExprId e = new((uint)walk.Pop());
            if (!walk.Add(e.Value) || !_a.HasFVar(e) || _a.MaxFVarPlus1(e) <= id) continue;

            switch (_a.Kind(e))
            {
                case ExprKind.FVar:
                    if (_a.FVarId(e) == id) { walk.End(); return true; }
                    break;
                case ExprKind.App:
                    walk.Push(_a.AppFn(e).Value);
                    walk.Push(_a.AppArg(e).Value);
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    walk.Push(_a.BindingDomain(e).Value);
                    walk.Push(_a.BindingBody(e).Value);
                    break;
                case ExprKind.LetE:
                    walk.Push(_a.LetType(e).Value);
                    walk.Push(_a.LetValue(e).Value);
                    walk.Push(_a.LetBody(e).Value);
                    break;
                case ExprKind.Proj:
                    walk.Push(_a.ProjExpr(e).Value);
                    break;
            }
        }

        walk.End();
        return false;
    }
#else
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
#endif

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
    /// of every local it builds a recursor from. Each is the name of no constant, and nothing is
    /// stripped for it, until its declaration has been admitted as the built-in.
    /// </summary>
    public TypeAnnotationNames? TypeAnnotations { get; private set; }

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

    /// <summary>The universe parameters of a recursor whose motive has one of its own.</summary>
    /// <remarks>
    /// The motive's name can come from the recursor a file states. If it is one of the family's
    /// own, two parameters have one name, and every use of the second reads the first.
    /// </remarks>
    private static NameId[] RecursorLevels(NameId motive, NameId[] family)
    {
        if (Array.IndexOf(family, motive) >= 0)
            throw new TypeCheckException("The universe of the recursor's motive has the name of a universe parameter of the family.");
        return [motive, .. family];
    }

    /// <summary>
    /// The universe parameter the motive eliminates into. Supplied by the caller when the
    /// exported recursor's own parameter name must be matched.
    /// </summary>
    public NameId MotiveUniverse { get; set; } = NameId.None;

    private NameId MotiveUniverseName()
    {
        if (!MotiveUniverse.IsNone) return MotiveUniverse;
        throw new InvalidOperationException(
            "Set MotiveUniverse to the name the generated recursor's motive universe should carry.");
    }
}
