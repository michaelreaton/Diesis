// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using Diesis.Load;

namespace Diesis.Cli.Compare;

/// <summary>A constant of an export: the declaration it comes from and its own type.</summary>
internal readonly record struct Constant(NameId Name, int Declaration, ConstantKind Kind, NameId[] LevelParams, ExprId Type);

/// <summary>An export that cannot serve as the older side of a comparison. Never a verdict.</summary>
internal sealed class BaselineRefusedException(string message) : Exception(message);

/// <summary>
/// One of the two exports of a comparison: its constants by name, what each declaration says as
/// a structural number, which constants it names, and the axioms each constant rests on.
/// </summary>
/// <remarks>No walk here recurses, so the depth of a term in the file costs memory only.</remarks>
internal sealed class ExportSide
{
    private readonly StructuralNumbers _numbers;
    private readonly ExprArena _a;
    private readonly LevelArena _levels;
    private readonly int[] _names;      // the structural number of each name, 0 until asked for
    private readonly int[] _terms;      // likewise of each term, its universe parameters by name
    private readonly Dictionary<int, int> _levelNumbers = [];
    private readonly Dictionary<int, int> _constantByName = [];
    private readonly int _namesAtFirst;

    private readonly int[] _termSeen;
    private readonly int[] _nameSeen;
    private int _walk;

    public ExportSide(ExportFile file, StructuralNumbers numbers)
    {
        File = file;
        _numbers = numbers;
        _a = file.Exprs;
        _levels = file.Levels;
        _namesAtFirst = file.Names.Count;
        _names = new int[_namesAtFirst];
        _terms = new int[_a.Count];
        _termSeen = new int[_a.Count];
        _nameSeen = new int[_namesAtFirst];

        for (int i = 0; i < file.Declarations.Count; i++)
        {
            ExportedDeclaration d = file.Declarations[i];
            switch (d)
            {
                case ExportedAxiom ax: AddConstant(ax.Name, i, ConstantKind.Axiom, ax.LevelParams, ax.Type); break;
                case ExportedDefinition def: AddConstant(def.Name, i, ConstantKind.Definition, def.LevelParams, def.Type); break;
                case ExportedTheorem thm: AddConstant(thm.Name, i, ConstantKind.Theorem, thm.LevelParams, thm.Type); break;
                case ExportedOpaque op: AddConstant(op.Name, i, ConstantKind.Opaque, op.LevelParams, op.Type); break;
                case ExportedQuot q: AddConstant(q.Name, i, ConstantKind.Quot, q.LevelParams, q.Type); break;
                case ExportedInductive family:
                    foreach (InductiveType t in family.Types) AddConstant(t.Name, i, ConstantKind.Inductive, t.LevelParams, t.Type);
                    foreach (ConstructorInfo c in family.Ctors) AddConstant(c.Name, i, ConstantKind.Constructor, c.LevelParams, c.Type);
                    foreach (RecursorInfo r in family.Recs) AddConstant(r.Name, i, ConstantKind.Recursor, r.LevelParams, r.Type);
                    break;
                default:
                    throw new InvalidOperationException($"Unknown declaration kind {d.GetType().Name}.");
            }
        }
    }

    public ExportFile File { get; }

    /// <summary>Every constant, in file order; the members of a family follow one another.</summary>
    public List<Constant> Constants { get; } = [];

    /// <summary>The index in <see cref="Constants"/> of the constant with this structural name, or -1.</summary>
    public int Find(int name) => _constantByName.TryGetValue(name, out int at) ? at : -1;

    private void AddConstant(NameId name, int declaration, ConstantKind kind, NameId[] levelParams, ExprId type)
    {
        // Two declarations of one name would leave it open which of them the comparison means.
        if (!_constantByName.TryAdd(NameNumber(name), Constants.Count))
            throw new BaselineRefusedException($"it declares {SafeText.Name(File.Names, name)} twice");
        Constants.Add(new Constant(name, declaration, kind, levelParams, type));
    }

    // ---- names and levels ------------------------------------------------------------------

    /// <summary>The structural number of a name; 0 is the anonymous one.</summary>
    public int NameNumber(NameId name)
    {
        if (name.IsAnonymous) return 0;
        if (name.Value >= _namesAtFirst) return UncachedNameNumber(name);
        if (_names[name.Value] != 0) return _names[name.Value];
        return _names[name.Value] = UncachedNameNumber(name);
    }

    private int UncachedNameNumber(NameId name)
    {
        var components = new Stack<(NameId Name, int Tag, int Hi, int Lo)>();
        int prefix = 0;
        NameId at = name;
        while (File.Names.TryDecompose(at, out NameId rest, out string? text, out long number))
        {
            if (at != name && at.Value < _namesAtFirst && _names[at.Value] != 0)
            {
                prefix = _names[at.Value];
                break;
            }
            components.Push(text is not null
                ? (at, Tag.NameText, _numbers.OfText(text), 0)
                : File.Names.TryGetLargeNumber(at, out string digits)
                    ? (at, Tag.NameLargeNumber, _numbers.OfText(digits), 0)
                    : (at, Tag.NameNumber, (int)(number >> 32), (int)number));
            at = rest;
        }
        while (components.TryPop(out (NameId Name, int Tag, int Hi, int Lo) c))
        {
            prefix = _numbers.Of(c.Tag, prefix, c.Hi, c.Lo);
            if (c.Name.Value < _namesAtFirst) _names[c.Name.Value] = prefix;
        }
        return prefix;
    }

    private int LevelNumber(LevelId root, NameId[]? positions, Dictionary<int, int> memo)
    {
        if (memo.TryGetValue(root.Value, out int done)) return done;
        var stack = new Stack<LevelId>();
        stack.Push(root);
        while (stack.TryPeek(out LevelId l))
        {
            if (memo.ContainsKey(l.Value)) { stack.Pop(); continue; }
            LevelKind kind = _levels.Kind(l);
            int a = 0, b = 0;
            if (kind is LevelKind.Succ or LevelKind.Max or LevelKind.IMax)
            {
                LevelId first = _levels.ChildA(l);
                bool ready = memo.TryGetValue(first.Value, out a);
                if (!ready) stack.Push(first);
                if (kind != LevelKind.Succ)
                {
                    LevelId second = _levels.ChildB(l);
                    if (!memo.TryGetValue(second.Value, out b)) { stack.Push(second); ready = false; }
                }
                if (!ready) continue;
            }
            stack.Pop();
            memo[l.Value] = kind switch
            {
                LevelKind.Zero => _numbers.Of(Tag.LevelZero),
                LevelKind.Succ => _numbers.Of(Tag.LevelSucc, a),
                LevelKind.Max => _numbers.Of(Tag.LevelMax, a, b),
                LevelKind.IMax => _numbers.Of(Tag.LevelIMax, a, b),
                LevelKind.Param => ParameterNumber(_levels.ParamName(l), positions),
                _ => throw new InvalidOperationException("An export holds no universe metavariable."),
            };
        }
        return memo[root.Value];
    }

    private int ParameterNumber(NameId name, NameId[]? positions)
    {
        int at = positions is null ? -1 : Array.IndexOf(positions, name);
        return at < 0 ? _numbers.Of(Tag.LevelParam, NameNumber(name)) : _numbers.Of(Tag.LevelPosition, at);
    }

    // ---- terms -----------------------------------------------------------------------------

    /// <summary>
    /// The structural number of a term. Binder names and binder annotations are left out: they
    /// say how a term is written and not what it is.
    /// </summary>
    public int TermNumber(ExprId root) => TermNumber(root, null, _levelNumbers, null);

    private int TermNumber(ExprId root, NameId[]? positions, Dictionary<int, int> levelMemo, Dictionary<uint, int>? own)
    {
        // A term without universe parameters has one number whatever the parameters are called.
        bool Shared(ExprId e) => own is null || (_a.Flags(e) & ExprTraits.HasLevelParam) == 0;
        int Known(ExprId e) => Shared(e) ? _terms[e.Value] : own!.GetValueOrDefault(e.Value);

        if (Known(root) is not 0 and int done) return done;
        var stack = new Stack<ExprId>();
        stack.Push(root);
        while (stack.TryPeek(out ExprId e))
        {
            if (Known(e) != 0) { stack.Pop(); continue; }
            ExprKind kind = _a.Kind(e);
            int a = 0, b = 0, c = 0;
            bool ready = true;
            void Need(ExprId child, ref int number)
            {
                number = Known(child);
                if (number != 0) return;
                stack.Push(child);
                ready = false;
            }

            switch (kind)
            {
                case ExprKind.App: Need(_a.AppFn(e), ref a); Need(_a.AppArg(e), ref b); break;
                case ExprKind.Lam:
                case ExprKind.ForallE: Need(_a.BindingDomain(e), ref a); Need(_a.BindingBody(e), ref b); break;
                case ExprKind.LetE: Need(_a.LetType(e), ref a); Need(_a.LetValue(e), ref b); Need(_a.LetBody(e), ref c); break;
                case ExprKind.Proj: Need(_a.ProjExpr(e), ref a); break;
            }
            if (!ready) continue;
            stack.Pop();

            int number;
            switch (kind)
            {
                case ExprKind.BVar: number = _numbers.Of(Tag.BVar, (int)_a.BVarIndex(e)); break;
                case ExprKind.Sort: number = _numbers.Of(Tag.Sort, LevelNumber(_a.SortLevel(e), positions, levelMemo)); break;
                case ExprKind.Const:
                {
                    int list = _numbers.Of(Tag.Empty);
                    foreach (LevelId l in _a.ConstLevels(e)) list = _numbers.Of(Tag.List, list, LevelNumber(l, positions, levelMemo));
                    number = _numbers.Of(Tag.Const, NameNumber(_a.ConstName(e)), list);
                    break;
                }
                case ExprKind.App: number = _numbers.Of(Tag.App, a, b); break;
                case ExprKind.Lam: number = _numbers.Of(Tag.Lam, a, b); break;
                case ExprKind.ForallE: number = _numbers.Of(Tag.Forall, a, b); break;
                case ExprKind.LetE: number = _numbers.Of(Tag.Let, a, b, c); break;
                case ExprKind.Proj: number = _numbers.Of(Tag.Proj, NameNumber(_a.ProjStruct(e)), (int)_a.ProjIndex(e), a); break;
                case ExprKind.Lit:
                {
                    LiteralValue literal = _a.Literal(e);
                    number = literal.Kind == LiteralKind.Str
                        ? _numbers.Of(Tag.StrLit, _numbers.OfText(literal.Str!))
                        : _numbers.Of(Tag.NatLit, _numbers.OfInteger(literal.AsBigInteger()));
                    break;
                }
                default: throw new InvalidOperationException($"An export holds no term of kind {kind}.");
            }
            if (Shared(e)) _terms[e.Value] = number;
            else own!.Add(e.Value, number);
        }
        return Known(root);
    }

    // ---- what a declaration says -------------------------------------------------------------

    /// <summary>
    /// The structural number of everything a declaration says that can bear on the meaning of a
    /// statement. Constants are in it by name, so it does not cover what those say.
    /// </summary>
    /// <remarks>
    /// Left out: the proof of a theorem, because any two proofs of one proposition are equal in
    /// Lean's logic; the reducibility hint of a definition, which only orders the kernel's work;
    /// and the <c>all</c> lists.
    /// </remarks>
    /// <param name="byPosition">Whether universe parameters count by their place and not their name.</param>
    public int ContentNumber(int declaration, bool byPosition)
    {
        int list = _numbers.Of(Tag.Empty);
        void Put(int number) => list = _numbers.Of(Tag.List, list, number);
        void PutName(NameId name) => Put(NameNumber(name));
        NameId[] parameters = [];
        Dictionary<int, int> levelMemo = _levelNumbers;
        Dictionary<uint, int>? own = null;
        void Parameters(NameId[] ps)
        {
            Put(ps.Length);
            if (!byPosition)
            {
                foreach (NameId p in ps) PutName(p);
            }
            else if (own is null || !ps.AsSpan().SequenceEqual(parameters))
            {
                parameters = ps;
                levelMemo = [];
                own = [];
            }
        }
        void Term(ExprId e) => Put(byPosition ? TermNumber(e, parameters, levelMemo, own) : TermNumber(e));

        switch (File.Declarations[declaration])
        {
            case ExportedAxiom ax:
                Put(Tag.Axiom); PutName(ax.Name); Parameters(ax.LevelParams); Term(ax.Type); Put(ax.IsUnsafe ? 1 : 0);
                break;
            case ExportedDefinition def:
                Put(Tag.Definition); PutName(def.Name); Parameters(def.LevelParams); Term(def.Type); Term(def.Value); Put((int)def.Safety);
                break;
            case ExportedTheorem thm:
                Put(Tag.Theorem); PutName(thm.Name); Parameters(thm.LevelParams); Term(thm.Type);
                break;
            case ExportedOpaque op:
                Put(Tag.Opaque); PutName(op.Name); Parameters(op.LevelParams); Term(op.Type); Term(op.Value); Put(op.IsUnsafe ? 1 : 0);
                break;
            case ExportedQuot q:
                Put(Tag.Quot); PutName(q.Name); Parameters(q.LevelParams); Term(q.Type); Put((int)q.Kind);
                break;
            case ExportedInductive family:
                // Every list has its length in front, so no two records give one sequence.
                Put(Tag.Inductive); Put(family.Types.Length); Put(family.Ctors.Length); Put(family.Recs.Length);
                foreach (InductiveType t in family.Types)
                {
                    Put(Tag.Type); PutName(t.Name); Parameters(t.LevelParams); Term(t.Type);
                    Put((int)t.NumParams); Put((int)t.NumIndices); Put((int)t.NumNested);
                    Put((t.IsRec ? 1 : 0) | (t.IsUnsafe ? 2 : 0) | (t.IsReflexive ? 4 : 0));
                    Put(t.Features is not { } f ? -1
                        : (f.Impredicative ? 1 : 0) | (f.K ? 2 : 0) | (f.Projections ? 4 : 0) | (f.Eta ? 8 : 0) | (f.LargeElim ? 16 : 0));
                    Put(t.Ctors.Length);
                    foreach (NameId c in t.Ctors) PutName(c);
                }
                foreach (ConstructorInfo c in family.Ctors)
                {
                    Put(Tag.Constructor); PutName(c.Name); Parameters(c.LevelParams); Term(c.Type); PutName(c.Induct);
                    Put((int)c.Cidx); Put((int)c.NumParams); Put((int)c.NumFields); Put(c.IsUnsafe ? 1 : 0);
                }
                foreach (RecursorInfo r in family.Recs)
                {
                    Put(Tag.Recursor); PutName(r.Name); Parameters(r.LevelParams); Term(r.Type);
                    Put((int)r.NumParams); Put((int)r.NumIndices); Put((int)r.NumMotives); Put((int)r.NumMinors);
                    Put((r.K ? 1 : 0) | (r.IsUnsafe ? 2 : 0));
                    Put(r.Rules.Length);
                    foreach (RecursorRule rule in r.Rules)
                    {
                        Put(Tag.Rule); PutName(rule.Ctor); Put((int)rule.NFields); Term(rule.Rhs);
                    }
                }
                break;
        }
        return list;
    }

    /// <summary>The structural number of a constant's type, its universe parameters by position.</summary>
    public int StatementNumber(Constant constant)
        => _numbers.Of(Tag.List, constant.LevelParams.Length,
            constant.LevelParams.Length == 0 ? TermNumber(constant.Type) : TermNumber(constant.Type, constant.LevelParams, [], []));

    // ---- which constants a declaration names ---------------------------------------------------

    /// <summary>
    /// The structural names of the constants the terms name, each once. A projection names its
    /// structure. With <paramref name="literals"/>, a literal names the constants the kernel gives
    /// it a type and a meaning by, which no term need mention.
    /// </summary>
    private int[] Named(ReadOnlySpan<ExprId> roots, bool literals)
    {
        _walk++;
        var found = new List<int>();
        var stack = new Stack<ExprId>();
        bool nat = false, text = false;
        void Name(NameId name)
        {
            if (_nameSeen[name.Value] == _walk) return;
            _nameSeen[name.Value] = _walk;
            found.Add(NameNumber(name));
        }

        foreach (ExprId root in roots) stack.Push(root);
        while (stack.TryPop(out ExprId e))
        {
            if (_termSeen[e.Value] == _walk) continue;
            _termSeen[e.Value] = _walk;
            switch (_a.Kind(e))
            {
                case ExprKind.Const: Name(_a.ConstName(e)); break;
                case ExprKind.App: stack.Push(_a.AppFn(e)); stack.Push(_a.AppArg(e)); break;
                case ExprKind.Lam:
                case ExprKind.ForallE: stack.Push(_a.BindingDomain(e)); stack.Push(_a.BindingBody(e)); break;
                case ExprKind.LetE: stack.Push(_a.LetType(e)); stack.Push(_a.LetValue(e)); stack.Push(_a.LetBody(e)); break;
                case ExprKind.Proj:
                    // Lean's #print axioms does not follow the structure's name, so only the
                    // walk for meaning does.
                    if (literals) Name(_a.ProjStruct(e));
                    stack.Push(_a.ProjExpr(e));
                    break;
                case ExprKind.Lit:
                    if (_a.Literal(e).Kind == LiteralKind.Str) text = true; else nat = true;
                    break;
            }
        }
        if (literals)
        {
            if (nat || text) AddBuiltin(found, "Nat");
            if (text)
            {
                AddBuiltin(found, "String");
                AddBuiltin(found, "Char");
                AddBuiltin(found, "Char", "ofNat");
                AddBuiltin(found, "String", "ofList");
                AddBuiltin(found, "List", "nil");
                AddBuiltin(found, "List", "cons");
                if (LeanProfile.Renovated)
                {
                    AddBuiltin(found, "ByteArray", "mk");
                    AddBuiltin(found, "Array", "mk");
                    AddBuiltin(found, "UInt8", "ofNat");
                }
            }
        }
        return [.. found];
    }

    private void AddBuiltin(List<int> found, params ReadOnlySpan<string> parts)
    {
        int name = 0;
        foreach (string part in parts) name = _numbers.Of(Tag.NameText, name, _numbers.OfText(part));
        if (!found.Contains(name)) found.Add(name);
    }

    /// <summary>
    /// The constants the meaning of a declaration rests on directly: those named by the terms
    /// <see cref="ContentNumber"/> covers.
    /// </summary>
    public int[] MeaningOf(int declaration) => File.Declarations[declaration] switch
    {
        ExportedAxiom ax => Named([ax.Type], literals: true),
        ExportedDefinition def => Named([def.Type, def.Value], literals: true),
        ExportedTheorem thm => Named([thm.Type], literals: true),
        ExportedOpaque op => Named([op.Type, op.Value], literals: true),
        ExportedQuot q => Named([q.Type], literals: true),
        ExportedInductive family => Named([.. FamilyTerms(family)], literals: true),
        _ => [],
    };

    /// <summary>
    /// The constants every term of a declaration names, a theorem's proof included, and those a
    /// literal in them stands on: what the gate's fingerprint of the declaration covers.
    /// </summary>
    public int[] EverythingNamedBy(int declaration) => File.Declarations[declaration] is ExportedTheorem thm
        ? Named([thm.Type, thm.Value], literals: true)
        : MeaningOf(declaration);

    private static List<ExprId> FamilyTerms(ExportedInductive family)
    {
        var terms = new List<ExprId>();
        foreach (InductiveType t in family.Types) terms.Add(t.Type);
        foreach (ConstructorInfo c in family.Ctors) terms.Add(c.Type);
        foreach (RecursorInfo r in family.Recs)
        {
            terms.Add(r.Type);
            foreach (RecursorRule rule in r.Rules) terms.Add(rule.Rhs);
        }
        return terms;
    }

    // ---- axioms ----------------------------------------------------------------------------

    /// <summary>
    /// The axioms each constant rests on, by the edges of Lean's <c>#print axioms</c> (see
    /// <see cref="AxiomDependencies"/>), for the constants reachable from the ones given.
    /// The result maps a constant to a sorted array of structural names; equal sets are one array.
    /// </summary>
    public Dictionary<int, int[]> AxiomsOf(IEnumerable<int> roots)
    {
        var done = new Dictionary<int, int[]>();
        var sets = new Dictionary<int[], int[]>(new SameNames());
        int[] none = [];
        sets.Add(none, none);

        // Tarjan's algorithm with its own stack. A family and its constructors are a cycle.
        var order = new Dictionary<int, (int Index, int Low)>();
        var component = new Stack<int>();
        var frames = new Stack<(int Node, int[] Next, int At)>();
        int counter = 0;
        void Enter(int node)
        {
            order[node] = (counter, counter);
            counter++;
            component.Push(node);
            frames.Push((node, AxiomEdges(node), 0));
        }

        foreach (int root in roots)
        {
            if (done.ContainsKey(root)) continue;
            Enter(root);
            while (frames.TryPop(out (int Node, int[] Next, int At) frame))
            {
                (int node, int[] next, int at) = frame;
                (int index, int low) = order[node];
                if (at < next.Length)
                {
                    frames.Push((node, next, at + 1));
                    int to = next[at];
                    if (done.ContainsKey(to)) continue;
                    // Entered and not done means still on the component stack.
                    if (order.TryGetValue(to, out (int Index, int Low) seen)) order[node] = (index, Math.Min(low, seen.Index));
                    else Enter(to);
                    continue;
                }
                if (frames.TryPeek(out (int Node, int[] Next, int At) parent) && low != index)
                {
                    (int parentIndex, int parentLow) = order[parent.Node];
                    order[parent.Node] = (parentIndex, Math.Min(parentLow, low));
                }
                if (low != index) continue;

                var members = new List<int>();
                int member;
                do members.Add(member = component.Pop()); while (member != node);
                int[] all = none;
                HashSet<int>? union = null;
                void Join(int[] more)
                {
                    if (more.Length == 0 || ReferenceEquals(more, all)) return;
                    if (all.Length == 0 && union is null) { all = more; return; }
                    union ??= [.. all];
                    union.UnionWith(more);
                }
                foreach (int m in members)
                {
                    if (Constants[m].Kind == ConstantKind.Axiom) Join([NameNumber(Constants[m].Name)]);
                    foreach (int to in AxiomEdges(m))
                        if (done.TryGetValue(to, out int[]? theirs)) Join(theirs);
                }
                if (union is not null)
                {
                    all = [.. union];
                    Array.Sort(all);
                }
                if (sets.TryGetValue(all, out int[]? same)) all = same;
                else sets.Add(all, all);
                foreach (int m in members)
                {
                    done[m] = all;
                    order.Remove(m);
                    _axiomEdges.Remove(m);
                }
            }
        }
        return done;
    }

    private readonly Dictionary<int, int[]> _axiomEdges = [];

    /// <summary>
    /// Those of some missing theorems that served the proof of another theorem: of one that is
    /// present, or of a missing one that is not itself among them. The rest served no theorem, so
    /// that a missing theorem always leaves at least one that is missed.
    /// </summary>
    /// <param name="missing">In file order, in which a theorem comes after what it uses.</param>
    public HashSet<int> LemmasAmong(IReadOnlyList<int> missing, IEnumerable<int> present)
    {
        var reached = new HashSet<int>();
        var stack = new Stack<int>();
        void Walk(int root)
        {
            stack.Push(root);
            while (stack.TryPop(out int at))
                foreach (int next in AxiomEdges(at))
                    if (reached.Add(next)) stack.Push(next);
        }
        var lemmas = new HashSet<int>();
        if (missing.Count == 0) return lemmas;
        foreach (int p in present) Walk(p);
        for (int i = missing.Count - 1; i >= 0; i--)
        {
            if (reached.Contains(missing[i])) lemmas.Add(missing[i]);
            else Walk(missing[i]);
        }
        return lemmas;
    }

    private int[] AxiomEdges(int constant)
    {
        if (_axiomEdges.TryGetValue(constant, out int[]? known)) return known;
        Constant c = Constants[constant];
        int[] names;
        switch (File.Declarations[c.Declaration])
        {
            case ExportedQuot: names = []; break;
            case ExportedDefinition def: names = Named([def.Type, def.Value], literals: false); break;
            case ExportedTheorem thm: names = Named([thm.Type, thm.Value], literals: false); break;
            case ExportedOpaque op: names = Named([op.Type, op.Value], literals: false); break;
            case ExportedInductive family when c.Kind == ConstantKind.Inductive:
                names = Named([c.Type], literals: false);
                foreach (InductiveType t in family.Types)
                    if (t.Name == c.Name) names = [.. names, .. Array.ConvertAll(t.Ctors, NameNumber)];
                break;
            default: names = Named([c.Type], literals: false); break;
        }
        var edges = new List<int>(names.Length);
        foreach (int name in names)
        {
            if (Find(name) is not (>= 0 and int to)) continue;
            edges.Add(to);
        }
        return _axiomEdges[constant] = [.. edges];
    }

    private sealed class SameNames : IEqualityComparer<int[]>
    {
        public bool Equals(int[]? x, int[]? y) => x.AsSpan().SequenceEqual(y);

        public int GetHashCode(int[] names)
        {
            var hash = new HashCode();
            foreach (int name in names) hash.Add(name);
            return hash.ToHashCode();
        }
    }
}
