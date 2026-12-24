// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Diesis.Cli;
using Diesis.Cli.Why;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The counts of <c>--why</c> against the plain way to get them: take a declaration out, look again
/// at what can be reached, and count. The graphs are random, inductive cycles included, and are not
/// checked by the kernel, so that their shape is free.
/// </summary>
public class WhyGraphTests
{
    // ---- the dominator tree alone, on graphs of any shape ----------------------------------------

    [Fact]
    public void A_node_dominates_exactly_what_cannot_be_reached_without_it()
    {
        var random = new Random(1979);
        for (int round = 0; round < 3_000; round++)
        {
            int n = random.Next(1, 14);
            int edges = random.Next(0, n * 3);
            var next = new List<int>[n];
            var before = new List<int>[n];
            for (int i = 0; i < n; i++) (next[i], before[i]) = ([], []);
            for (int e = 0; e < edges; e++)
            {
                int from = random.Next(n), to = random.Next(n);
                next[from].Add(to);
                before[to].Add(from);
            }
            (int[] start, int[] flat) = Flat(next);
            (int[] into, int[] flatBefore) = Flat(before);

            var tree = new DominatorTree(start, flat, into, flatBefore);

            bool[] all = Reach(next, -1);
            Assert.Equal(all.Count(r => r), tree.Order.Length);
            int[] sum = tree.Sum(Enumerable.Repeat(1, n).ToArray());
            for (int x = 0; x < n; x++)
            {
                if (!all[x]) { Assert.Equal(-1, tree.Parent[x]); continue; }
                bool[] left = Reach(next, x);
                for (int t = 0; t < n; t++)
                    if (all[t]) Assert.Equal(!left[t], tree.Dominates(x, t));
                Assert.Equal(all.Count(r => r) - left.Count(r => r), sum[x]);
                if (x == 0) { Assert.Equal(-1, tree.Parent[x]); continue; }
                // The nearest one: it is dominated by every other dominator.
                int nearest = tree.Parent[x];
                Assert.True(nearest != x && tree.Dominates(nearest, x));
                for (int d = 0; d < n; d++)
                    if (all[d] && d != x && tree.Dominates(d, x)) Assert.True(tree.Dominates(d, nearest));
            }
        }
    }

    [Fact]
    public void A_chain_of_a_million_nodes_needs_no_deep_stack()
    {
        const int n = 1_000_000;
        int[] start = [.. Enumerable.Range(0, n).Select(i => i), n - 1];
        int[] next = [.. Enumerable.Range(1, n - 1)];
        int[] into = [0, .. Enumerable.Range(0, n)];
        int[] before = [.. Enumerable.Range(0, n - 1)];

        var tree = new DominatorTree(start, next, into, before);

        Assert.Equal(n - 2, tree.Parent[n - 1]);
        Assert.True(tree.Dominates(1, n - 1));
        Assert.Equal(n, tree.Sum(Enumerable.Repeat(1, n).ToArray())[0]);
    }

    private static (int[] Start, int[] Flat) Flat(List<int>[] lists)
    {
        var start = new int[lists.Length + 1];
        for (int i = 0; i < lists.Length; i++) start[i + 1] = start[i] + lists[i].Count;
        return (start, [.. lists.SelectMany(l => l)]);
    }

    private static bool[] Reach(List<int>[] next, int without)
    {
        var seen = new bool[next.Length];
        if (without == 0) return seen;
        var stack = new Stack<int>([0]);
        seen[0] = true;
        while (stack.TryPop(out int at))
            foreach (int to in next[at])
                if (to != without && !seen[to]) { seen[to] = true; stack.Push(to); }
        return seen;
    }

    // ---- everything the report counts, on random libraries ---------------------------------------------

    /// <summary>A library of declarations that name one another at random, and never checked.</summary>
    private sealed class RandomLibrary
    {
        private readonly Random _random;
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        private readonly ExprArena _a;
        private readonly List<ExportedDeclaration> _declarations = [];
        private readonly List<NameId> _declared = [];
        private int _count;

        public RandomLibrary(int seed, int declarations)
        {
            _random = new Random(seed);
            _a = new ExprArena(_levels);
            int subject = _random.Next(Math.Min(4, declarations));
            for (int i = 0; i < declarations; i++) Declare(i == subject);
            File = new ExportFile(new ExportMetadata("", "", "", "", ""), _names, _levels, _a, _declarations);
            Constructors = AxiomDependencies.ConstructorsOf(File);
        }

        public ExportFile File { get; }
        public NameId Subject { get; private set; }
        public Dictionary<int, NameId[]> Constructors { get; }
        public IReadOnlyList<NameId> Declared => _declared;

        /// <summary>What was put into each constant, by where. The oracle's edges.</summary>
        public Dictionary<int, List<(int To, NamedIn Where)>> Named { get; } = [];

        private NameId Fresh(string kind) => _names.Str(NameId.Anonymous, $"{kind}{_count++}");

        private ExprId Term(NameId owner, NamedIn where, NameId[] mayName)
        {
            ExprId sort = _a.Sort(LevelArena.Zero), e = sort;
            int uses = mayName.Length == 0 ? 0 : _random.Next(4);
            for (int i = 0; i < uses; i++)
            {
                NameId n = mayName[_random.Next(mayName.Length)];
                Named[owner.Value].Add((n.Value, where));
                ExprId c = _a.Const(n, []);
                e = _random.Next(6) switch
                {
                    0 => _a.App(c, e),
                    1 => _a.App(e, c),
                    2 => _a.Lam(NameId.Anonymous, c, e),
                    3 => _a.Forall(NameId.Anonymous, e, c),
                    4 => _a.Let(NameId.Anonymous, sort, e, c),
                    _ => _a.App(_a.Proj(n, 0, c), _a.App(e, e)),
                };
            }
            // A projection names its structure, which Lean's rule does not follow.
            return _declared.Count > 0 && _random.Next(5) == 0 ? _a.Proj(_declared[_random.Next(_declared.Count)], 0, e) : e;
        }

        private NameId New(string kind)
        {
            NameId name = Fresh(kind);
            Named.Add(name.Value, []);
            return name;
        }

        private void Declare(bool subject)
        {
            int kind = subject ? _random.Next(2) == 0 ? 0 : 6 : _random.Next(1, 12);
            NameId[] before = [.. _declared];
            switch (kind)
            {
                case 0 or 1:
                {
                    NameId n = New("axiom");
                    if (subject) Subject = n;
                    _declarations.Add(new ExportedAxiom(n, [], Term(n, NamedIn.Type, before), false));
                    _declared.Add(n);
                    break;
                }
                case 2:
                {
                    NameId n = New("opaque");
                    _declarations.Add(new ExportedOpaque(n, [], Term(n, NamedIn.Type, before), Term(n, NamedIn.Value, before), false, [n]));
                    _declared.Add(n);
                    break;
                }
                case 3:
                {
                    NameId n = New("quot");
                    _declarations.Add(new ExportedQuot(n, [], Term(n, NamedIn.Type, before), QuotKind.Type));
                    Named[n.Value].Clear();
                    _declared.Add(n);
                    break;
                }
                case 4 or 5:
                {
                    NameId n = New("def");
                    _declarations.Add(new ExportedDefinition(n, [], Term(n, NamedIn.Type, before), Term(n, NamedIn.Value, before),
                        ReducibilityHint.Abbrev, DefinitionSafety.Safe, [n]));
                    _declared.Add(n);
                    break;
                }
                case 6 or 7: DeclareFamily(before, subject); break;
                default:
                {
                    NameId n = New("theorem");
                    _declarations.Add(new ExportedTheorem(n, [], Term(n, NamedIn.Type, before), Term(n, NamedIn.Value, before), [n]));
                    _declared.Add(n);
                    break;
                }
            }
        }

        private void DeclareFamily(NameId[] before, bool subject)
        {
            NameId[] types = [.. Enumerable.Range(0, _random.Next(1, 4)).Select(_ => New("type"))];
            NameId[][] ctors = [.. types.Select(_ => Enumerable.Range(0, _random.Next(4)).Select(_ => New("ctor")).ToArray())];
            NameId[] recs = [.. types.Select(_ => New("rec"))];
            NameId[] all = [.. ctors.SelectMany(c => c)];
            if (subject) Subject = _random.Next(3) switch { 0 when all.Length > 0 => all[^1], 1 => recs[0], _ => types[0] };
            InductiveType[] t = [.. types.Select((n, i) => new InductiveType(n, [], Term(n, NamedIn.Type, before), 0, 0, types, ctors[i], 0, false, false, false))];
            NameId[] inConstructors = [.. before, .. types, .. types, .. types];
            var c = new List<ConstructorInfo>();
            for (int i = 0; i < types.Length; i++)
            {
                foreach (NameId n in ctors[i])
                {
                    Named[types[i].Value].Add((n.Value, NamedIn.Constructors));
                    c.Add(new ConstructorInfo(n, [], Term(n, NamedIn.Type, inConstructors), types[i], 0, 0, 0, false));
                }
            }
            NameId[] inRecursors = [.. before, .. types, .. all];
            RecursorInfo[] r = [.. recs.Select(n => new RecursorInfo(n, [], Term(n, NamedIn.Type, inRecursors), types, 0, 0, 1, 0, [], false, false))];
            _declarations.Add(new ExportedInductive(t, [.. c], r));
            _declared.AddRange([.. types, .. all, .. recs]);
        }

        /// <summary>The environment the kernel would have, with one constant left out if asked.</summary>
        public Env Environment(NameId? without = null)
        {
            var env = new Env();
            void Add(ConstantKind kind, NameId name, ExprId type, ExprId? value = null)
            {
                if (name != without) env.Add(new ConstantInfo(kind, name, [], type, value, ReducibilityKind.Regular, 0));
            }
            foreach (ExportedDeclaration d in _declarations)
            {
                switch (d)
                {
                    case ExportedAxiom x: Add(ConstantKind.Axiom, x.Name, x.Type); break;
                    case ExportedOpaque x: Add(ConstantKind.Opaque, x.Name, x.Type, x.Value); break;
                    case ExportedQuot x: Add(ConstantKind.Quot, x.Name, x.Type); break;
                    case ExportedDefinition x: Add(ConstantKind.Definition, x.Name, x.Type, x.Value); break;
                    case ExportedTheorem x: Add(ConstantKind.Theorem, x.Name, x.Type, x.Value); break;
                    case ExportedInductive f:
                        foreach (InductiveType t in f.Types) Add(ConstantKind.Inductive, t.Name, t.Type);
                        foreach (ConstructorInfo c in f.Ctors) Add(ConstantKind.Constructor, c.Name, c.Type);
                        foreach (RecursorInfo r in f.Recs) Add(ConstantKind.Recursor, r.Name, r.Type);
                        break;
                }
            }
            return env;
        }

        /// <summary>The constants that lead to <paramref name="goal"/>, by the plainest search there is.</summary>
        /// <param name="ignored">An edge to leave out.</param>
        /// <param name="closed">A constant no path may pass.</param>
        public HashSet<int> Leading(int goal, (int From, int To)? ignored = null, int? closed = null)
        {
            var leading = new HashSet<int> { goal };
            bool more = true;
            while (more)
            {
                more = false;
                foreach ((int from, List<(int To, NamedIn Where)> named) in Named)
                    if (from != closed && !leading.Contains(from)
                        && named.Exists(e => leading.Contains(e.To) && (from, e.To) != ignored))
                        more |= leading.Add(from);
            }
            leading.Remove(goal);
            return leading;
        }
    }

    [Theory]
    [InlineData(8, 1, 200)]
    [InlineData(25, 1, 100)]
    [InlineData(25, 4, 50)]
    [InlineData(60, 1, 25)]
    public void Every_number_is_what_removal_and_a_fresh_count_give(int declarations, int jobs, int libraries)
    {
        int cyclesSeen = 0, axiomSubjects = 0;
        for (int seed = 0; seed < libraries; seed++)
        {
            var library = new RandomLibrary(seed * 31 + declarations, declarations);
            Env env = library.Environment();
            int subject = library.Subject.Value;
            bool isAxiom = env.Get(library.Subject).Kind == ConstantKind.Axiom;
            bool IsTheorem(int name) => env.Get(new NameId(name)).Kind == ConstantKind.Theorem;

            var graph = new DependentGraph(library.File, env, env.Get(library.Subject), jobs, null);
            var dependents = new Dependents(graph);

            // Who rests on it at all, and by which edges.
            HashSet<int> resting = library.Leading(subject);
            Assert.Equal(resting.Order(), Enumerable.Range(1, graph.Count - 1).Select(i => graph[i].Name.Value).Order());
            for (int node = 1; node < graph.Count; node++)
            {
                var expected = library.Named[graph[node].Name.Value].Where(e => e.To == subject || resting.Contains(e.To))
                    .GroupBy(e => e.To).ToDictionary(g => g.Key, g => g.Aggregate(NamedIn.None, (all, e) => all | e.Where));
                var found = new Dictionary<int, NamedIn>();
                for (int i = 0; i < graph.Named(node).Length; i++) found.Add(graph[graph.Named(node)[i]].Name.Value, graph.NamedWhere(node)[i]);
                Assert.Equal(expected.OrderBy(e => e.Key), found.OrderBy(e => e.Key));
            }
            Assert.Equal(resting.Count(IsTheorem), dependents.Theorems);

            // The entries: their own use alone taken out.
            int[] entries = [.. resting.Where(n => library.Named[n].Exists(e => e.To == subject))];
            List<Worth> ranked = dependents.RankEntries(int.MaxValue);
            Assert.Equal(entries.Order(), ranked.Select(w => graph[w.Node].Name.Value).Order());
            foreach (Worth w in ranked)
            {
                int name = graph[w.Node].Name.Value;
                HashSet<int> left = library.Leading(subject, ignored: (name, subject));
                Assert.Equal(resting.Count(IsTheorem) - left.Count(IsTheorem), w.Frees);
                Assert.Equal(left.Contains(name), dependents.RestsOtherwise(w.Node));
            }
            Assert.Equal(ranked.Sum(w => w.Frees), dependents.FreedByOneUse);

            // Those that pass it on: the declaration taken out as a whole.
            List<Worth> passed = dependents.RankPassedOn(int.MaxValue, out int count);
            Assert.Equal(passed.Count, count);
            var listed = passed.ToDictionary(w => graph[w.Node].Name.Value);
            var axioms = isAxiom ? new AxiomDependencies(env, library.File.Exprs, library.Constructors) : null;
            foreach (int name in resting)
            {
                HashSet<int> left = library.Leading(subject, closed: name);
                int freed = resting.Count(IsTheorem) - left.Count(IsTheorem);
                bool other = resting.Any(n => n != name && IsTheorem(n) && !left.Contains(n));
                int node = graph.Find(new NameId(name));
                bool entryAlone = dependents.IsEntry(node) && !dependents.RestsOtherwise(node);
                Assert.Equal(other && !entryAlone, listed.ContainsKey(name));
                if (listed.TryGetValue(name, out Worth w)) Assert.Equal(freed, w.Frees);

                if (axioms is null) continue;
                // The same with the gate's own code, in an environment without the declaration.
                Assert.Contains(library.Subject, axioms.Of(new NameId(name)));
                var without = new AxiomDependencies(library.Environment(new NameId(name)), library.File.Exprs, library.Constructors);
                Assert.Equal(left.Count(IsTheorem),
                    library.Declared.Count(d => d.Value != name && IsTheorem(d.Value) && without.Of(d).Contains(library.Subject)));
            }

            // Theorems above, whichever other ways they have.
            foreach (Worth w in ranked.Concat(passed))
            {
                int name = graph[w.Node].Name.Value;
                HashSet<int> above = library.Leading(name, closed: subject);
                Assert.Equal(above.Count(IsTheorem) + (IsTheorem(name) ? 1 : 0), w.Above);
            }

            // One target after another: a path that exists, no longer than any, and what is on all of them.
            for (int node = 1; node < graph.Count; node++)
            {
                List<(int Node, NamedIn NamesNext)> path = dependents.PathFrom(node);
                Assert.Equal((node, 0), (path[0].Node, path[^1].Node));
                for (int i = 0; i + 1 < path.Count; i++)
                    Assert.True(path[i].NamesNext != NamedIn.None && library.Named[graph[path[i].Node].Name.Value]
                        .Exists(e => e.To == graph[path[i + 1].Node].Name.Value && (path[i].NamesNext & e.Where) != 0));
                Assert.Equal(Distance(library, graph[node].Name.Value, subject), path.Count - 1);
                int[] every = [.. resting.Where(n => n != graph[node].Name.Value && !library.Leading(subject, closed: n).Contains(graph[node].Name.Value))];
                Assert.Equal(every.Order(), dependents.OnEveryPathFrom(node).Select(n => graph[n].Name.Value).Order());
                int[] uses = [.. entries.Where(e => e == graph[node].Name.Value || library.Leading(e, closed: subject).Contains(graph[node].Name.Value))];
                Assert.Equal(uses.Order(), dependents.EntriesUnder(node).Select(n => graph[n].Name.Value).Order());

                bool typeRests = library.Named[graph[node].Name.Value].Exists(e => (e.Where & NamedIn.Type) != 0
                    && (e.To == subject || library.Leading(subject, closed: graph[node].Name.Value).Contains(e.To)));
                Assert.Equal(typeRests, dependents.InType(node));
            }
            if (isAxiom) axiomSubjects++;
            if (resting.Any(n => env.Get(new NameId(n)).Kind == ConstantKind.Constructor)) cyclesSeen++;

            // A short list is the beginning of the long one.
            Assert.Equal(ranked.Take(3), dependents.RankEntries(3));
            Assert.Equal(passed.Take(3), dependents.RankPassedOn(3, out _));
        }
        // The graphs must hold what the test is about.
        Assert.True(cyclesSeen >= 5, $"{cyclesSeen} graphs with a constructor that rests on the subject");
        Assert.True(axiomSubjects >= 5, $"{axiomSubjects} graphs about an axiom");
    }

    private static int Distance(RandomLibrary library, int from, int to)
    {
        var distance = new Dictionary<int, int> { [from] = 0 };
        var queue = new Queue<int>([from]);
        while (queue.TryDequeue(out int at))
        {
            if (at == to) return distance[at];
            foreach ((int next, _) in library.Named[at])
                if (distance.TryAdd(next, distance[at] + 1)) queue.Enqueue(next);
        }
        return -1;
    }

    /// <summary>An axiom and theorems about nothing whose proofs are given as terms.</summary>
    private sealed class Theorems
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        private readonly List<ExportedDeclaration> _declarations = [];
        private readonly Env _env = new();

        public Theorems()
        {
            Terms = new ExprArena(_levels);
            Nothing = Terms.Sort(LevelArena.Zero);
            Axiom = Name("ax");
            _declarations.Add(new ExportedAxiom(Axiom, [], Nothing, false));
            _env.Add(new ConstantInfo(ConstantKind.Axiom, Axiom, [], Nothing, null, ReducibilityKind.Regular, 0));
        }

        public ExprArena Terms { get; }
        public ExprId Nothing { get; }
        public NameId Axiom { get; }

        public NameId Name(string text) => _names.Str(NameId.Anonymous, text);
        public ExprId Use(NameId name) => Terms.Const(name, []);

        public NameId Add(string text, ExprId proof)
        {
            NameId name = Name(text);
            _declarations.Add(new ExportedTheorem(name, [], Nothing, proof, [name]));
            _env.Add(new ConstantInfo(ConstantKind.Theorem, name, [], Nothing, proof, ReducibilityKind.Regular, 0));
            return name;
        }

        public DependentGraph Graph() => new(
            new ExportFile(new ExportMetadata("", "", "", "", ""), _names, _levels, Terms, _declarations), _env, _env.Get(Axiom), 1, null);
    }

    [Fact]
    public void More_than_64_entries_are_counted_like_a_few()
    {
        // 100 theorems name the axiom. Of the 100 above them, the i-th names the first i.
        var library = new Theorems();
        NameId[] low = [.. Enumerable.Range(0, 100).Select(i => library.Add($"low{i}", library.Use(library.Axiom)))];
        ExprId all = library.Nothing;
        for (int i = 0; i < 100; i++) library.Add($"high{i}", all = library.Terms.App(all, library.Use(low[i])));

        List<Worth> ranked = new Dependents(library.Graph()).RankEntries(int.MaxValue);

        // low0 alone holds high0; every other theorem above needs several.
        Assert.Equal([2, .. Enumerable.Repeat(1, 99)], ranked.Select(w => w.Frees));
        Assert.Equal(Enumerable.Range(0, 100).Select(i => 101 - i), ranked.Select(w => w.Above));
    }

    [Fact]
    public void A_term_stored_before_what_it_names_is_declared_is_not_taken_for_clean()
    {
        // The proof of the first theorem is stored last, after terms that name the two others.
        var library = new Theorems();
        ExprId useLow = library.Use(library.Name("low")), useAxiom = library.Use(library.Axiom);
        ExprId twice = library.Terms.App(useLow, useLow);
        library.Add("first", library.Terms.App(library.Nothing, library.Nothing));
        library.Add("low", useAxiom);
        NameId high = library.Add("high", twice);

        DependentGraph graph = library.Graph();

        Assert.Equal(3, graph.Count);
        Assert.Equal([1], graph.Named(graph.Find(high)).ToArray());
    }

    [Fact]
    public void A_long_chain_and_a_deep_term_need_no_deep_stack()
    {
        var library = new Theorems();
        ExprId proof = library.Use(library.Axiom);
        for (int i = 0; i < 200_000; i++) proof = library.Terms.App(library.Nothing, proof);
        NameId last = library.Add("t0", proof);
        for (int i = 1; i <= 200_000; i++) last = library.Add($"t{i}", library.Use(last));

        DependentGraph graph = library.Graph();
        var dependents = new Dependents(graph);

        Assert.Equal(200_001, dependents.FreedByOneUse);
        Assert.Equal(200_002, dependents.PathFrom(graph.Find(last)).Count);
        Assert.Equal(200_000, dependents.RankPassedOn(1, out int count)[0].Above);
        Assert.Equal(199_999, count);
    }
}
