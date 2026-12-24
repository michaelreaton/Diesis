// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.ExceptionServices;
using System.Runtime.InteropServices;
using System.Threading.Tasks;
using Diesis.Load;

namespace Diesis.Cli.Why;

/// <summary>Where a constant names another.</summary>
[Flags]
internal enum NamedIn : byte
{
    None = 0,
    Type = 1,

    /// <summary>In the value of a definition or opaque constant, or in the proof of a theorem.</summary>
    Value = 2,

    /// <summary>It is an inductive type and the other is its constructor.</summary>
    Constructors = 4,
}

/// <summary>
/// The constants of an accepted export that rest on one constant, the subject, and which of them
/// names which, by the edges of <see cref="AxiomDependencies.Follow"/>.
/// </summary>
/// <remarks>
/// Node 0 is the subject and the others follow in file order. Only what rests on the subject has
/// a node, so the rest of a library costs one look at each of its terms. In an accepted file a
/// constant is declared before it is used, apart from the members of an inductive declaration.
/// No walk recurses.
/// </remarks>
internal sealed class DependentGraph
{
    private const byte Clean = 1;   // the term names nothing that rests on the subject
    private const byte Leads = 2;   // it does
    private const int Without = -1;

    private readonly Env _env;
    private readonly ExprArena _a;
    private readonly Dictionary<int, NameId[]> _constructors;
    private readonly int[] _nodeOf;  // by name: 0 until settled, then Without or the node plus one
    private byte[] _marks;           // by term: 0 until settled
    private uint _scanned;
    private readonly Stack<uint> _stack = new();

    private readonly List<ConstantInfo> _constants = [];
    private readonly int[] _start;
    private readonly int[] _next;
    private readonly NamedIn[] _parts;

    /// <param name="jobs">How many threads may look for edges. The graph is the same for any number.</param>
    public DependentGraph(ExportFile file, Env env, ConstantInfo subject, int jobs, IResourceBudget? budget)
    {
        _env = env;
        _a = file.Exprs;
        _constructors = AxiomDependencies.ConstructorsOf(file);
        _marks = new byte[_a.Count];
        _nodeOf = new int[file.Names.Count];
        AddNode(subject);
        for (int i = 0; i < file.Declarations.Count; i++)
        {
            budget?.Check("following dependencies", i);
            ExportedDeclaration d = file.Declarations[i];
            ScanTo(LastTermOf(d));
            if (d is ExportedInductive family) SettleFamily(family);
            else Settle(d.Name);
        }

        (_start, _next, _parts) = AllEdges(jobs);
        _marks = [];
        (UserStart, UserNodes) = Reversed();
    }

    public int Count => _constants.Count;

    public ConstantInfo this[int node] => _constants[node];

    /// <summary>The node of a constant, or -1 when it does not rest on the subject.</summary>
    public int Find(NameId name) => (uint)name.Value < (uint)_nodeOf.Length && _nodeOf[name.Value] > 0 ? _nodeOf[name.Value] - 1 : -1;

    /// <summary>The nodes a node names, each once. The subject's own are left out.</summary>
    public ReadOnlySpan<int> Named(int node) => _next.AsSpan(_start[node].._start[node + 1]);

    /// <summary>For each of <see cref="Named"/>, where it is named.</summary>
    public ReadOnlySpan<NamedIn> NamedWhere(int node) => _parts.AsSpan(_start[node].._start[node + 1]);

    /// <summary>Every edge in compressed form: those of node n are at <c>[start[n]..start[n + 1]]</c>.</summary>
    public ReadOnlySpan<int> NamedStart => _start;
    public ReadOnlySpan<int> NamedNodes => _next;

    /// <summary>The same edges the other way round: which nodes name a node, in file order.</summary>
    public int[] UserStart { get; }
    public int[] UserNodes { get; }

    // ---- which constants rest on the subject ---------------------------------------------------

    private void AddNode(ConstantInfo c)
    {
        _constants.Add(c);
        _nodeOf[c.Name.Value] = _constants.Count;
    }

    /// <summary>Settles whether a constant rests on the subject, all it names being settled.</summary>
    private void Settle(NameId name)
    {
        if (_nodeOf[name.Value] != 0) return;
        ConstantInfo c = _env.Get(name);
        AxiomDependencies.Step step = AxiomDependencies.Follow(c, _constructors);
        bool type = step.Type is { } t && LeadsToSubject(t.Value), value = step.Value is { } v && LeadsToSubject(v.Value);
        if (type || value) AddNode(c);
        else _nodeOf[name.Value] = Without;
    }

    /// <summary>
    /// The types and constructors name one another, so which of them rest on the subject is
    /// settled for all of them together, before any mark is left on a term that names one.
    /// </summary>
    private void SettleFamily(ExportedInductive family)
    {
        var waiting = new List<(ConstantInfo Constant, List<int> Names)>();
        void Wait(NameId name)
        {
            if (_nodeOf[name.Value] != 0) return;
            ConstantInfo c = _env.Get(name);
            AxiomDependencies.Step step = AxiomDependencies.Follow(c, _constructors);
            var names = new List<int>();
            if (step.Type is { } type)
                foreach (NameId n in Env.ReferencedConstants(_a, type)) names.Add(n.Value);
            foreach (NameId n in step.Constructors) names.Add(n.Value);
            waiting.Add((c, names));
        }
        foreach (InductiveType t in family.Types) Wait(t.Name);
        foreach (ConstructorInfo c in family.Ctors) Wait(c.Name);

        while (waiting.RemoveAll(w =>
        {
            if (!w.Names.Exists(n => _nodeOf[n] > 0)) return false;
            AddNode(w.Constant);
            return true;
        }) > 0) { }
        foreach ((ConstantInfo c, _) in waiting) _nodeOf[c.Name.Value] = Without;

        foreach (ConstructorInfo c in family.Ctors) LeadsToSubject(_env.Get(c.Name).Type.Value);
        foreach (InductiveType t in family.Types) LeadsToSubject(_env.Get(t.Name).Type.Value);
        foreach (RecursorInfo r in family.Recs) Settle(r.Name);
    }

    private static uint LastTermOf(ExportedDeclaration d) => d switch
    {
        ExportedTheorem thm => Math.Max(thm.Type.Value, thm.Value.Value),
        ExportedDefinition def => Math.Max(def.Type.Value, def.Value.Value),
        ExportedOpaque op => Math.Max(op.Type.Value, op.Value.Value),
        ExportedAxiom ax => ax.Type.Value,
        _ => 0,
    };

    /// <summary>
    /// Marks the terms up to one in the order they are stored in, which has every term after its
    /// subterms. An exporter writes a term after the declarations it names, so this settles nearly all
    /// of them without a walk. A term that names something not settled yet keeps no mark, and
    /// nor does what holds it: <see cref="LeadsToSubject"/> sees to those.
    /// </summary>
    private void ScanTo(uint last)
    {
        byte[] marks = _marks;
        for (; _scanned <= last; _scanned++)
        {
            ref readonly Node n = ref _a[new ExprId(_scanned)];
            marks[_scanned] = n.Tag switch
            {
                ExprKind.Const => _nodeOf[(int)n.A] switch { 0 => 0, Without => Clean, _ => Leads },
                ExprKind.App or ExprKind.Lam or ExprKind.ForallE => Join(marks[n.A], marks[n.B]),
                ExprKind.LetE => Join(Join(marks[n.A], marks[n.B]), marks[n.C]),
                ExprKind.Proj => marks[n.C],
                _ => Clean,
            };
        }

        static byte Join(byte x, byte y) => x == 0 || y == 0 ? (byte)0 : Math.Max(x, y);
    }

    /// <summary>Whether a term names a constant that rests on the subject. Leaves a mark on every subterm.</summary>
    private bool LeadsToSubject(uint root)
    {
        byte[] marks = _marks;
        if (marks[root] != 0) return marks[root] != Clean;
        _stack.Push(root);
        while (_stack.TryPeek(out uint e))
        {
            if (marks[e] != 0) { _stack.Pop(); continue; }
            byte mark = Clean;
            bool ready = true;
            void Need(uint child)
            {
                if (marks[child] == 0) { _stack.Push(child); ready = false; }
                else if (marks[child] != Clean) mark = Leads;
            }
            ref readonly Node n = ref _a[new ExprId(e)];
            switch (n.Tag)
            {
                case ExprKind.Const: if (_nodeOf[(int)n.A] > 0) mark = Leads; break;
                case ExprKind.App:
                case ExprKind.Lam:
                case ExprKind.ForallE: Need(n.A); Need(n.B); break;
                case ExprKind.LetE: Need(n.A); Need(n.B); Need(n.C); break;
                case ExprKind.Proj: Need(n.C); break;
            }
            if (!ready) continue;
            marks[e] = mark;
            _stack.Pop();
        }
        return marks[root] != Clean;
    }

    // ---- which of them names which ---------------------------------------------------------------

    /// <summary>
    /// The edges of every node. All marks are settled by now and nothing here changes one, so
    /// threads can each look at some of the nodes. Their answers are put together in node order.
    /// </summary>
    private (int[] Start, int[] Next, NamedIn[] Parts) AllEdges(int jobs)
    {
        const int PieceNodes = 1024;
        var pieces = new EdgeList[(Count + PieceNodes - 1) / PieceNodes];
        void Fill(int piece, EdgeWalk walk)
            => pieces[piece] = walk.Edges(piece * PieceNodes, Math.Min(Count, (piece + 1) * PieceNodes));

        if (jobs == 1)
        {
            var walk = new EdgeWalk(this);
            for (int i = 0; i < pieces.Length; i++) Fill(i, walk);
        }
        else
        {
            try
            {
                Parallel.For(0, pieces.Length, new ParallelOptions { MaxDegreeOfParallelism = jobs },
                    () => new EdgeWalk(this), (i, _, walk) => { Fill(i, walk); return walk; }, static _ => { });
            }
            catch (AggregateException ex)
            {
                // What went wrong decides the exit status, so it must not arrive wrapped.
                ExceptionDispatchInfo.Throw(ex.InnerExceptions[0]);
            }
        }

        int total = 0;
        foreach (EdgeList piece in pieces) total = checked(total + piece.Next.Count);
        var start = new int[Count + 1];
        var next = new int[total];
        var parts = new NamedIn[total];
        int node = 0, at = 0;
        foreach (EdgeList piece in pieces)
        {
            foreach (int end in piece.Ends) start[++node] = at + end;
            piece.Next.CopyTo(next, at);
            piece.Parts.CopyTo(parts, at);
            at += piece.Next.Count;
        }
        return (start, next, parts);
    }

    private (int[] Start, int[] Nodes) Reversed()
    {
        var start = new int[Count + 1];
        var nodes = new int[_next.Length];
        foreach (int to in _next) start[to + 1]++;
        for (int i = 0; i < Count; i++) start[i + 1] += start[i];
        int[] at = start.AsSpan(0, Count).ToArray();
        for (int node = 0; node < Count; node++)
            foreach (int to in Named(node)) nodes[at[to]++] = node;
        return (start, nodes);
    }

    /// <summary>The edges of some nodes in a row, and where those of each end.</summary>
    private sealed record EdgeList(List<int> Next, List<NamedIn> Parts, List<int> Ends);

    /// <summary>One thread's working storage for finding edges.</summary>
    private sealed class EdgeWalk(DependentGraph graph)
    {
        private readonly TermSet _seen = new();
        private readonly Stack<uint> _stack = new();
        private readonly int[] _owner = new int[graph.Count];   // the last node with an edge to this one
        private readonly int[] _at = new int[graph.Count];      // and where that edge is
        private EdgeList _edges = new([], [], []);

        public EdgeList Edges(int from, int to)
        {
            _edges = new EdgeList([], [], []);
            for (int node = from; node < to; node++)
            {
                // The subject is the root. What it names itself bears on nothing that rests on it.
                if (node > 0)
                {
                    AxiomDependencies.Step step = AxiomDependencies.Follow(graph[node], graph._constructors);
                    if (step.Type is { } type) AddTerm(node, type.Value, NamedIn.Type);
                    if (step.Value is { } value) AddTerm(node, value.Value, NamedIn.Value);
                    foreach (NameId c in step.Constructors)
                        if (graph.Find(c) is >= 0 and int constructor) AddEdge(node, constructor, NamedIn.Constructors);
                }
                _edges.Ends.Add(_edges.Next.Count);
            }
            return _edges;
        }

        private void AddTerm(int node, uint root, NamedIn part)
        {
            byte[] marks = graph._marks;
            _seen.Clear();
            void Visit(uint e)
            {
                if (marks[e] == 0) throw new InvalidOperationException("A term was not settled before its edges were asked for.");
                if (marks[e] != Clean && _seen.Add(e)) _stack.Push(e);
            }

            Visit(root);
            while (_stack.TryPop(out uint e))
            {
                ref readonly Node n = ref graph._a[new ExprId(e)];
                switch (n.Tag)
                {
                    case ExprKind.Const: AddEdge(node, graph._nodeOf[(int)n.A] - 1, part); break;
                    case ExprKind.App:
                    case ExprKind.Lam:
                    case ExprKind.ForallE: Visit(n.A); Visit(n.B); break;
                    case ExprKind.LetE: Visit(n.A); Visit(n.B); Visit(n.C); break;
                    case ExprKind.Proj: Visit(n.C); break;
                }
            }
        }

        private void AddEdge(int node, int to, NamedIn part)
        {
            if (_owner[to] == node)
            {
                CollectionsMarshal.AsSpan(_edges.Parts)[_at[to]] |= part;
                return;
            }
            _owner[to] = node;
            _at[to] = _edges.Next.Count;
            _edges.Next.Add(to);
            _edges.Parts.Add(part);
        }
    }

    /// <summary>
    /// The terms one walk has seen. Emptied at no cost, and small again after a large term, so that the
    /// many small walks stay within the processor's caches.
    /// </summary>
    private sealed class TermSet
    {
        private const int Smallest = 1 << 8;

        private ulong[] _slots = new ulong[Smallest];   // the round in the high half, the term in the low
        private readonly List<uint> _terms = [];
        private int _mask = Smallest - 1;
        private uint _round = 1;

        public void Clear()
        {
            _terms.Clear();
            _mask = Smallest - 1;
            NextRound();
        }

        public bool Add(uint term)
        {
            if (!Place(term)) return false;
            _terms.Add(term);
            if (_terms.Count * 2L > _mask)
            {
                _mask = checked(_mask * 2 + 1);
                if (_slots.Length <= _mask) _slots = new ulong[_mask + 1];
                NextRound();
                foreach (uint t in CollectionsMarshal.AsSpan(_terms)) Place(t);
            }
            return true;
        }

        private void NextRound()
        {
            if (++_round != 0) return;
            Array.Clear(_slots);
            _round = 1;
        }

        private bool Place(uint term)
        {
            ulong entry = (ulong)_round << 32 | term;
            for (int at = (int)(term * 0x9E3779B97F4A7C15UL >> 33) & _mask; ; at = (at + 1) & _mask)
            {
                if (_slots[at] == entry) return false;
                if (_slots[at] >> 32 == _round) continue;
                _slots[at] = entry;
                return true;
            }
        }
    }
}
