using System;
using System.Collections.Generic;

namespace Diesis.Cli;

/// <summary>
/// The axioms a constant depends on, by the rule of Lean's <c>#print axioms</c>
/// (<c>Lean.Util.CollectAxioms</c> in Lean 4.36).
/// </summary>
/// <remarks>
/// <para>
/// From a constant the walk follows the constants named in: the type and the value of a
/// definition, theorem or opaque constant; the type of an axiom, which is itself reported;
/// the type of a constructor or recursor; the type of an inductive type and each of its
/// constructors. A quotient constant contributes nothing, as in Lean: <c>Quot</c>,
/// <c>Quot.mk</c>, <c>Quot.lift</c> and <c>Quot.ind</c> are not axioms, and <c>Quot.sound</c>,
/// which is, is reported as an axiom. A name the environment does not hold contributes
/// nothing; the gate requires every declaration of the file to be admitted before it asks.
/// </para>
/// <para>
/// The result is the set of axioms reachable along those edges. Lean computes the same walk
/// with a cache that marks a constant visited before its dependencies are finished, so on a
/// cycle (an inductive type and its constructors) the answer it caches for a constant reached
/// part way round can miss axioms that only the rest of the cycle reaches. This computes the
/// reachable set exactly, by strongly connected components, so where the two differ this
/// reports more axioms than Lean and never fewer.
/// </para>
/// </remarks>
public sealed class AxiomDependencies
{
    private readonly Env _env;
    private readonly ExprArena _a;
    private readonly IReadOnlyDictionary<int, NameId[]> _constructors;
    private readonly Dictionary<int, HashSet<int>> _done = [];

    /// <param name="constructors">The constructors of each inductive type, by its name.</param>
    public AxiomDependencies(Env env, ExprArena arena, IReadOnlyDictionary<int, NameId[]> constructors)
    {
        ArgumentNullException.ThrowIfNull(env);
        ArgumentNullException.ThrowIfNull(arena);
        ArgumentNullException.ThrowIfNull(constructors);
        _env = env;
        _a = arena;
        _constructors = constructors;
    }

    /// <summary>The axioms <paramref name="root"/> depends on, itself included if it is one.</summary>
    public IReadOnlyCollection<NameId> Of(NameId root)
    {
        if (!_done.ContainsKey(root.Value)) Compute(root.Value);
        var result = new List<NameId>();
        foreach (int v in _done[root.Value]) result.Add(new NameId(v));
        return result;
    }

    private List<int> Successors(int name)
    {
        var next = new List<int>();
        ConstantInfo? c = _env.Find(new NameId(name));
        if (c is null) return next;

        void AddTerm(ExprId e)
        {
            foreach (NameId n in Env.ReferencedConstants(_a, e)) next.Add(n.Value);
        }

        switch (c.Kind)
        {
            case ConstantKind.Quot:
                break;
            case ConstantKind.Axiom:
            case ConstantKind.Constructor:
            case ConstantKind.Recursor:
                AddTerm(c.Type);
                break;
            case ConstantKind.Inductive:
                AddTerm(c.Type);
                if (_constructors.TryGetValue(name, out NameId[]? ctors))
                    foreach (NameId ctor in ctors) next.Add(ctor.Value);
                break;
            default:
                AddTerm(c.Type);
                if (c.Value is { } v) AddTerm(v);
                break;
        }
        return next;
    }

    private bool IsAxiom(int name) => _env.Find(new NameId(name)) is { Kind: ConstantKind.Axiom };

    /// <summary>Tarjan's algorithm with an explicit stack; each component shares one set.</summary>
    private void Compute(int root)
    {
        var index = new Dictionary<int, int>();
        var low = new Dictionary<int, int>();
        var onStack = new HashSet<int>();
        var sccStack = new Stack<int>();
        var frames = new Stack<(int Node, List<int> Next, int Position)>();
        var successors = new Dictionary<int, List<int>>();
        int counter = 0;

        void Enter(int v)
        {
            index[v] = low[v] = counter++;
            sccStack.Push(v);
            onStack.Add(v);
            List<int> next = Successors(v);
            successors[v] = next;
            frames.Push((v, next, 0));
        }

        Enter(root);
        while (frames.Count > 0)
        {
            (int v, List<int> next, int position) = frames.Pop();
            if (position < next.Count)
            {
                frames.Push((v, next, position + 1));
                int w = next[position];
                if (_done.ContainsKey(w)) continue;
                if (!index.TryGetValue(w, out int wIndex)) Enter(w);
                else if (onStack.Contains(w)) low[v] = Math.Min(low[v], wIndex);
                continue;
            }

            // v is finished: fold its lowlink into its parent's, and close a component at its root.
            if (frames.Count > 0)
            {
                int parent = frames.Peek().Node;
                low[parent] = Math.Min(low[parent], low[v]);
            }
            if (low[v] != index[v]) continue;

            var members = new List<int>();
            int m;
            do
            {
                m = sccStack.Pop();
                onStack.Remove(m);
                members.Add(m);
            }
            while (m != v);

            var axioms = new HashSet<int>();
            foreach (int member in members)
            {
                if (IsAxiom(member)) axioms.Add(member);
                foreach (int w in successors[member])
                    if (_done.TryGetValue(w, out HashSet<int>? sub)) axioms.UnionWith(sub);
            }
            foreach (int member in members) _done[member] = axioms;
        }
    }
}
