// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using Diesis.Load;

namespace Diesis.Cli.Compare;

/// <summary>What became of a declaration of the old export.</summary>
internal enum DeclarationChange
{
    None,

    /// <summary>The new export does not declare the name.</summary>
    Removed,

    /// <summary>The name is there and says something else.</summary>
    Changed,

    /// <summary>It is written differently, and the kernel proved old and new equal by definition.</summary>
    Rewritten,
}

/// <summary>A theorem (or another named target) of the old export, and what the new one makes of it.</summary>
internal sealed record TargetComparison(int Constant, int NewConstant, bool MeaningKept, bool KindKept,
    IReadOnlyList<int> GainedAxioms, IReadOnlyList<int> DroppedAxioms, IReadOnlyList<int> RefusedAxioms, int SameStatement)
{
    public bool Present => NewConstant >= 0;
    public bool Kept => Present && MeaningKept && KindKept && RefusedAxioms.Count == 0;
}

/// <summary>
/// Compares two exports, the new one already accepted by the kernel: which theorems of the old
/// one the new one still states with the same meaning, and which axioms they rest on now.
/// </summary>
/// <remarks>
/// <para>
/// The old export's declarations and the constants each one names form a graph. A declaration is
/// a <i>difference</i> when the new export does not declare it with the same content
/// (<see cref="ExportSide.ContentNumber"/>), constants being compared by name. A declaration is
/// <i>affected</i> when a difference can be reached from it. If none can, every declaration its
/// meaning rests on is the same in both files, so it means the same. A difference stops being one
/// when nothing it names is affected and the kernel proves the old version equal to the new.
/// </para>
/// <para>
/// Everything uncertain counts as a change: this can report a change where the meaning is the
/// same, and not the other way round. <c>docs/design.md</c>, section 12, gives the argument.
/// </para>
/// </remarks>
internal sealed class ExportComparison
{
    private readonly ExportSide _old, _new;
    private readonly RewriteProver _prover;

    // One node for each declaration of the old export, then one for each name its terms use
    // that it does not declare.
    private readonly List<int> _absentNames = [];
    private readonly Dictionary<int, int> _absentNodes = [];
    private readonly int[]?[] _meaning;
    private readonly List<int> _relevant = [];
    private readonly bool[] _isRelevant;
    private readonly Dictionary<int, List<int>> _users = [];

    private readonly Dictionary<int, DeclarationChange> _changes = [];
    private readonly Dictionary<int, RewriteAnswer> _answers = [];
    private readonly HashSet<int> _affected = [];

    public ExportComparison(ExportSide old, ExportSide @new, RewriteProver prover, IReadOnlyList<int> roots)
    {
        _old = old;
        _new = @new;
        _prover = prover;
        _meaning = new int[old.File.Declarations.Count][];
        _isRelevant = new bool[old.File.Declarations.Count];
        FindRelevant(roots);
        FindDifferences();
        Settle();
    }

    /// <summary>The old declarations that the meaning of a root rests on, in file order.</summary>
    public IReadOnlyList<int> Relevant => _relevant;

    public DeclarationChange ChangeOf(int declaration) => _changes.GetValueOrDefault(declaration);

    /// <summary>What the kernel said about a difference. Null when something it names is affected too.</summary>
    public RewriteAnswer? AnswerFor(int declaration) => _answers.TryGetValue(declaration, out RewriteAnswer a) ? a : null;

    public bool IsAffected(int declaration) => _affected.Contains(declaration);

    // ---- the graph ---------------------------------------------------------------------------

    private void FindRelevant(IReadOnlyList<int> roots)
    {
        var stack = new Stack<int>();
        void Reach(int declaration)
        {
            if (_isRelevant[declaration]) return;
            _isRelevant[declaration] = true;
            _relevant.Add(declaration);
            stack.Push(declaration);
        }
        foreach (int root in roots) Reach(_old.Constants[root].Declaration);
        while (stack.TryPop(out int d))
        {
            var nodes = new HashSet<int>();
            foreach (int name in _old.MeaningOf(d))
            {
                int constant = _old.Find(name);
                int node;
                if (constant >= 0)
                {
                    node = _old.Constants[constant].Declaration;
                    // The members of a family name one another. Anything else that names itself
                    // is no declaration, and waits for itself so that the kernel is not asked.
                    if (node == d && _old.File.Declarations[d] is ExportedInductive) continue;
                    Reach(node);
                }
                else if (!_absentNodes.TryGetValue(name, out node))
                {
                    node = _old.File.Declarations.Count + _absentNames.Count;
                    _absentNames.Add(name);
                    _absentNodes.Add(name, node);
                }
                if (!nodes.Add(node)) continue;
                if (!_users.TryGetValue(node, out List<int>? users)) _users.Add(node, users = []);
                users.Add(d);
            }
            _meaning[d] = [.. nodes];
        }
        _relevant.Sort();
    }

    private void FindDifferences()
    {
        // Where in the new file each old constant is declared, a family member by member.
        var members = new Dictionary<int, List<int>>();
        for (int c = 0; c < _old.Constants.Count; c++)
        {
            int d = _old.Constants[c].Declaration;
            if (!_isRelevant[d]) continue;
            if (!members.TryGetValue(d, out List<int>? list)) members.Add(d, list = []);
            list.Add(c);
        }
        foreach (int d in _relevant)
        {
            List<int> own = members[d];
            int first = _new.Find(_old.NameNumber(_old.Constants[own[0]].Name));
            if (first < 0) { _changes.Add(d, DeclarationChange.Removed); continue; }
            if (!SameContent(d, _new.Constants[first].Declaration)) _changes.Add(d, DeclarationChange.Changed);
        }
    }

    private bool SameContent(int before, int after)
    {
        ExportedDeclaration b = _old.File.Declarations[before], a = _new.File.Declarations[after];
        if (b.GetType() != a.GetType()) return false;
        if (_old.ContentNumber(before, byPosition: false) == _new.ContentNumber(after, byPosition: false)) return true;
        // The names of universe parameters mean nothing, so a renaming is no difference.
        return b.LevelParams.Length > 0 && b.LevelParams.Length == a.LevelParams.Length
            && _old.ContentNumber(before, byPosition: true) == _new.ContentNumber(after, byPosition: true);
    }

    /// <summary>
    /// Finds what is affected, then takes the differences whose own constants all kept their
    /// meaning to the kernel, one after another, until no answer can free another.
    /// </summary>
    private void Settle()
    {
        var stack = new Stack<int>();
        void Affect(int node)
        {
            if (_affected.Add(node)) stack.Push(node);
        }
        foreach (int d in _changes.Keys) Affect(d);
        for (int i = 0; i < _absentNames.Count; i++)
        {
            // The kernel finds some constants by name for a literal. One that only the new
            // export declares gives the literal something the old one did not have.
            if (_new.Find(_absentNames[i]) >= 0) Affect(_old.File.Declarations.Count + i);
        }
        while (stack.TryPop(out int node))
            if (_users.TryGetValue(node, out List<int>? users))
                foreach (int user in users) Affect(user);

        var waiting = new Dictionary<int, int>();
        var ready = new PriorityQueue<int, int>();
        foreach (int d in _relevant)
        {
            if (!_affected.Contains(d)) continue;
            int count = _meaning[d]!.Count(_affected.Contains);
            waiting.Add(d, count);
            if (count == 0) ready.Enqueue(d, d);
        }
        while (ready.TryDequeue(out int d, out _))
        {
            if (_changes.TryGetValue(d, out DeclarationChange change))
            {
                if (change == DeclarationChange.Removed) continue;
                int after = _new.Constants[_new.Find(_old.NameNumber(_old.File.Declarations[d].Name))].Declaration;
                RewriteAnswer answer = _prover.Ask(_old.File.Declarations[d], _new.File.Declarations[after]);
                _answers.Add(d, answer);
                if (answer != RewriteAnswer.Equal) continue;
                _changes[d] = DeclarationChange.Rewritten;
            }
            _affected.Remove(d);
            if (_users.TryGetValue(d, out List<int>? users))
                foreach (int user in users)
                    if (_affected.Contains(user) && --CountOf(waiting, user) == 0) ready.Enqueue(user, user);
        }
    }

    private static ref int CountOf(Dictionary<int, int> counts, int key)
        => ref CollectionsMarshal.GetValueRefOrNullRef(counts, key);

    // ---- what the graph says --------------------------------------------------------------------

    /// <summary>The differences that <paramref name="declaration"/>'s meaning rests on, nearest first, up to a number of them.</summary>
    public List<int> CausesOf(int declaration, int most, out bool more)
    {
        var causes = new List<int>();
        var seen = new HashSet<int> { declaration };
        var queue = new Queue<int>();
        queue.Enqueue(declaration);
        more = false;
        while (queue.TryDequeue(out int d))
        {
            if (IsCause(d))
            {
                if (causes.Count == most) { more = true; break; }
                causes.Add(d);
            }
            if (d >= _meaning.Length) continue;
            foreach (int next in _meaning[d]!)
                if (_affected.Contains(next) && seen.Add(next)) queue.Enqueue(next);
        }
        return causes;
    }

    private bool IsCause(int node)
        => node >= _meaning.Length
            ? _affected.Contains(node)
            : ChangeOf(node) is DeclarationChange.Removed or DeclarationChange.Changed;

    /// <summary>Everything affected that can be reached from some declarations through what is affected.</summary>
    public HashSet<int> AffectedFrom(IEnumerable<int> declarations)
    {
        var seen = new HashSet<int>();
        var stack = new Stack<int>();
        foreach (int d in declarations)
            if (_affected.Contains(d) && seen.Add(d)) stack.Push(d);
        while (stack.TryPop(out int at))
        {
            if (at >= _meaning.Length) continue;
            foreach (int next in _meaning[at]!)
                if (_affected.Contains(next) && seen.Add(next)) stack.Push(next);
        }
        return seen;
    }

    /// <summary>The differences left among some nodes, in file order.</summary>
    public List<int> Causes(HashSet<int> among)
    {
        List<int> causes = [.. among.Where(IsCause)];
        causes.Sort();
        return causes;
    }

    /// <summary>For a node past the declarations, the name it stands for.</summary>
    public int AbsentName(int node) => node < _meaning.Length ? -1 : _absentNames[node - _meaning.Length];

    /// <summary>Whether the meaning of another declaration rests on a node directly.</summary>
    public bool HasUsers(int node) => _users.ContainsKey(node);

    /// <summary>Every declaration whose meaning rests on a node, the node included.</summary>
    public HashSet<int> UsersOf(int node)
    {
        var seen = new HashSet<int> { node };
        var stack = new Stack<int>();
        stack.Push(node);
        while (stack.TryPop(out int at))
            if (_users.TryGetValue(at, out List<int>? users))
                foreach (int user in users)
                    if (seen.Add(user)) stack.Push(user);
        return seen;
    }

    /// <summary>
    /// Judges the targets. <paramref name="allowed"/> is null to allow each target the axioms it
    /// had, and otherwise the structural names of the only axioms any target may rest on.
    /// </summary>
    public List<TargetComparison> Judge(IReadOnlyList<int> targets, Dictionary<int, int[]> oldAxioms, IReadOnlySet<int>? allowed)
    {
        var after = new int[targets.Count];
        for (int i = 0; i < after.Length; i++) after[i] = _new.Find(_old.NameNumber(_old.Constants[targets[i]].Name));
        Dictionary<int, int[]> newAxioms = _new.AxiomsOf(after.Where(c => c >= 0));

        // The meaning of the axioms both sides use is judged with the rest: a target's meaning
        // need not rest on an axiom that its proof does.
        var axiomSame = new Dictionary<int, bool>();
        bool SameAxiom(int name)
        {
            if (axiomSame.TryGetValue(name, out bool same)) return same;
            int o = _old.Find(name);
            same = o >= 0 && _isRelevant[_old.Constants[o].Declaration] && !_affected.Contains(_old.Constants[o].Declaration);
            axiomSame.Add(name, same);
            return same;
        }

        Dictionary<int, int>? byStatement = null;
        var results = new List<TargetComparison>(targets.Count);
        for (int i = 0; i < after.Length; i++)
        {
            Constant before = _old.Constants[targets[i]];
            int[] had = oldAxioms[targets[i]];
            int[] has = after[i] < 0 ? [] : newAxioms[after[i]];
            var gained = new List<int>();
            foreach (int name in has)
                if (Array.BinarySearch(had, name) < 0 || !SameAxiom(name)) gained.Add(name);
            var dropped = new List<int>();
            if (after[i] >= 0)
                foreach (int name in had)
                    if (Array.BinarySearch(has, name) < 0) dropped.Add(name);
            List<int> refused = allowed is null ? gained : [.. has.Where(name => !allowed.Contains(name))];

            bool kept = !_affected.Contains(before.Declaration);
            int same = -1;
            if (after[i] < 0 && before.Kind == ConstantKind.Theorem && MeaningOfTypeKept(before.Declaration))
            {
                byStatement ??= NewStatements();
                same = byStatement.GetValueOrDefault(_old.StatementNumber(before), -1);
            }
            results.Add(new TargetComparison(targets[i], after[i], kept,
                after[i] >= 0 && _new.Constants[after[i]].Kind == before.Kind, gained, dropped, refused, same));
        }
        return results;
    }

    // Whether everything a removed theorem's statement names kept its meaning.
    private bool MeaningOfTypeKept(int declaration) => !_meaning[declaration]!.Any(_affected.Contains);

    private Dictionary<int, int> NewStatements()
    {
        var statements = new Dictionary<int, int>();
        for (int i = 0; i < _new.Constants.Count; i++)
            if (_new.Constants[i].Kind == ConstantKind.Theorem) statements.TryAdd(_new.StatementNumber(_new.Constants[i]), i);
        return statements;
    }
}
