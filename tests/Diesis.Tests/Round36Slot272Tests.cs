// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The parts below the root of a compiled domain are matched in one loop. It may accept no type
/// that differs anywhere, whatever the depth, the order of the parts or the size of the pattern.
/// </summary>
public sealed class Round36Slot272Tests
{
    private const int Variables = 4;

    // A term over the variables of a telescope. Head: f a function, v a variable, a an atom, s a sort,
    // p a constant whose type holds its level, q one whose type does not, r q at the function's own level,
    // w an atom made of a function type between two applications.
    private sealed record Tree(char Kind, int Index, int Level, params Tree[] Parts)
    {
        internal int Nodes => 1 + Parts.Sum(p => p.Nodes);
        internal IEnumerable<int[]> Places()
        {
            yield return [];
            for (int i = 0; i < Parts.Length; i++)
                foreach (int[] below in Parts[i].Places()) yield return [i, .. below];
        }
        internal Tree At(ReadOnlySpan<int> place) => place.IsEmpty ? this : Parts[place[0]].At(place[1..]);
        internal Tree With(int[] place, Tree other)
        {
            if (place.Length == 0) return other;
            Tree[] parts = [.. Parts];
            parts[place[0]] = parts[place[0]].With(place[1..], other);
            return this with { Parts = parts };
        }
    }

    private static Tree V(int i) => new('v', i, 0);
    private static Tree A(int i) => new('a', i, 0);
    private static Tree S(int level) => new('s', 0, level);
    private static Tree F(int index, params Tree[] parts) => new('f', index, 0, parts);
    private static Tree P(int level, Tree part) => new('p', 0, level, part);
    private static Tree Q(int level, Tree part) => new('q', 0, level, part);
    private static Tree W(Tree from, Tree to) => new('w', 0, 0, from, to);
    private static Tree R(int above, Tree part) => new('r', 0, above, part);

    private sealed class World
    {
        private int _serial;
        private readonly NameTable _names = new();
        private readonly ExprArena _arena;
        private readonly TypeChecker _tc;
        private readonly ExprId _t;
        private readonly LevelId _u;

        internal World(bool useValueChecker)
        {
            _arena = new ExprArena(new LevelArena());
            _tc = new TypeChecker(new Env(), _arena) { UseValueChecker = useValueChecker };
            ExprId type = _arena.Sort(_arena.Levels.Literal(1));
            Axiom("T", type);
            _t = C("T");
            for (int i = 0; i < 12; i++) Axiom("a" + i, _t);
            for (int f = 0; f < 3; f++)
                for (int n = 1; n <= 6; n++) Axiom($"f{f}_{n}", Arrow(n, _t));
            for (int n = 1; n <= 4; n++)
            {
                Axiom("D" + n, Arrow(n, type));
                Axiom("E" + n, Arrow(n, type));
                _tc.AddDeclaration(ConstantKind.Axiom, Name("L" + n), [Name("u")], Arrow(n, type), null);
            }
            // An alias unfolds to its atom.
            for (int i = 0; i < 12; i++) Add(ConstantKind.Definition, "e" + i, _t, C("a" + i));
            NameId u = Name("u");
            _u = _arena.Levels.Param(u);
            _tc.AddDeclaration(ConstantKind.Axiom, Name("p"), [u], Pi(_arena.Sort(_u), Pi(_t, _t)), null);
            _tc.AddDeclaration(ConstantKind.Axiom, Name("q"), [u], Pi(_t, _t), null);
            Axiom("W", Pi(type, _t));
            for (int l = 0; l < 3; l++)
                Axiom("s" + l, Pi(_arena.Sort(_arena.Levels.Literal(l + 1)), _t));
        }

        private NameId Name(string s) => _names.FromParts(s);
        private ExprId C(string name, params ReadOnlySpan<LevelId> levels) => _arena.Const(Name(name), levels);
        private ExprId Pi(ExprId domain, ExprId body) => _arena.Forall(Name("x"), domain, body);
        private ExprId Arrow(int arity, ExprId type)
        {
            for (int i = 0; i < arity; i++) type = Pi(_t, type);
            return type;
        }
        private void Axiom(string name, ExprId type) => Add(ConstantKind.Axiom, name, type, null);
        private void Add(ConstantKind kind, string name, ExprId type, ExprId? value)
            => _tc.AddDeclaration(kind, Name(name), [], type, value);
        private ExprId Apps(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = _arena.App(f, arg);
            return f;
        }

        // Under the variables, or with values for them.
        private ExprId Term(Tree t, ExprId[]? values, int level, int inside = 0) => t.Kind switch
        {
            'v' => values is null ? _arena.BVar((uint)(Variables - 1 - t.Index + inside)) : values[t.Index],
            'a' => C((t.Level == 0 ? "a" : "e") + t.Index),
            's' => Apps(C("s" + t.Level), _arena.Sort(_arena.Levels.Literal(t.Level))),
            'p' => Apps(C("p", _arena.Levels.Literal(t.Level + 2)),
                _arena.Sort(_arena.Levels.Literal(t.Level + 1)), Term(t.Parts[0], values, level, inside)),
            'w' => Apps(C("W"), Pi(Apps(C("D1"), Term(t.Parts[0], values, level, inside)),
                Apps(C("D1"), Term(t.Parts[1], values, level, inside + 1)))),
            'q' => Apps(C("q", _arena.Levels.Literal(t.Level)), Term(t.Parts[0], values, level, inside)),
            'r' => Apps(C("q", Above(values is null ? _u : _arena.Levels.Literal(level), t.Level)), Term(t.Parts[0], values, level, inside)),
            _ => Apps(C($"f{t.Index}_{t.Parts.Length}"), [.. t.Parts.Select(p => Term(p, values, level, inside))]),
        };

        private LevelId Above(LevelId level, int steps)
        {
            while (steps-- > 0) level = _arena.Levels.Succ(level);
            return level;
        }

        // D and E are two families of types, L one at a level of its own. P is L at the function's level.
        private ExprId Family(string name, int arity, bool open, int level) => name switch
        {
            "P" => C("L" + arity, open ? _u : _arena.Levels.Literal(level)),
            ['L', _] => C("L" + arity, _arena.Levels.Literal(name[1] - '0')),
            _ => C(name + arity),
        };

        private ExprId Domain(Tree[] parts, ExprId[]? values, int level, string family)
            => Apps(Family(family, parts.Length, values is null, level), [.. parts.Select(p => Term(p, values, level))]);

        internal string Function(Tree[] parts, string family = "D")
        {
            string name = "h" + _serial++;
            _tc.AddDeclaration(ConstantKind.Axiom, Name(name), [Name("u")], Arrow(Variables, Pi(Domain(parts, null, 0, family), _t)), null);
            return name;
        }

        // Applies the function to the atoms given and to a proof of the type made of the other parts.
        internal void Call(string function, int[] atoms, Tree[] parts, int level = 1, string family = "D")
        {
            ExprId[] values = [.. atoms.Select(i => C("a" + i))];
            string proof = "w" + _serial++;
            Axiom(proof, Domain(parts, values, level, family));
            Add(ConstantKind.Definition, "d" + _serial++, _t, Apps(C(function, _arena.Levels.Literal(level)), [.. values, C(proof)]));
        }

        internal void Rejects(string function, int[] atoms, Tree[] parts, int level = 1, string family = "D")
            => Assert.Throws<TypeCheckException>(() => Call(function, atoms, parts, level, family));
    }

    private static readonly int[] Atoms = [0, 1, 2, 3], Others = [4, 5, 6, 7];

    public static TheoryData<bool, int> Shapes()
    {
        var data = new TheoryData<bool, int>();
        foreach (bool value in new[] { true, false })
            for (int i = 0; i < Samples.Length; i++) data.Add(value, i);
        return data;
    }

    private static readonly Tree[][] Samples =
    [
        [F(0, V(0), V(1)), F(1, V(2))],
        [F(0, F(1, V(0)), F(1, V(1)), F(1, V(2)), F(1, V(3)))],
        [F(0, F(0, F(0, F(0, F(0, V(3))))))],
        [F(0, A(8), V(0), F(1, A(8), A(9)), V(1)), V(2), A(10)],
        [F(2, S(0), F(1, S(1), V(1)), V(0))],
        [F(0, P(0, V(0)), P(1, F(1, V(1), P(0, V(2)))))],
        [F(0, Q(1, V(0)), F(1, Q(2, F(1, A(8))), V(1)))],
        [F(0, R(0, V(0)), F(1, V(2), R(1, F(1, V(1)))))],
        [F(0, W(F(1, V(0)), F(1, F(1, V(1)))), V(2)), W(F(0, V(3), A(8)), V(0))],
        // The largest patterns, one node less and one more, which is refused: D counts too.
        Wide(23), Wide(22), Wide(24),
        [F(0, F(0, V(0), V(0)), F(0, V(0), V(0))), F(0, F(0, V(0), V(0)), F(0, V(0), V(0)))],
    ];

    private static Tree[] Wide(int nodes)
    {
        // Six parts wait at once, and the rest hangs below the last of them.
        Tree[] parts = [F(1, V(0)), F(1, V(1)), F(1, V(2)), F(1, V(3)), F(1, A(8)), F(1, V(0))];
        while (F(0, parts).Nodes < nodes)
            parts[^1] = F(2, parts[^1]);
        Assert.Equal(nodes, F(0, parts).Nodes);
        return [F(0, parts)];
    }

    [Theory]
    [MemberData(nameof(Shapes))]
    public void A_nested_domain_is_tested_at_every_place(bool useValueChecker, int sample)
    {
        Tree[] right = Samples[sample];
        // Once a call has failed, the domain's value is known for its arguments and later calls may
        // compare with that. So every change is the first one its world sees after the good calls,
        // and the next one there meets the value. The first uses match the syntax, later ones the
        // compiled pattern.
        (World, string) Fresh()
        {
            var w = new World(useValueChecker);
            string h = w.Function(right);
            for (int i = 0; i < 4; i++) w.Call(h, i % 2 == 0 ? Atoms : Others, right);
            return (w, h);
        }

        int changes = 0;
        for (int part = 0; part < right.Length; part++)
            foreach (int[] place in right[part].Places())
            {
                Tree there = right[part].At(place);
                Tree[] With(Tree other)
                {
                    Tree[] changed = [.. right];
                    changed[part] = right[part].With(place, other);
                    return changed;
                }
                var wrong = new List<Tree> { A(11) };
                if (there.Kind == 'v')
                    for (int step = 1; step < Variables; step++) wrong.Add(V((there.Index + step) % Variables));
                if (there.Kind == 'f') wrong.Add(there with { Index = (there.Index + 1) % 3 });
                if (there.Kind is 's' or 'p' or 'q' or 'r') wrong.Add(there with { Level = there.Level + 1 });
                if (there.Parts.Length > 1) wrong.Add(there with { Parts = [.. there.Parts.Reverse()] });
                foreach (Tree other in wrong)
                {
                    if (Same(other, there)) continue;
                    changes++;
                    (World w, string h) = Fresh();
                    w.Rejects(h, Atoms, With(other));
                    w.Rejects(h, Atoms, With(other));
                    w.Call(h, Atoms, right);
                }
                // An alias of the value is another value and the same term.
                if (there.Kind is 'v' or 'a')
                {
                    (World w, string h) = Fresh();
                    w.Call(h, Atoms, With(there.Kind == 'v' ? new Tree('a', Atoms[there.Index], 1) : there with { Level = 1 }));
                }
            }
        // At least one for every place but the domain itself.
        Assert.True(changes >= right.Sum(t => t.Nodes), $"only {changes} changes");
    }

    private static bool Same(Tree a, Tree b)
        => a.Kind == b.Kind && a.Index == b.Index && a.Level == b.Level && a.Parts.Length == b.Parts.Length
            && a.Parts.Zip(b.Parts).All(p => Same(p.First, p.Second));

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Two_wrong_parts_do_not_hide_each_other(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        Tree[] right = [F(0, F(1, V(0)), F(1, V(1)))];
        string h = w.Function(right);
        for (int i = 0; i < 4; i++) w.Call(h, Atoms, right);
        w.Rejects(h, Atoms, [F(0, F(1, V(1)), F(1, V(0)))]);
        w.Rejects(h, Atoms, [F(0, F(1, V(0)), F(1, V(0)))]);
        w.Rejects(h, Atoms, [F(0, F(1, V(1)), F(1, V(1)))]);
        w.Rejects(h, Atoms, [F(0, F(2, V(0)), F(1, V(1)))]);
        w.Call(h, Atoms, right);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_level_below_the_root_is_the_callers(bool useValueChecker)
    {
        Tree[] right = [F(0, F(1, R(0, V(0))), R(1, V(1)))];
        Tree[] At(int first, int second) => [F(0, F(1, Q(first, V(0))), Q(second, V(1)))];
        foreach ((int first, int second) in new[] { (1, 2), (3, 3), (2, 2), (1, 3), (3, 4) })
        {
            var w = new World(useValueChecker);
            string h = w.Function(right);
            for (int i = 0; i < 4; i++) w.Call(h, i % 2 == 0 ? Atoms : Others, right, level: 1 + i % 2);
            if ((first, second) == (3, 4)) w.Call(h, Atoms, At(first, second), level: 3);
            else w.Rejects(h, Atoms, At(first, second), level: 2);
            w.Call(h, Atoms, At(2, 3), level: 2);
        }
    }

    // The parts all match. Only the family of the whole type, or its level, is another.
    [Theory]
    [InlineData(true, "D", "E", "D")]
    [InlineData(false, "D", "E", "D")]
    [InlineData(true, "L2", "L3", "L2")]
    [InlineData(false, "L2", "L3", "L2")]
    [InlineData(true, "P", "L3", "L2")]
    [InlineData(false, "P", "L3", "L2")]
    public void The_family_of_the_whole_type_is_compared(bool useValueChecker, string family, string other, string same)
    {
        Tree[] right = [F(0, F(1, V(0)), V(1)), F(1, V(2))];
        var w = new World(useValueChecker);
        string h = w.Function(right, family);
        for (int i = 0; i < 4; i++) w.Call(h, i % 2 == 0 ? Atoms : Others, right, level: 1, family);
        w.Rejects(h, Atoms, right, level: 2, other);
        w.Rejects(h, Others, right, level: 2, other);
        w.Call(h, Atoms, right, level: 2, same);
    }
}
