// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A domain that applies a constant to variables compares the head as one value: the constant with
/// its levels. No other constant, no other level and no other argument may pass for it.
/// </summary>
public sealed class Round37Slot282Tests
{
    // The levels of the head: numbers are literals, u and v those of the function, U is u + 1.
    private static readonly string[] Heads = ["", "0", "2", "u", "v", "U", "uv", "vu", "uu", "u1", "Uv"];

    private sealed class World
    {
        private int _serial;
        private readonly NameTable _names = new();
        private readonly ExprArena _arena;
        private readonly TypeChecker _tc;
        private readonly ExprId _t;

        internal World(bool useValueChecker)
        {
            _arena = new ExprArena(new LevelArena());
            _tc = new TypeChecker(new Env(), _arena) { UseValueChecker = useValueChecker };
            ExprId type = _arena.Sort(_arena.Levels.Literal(1));
            Add(ConstantKind.Axiom, "T", [], type, null);
            _t = _arena.Const(Name("T"), []);
            for (int i = 0; i < 20; i++) Add(ConstantKind.Axiom, "a" + i, [], _t, null);
            for (int n = 1; n <= 8; n++)
                foreach (string family in new[] { "D", "E" })
                {
                    Add(ConstantKind.Axiom, $"{family}0_{n}", [], Arrow(n, type), null);
                    Add(ConstantKind.Axiom, $"{family}1_{n}", [Name("u")], Arrow(n, type), null);
                    Add(ConstantKind.Axiom, $"{family}2_{n}", [Name("u"), Name("v")], Arrow(n, type), null);
                }
        }

        private NameId Name(string s) => _names.FromParts(s);
        private void Add(ConstantKind kind, string name, NameId[] levels, ExprId type, ExprId? value)
            => _tc.AddDeclaration(kind, Name(name), levels, type, value);
        private ExprId Arrow(int arity, ExprId type)
        {
            for (int i = 0; i < arity; i++) type = _arena.Forall(Name("x"), _t, type);
            return type;
        }

        private LevelId Level(char c, int u, int v)
        {
            LevelArena levels = _arena.Levels;
            LevelId Of(string name, int value) => value < 0 ? levels.Param(Name(name)) : levels.Literal(value);
            return c switch
            {
                'u' => Of("u", u),
                'v' => Of("v", v),
                'U' => levels.Succ(Of("u", u)),
                _ => levels.Literal(c - '0'),
            };
        }

        // Levels below zero stand for the parameters themselves.
        private ExprId Domain(string family, string head, int u, int v, ReadOnlySpan<ExprId> args)
        {
            ExprId e = _arena.Const(Name($"{family}{head.Length}_{args.Length}"), [.. head.Select(c => Level(c, u, v))]);
            foreach (ExprId arg in args) e = _arena.App(e, arg);
            return e;
        }

        // variables[i] is the variable, counted from the first, at place i of the domain.
        internal string Function(string head, int count, int[] variables)
        {
            string name = "h" + _serial++;
            ExprId domain = Domain("D", head, -1, -1, [.. variables.Select(i => _arena.BVar((uint)(count - 1 - i)))]);
            Add(ConstantKind.Axiom, name, [Name("u"), Name("v")], Arrow(count, _arena.Forall(Name("p"), domain, _t)), null);
            return name;
        }

        // Applies the function at levels u and v to atoms and a proof of the family at levels pu and pv.
        internal void Call(string function, int u, int v, int[] atoms, string family, string head, int pu, int pv, int[] args)
        {
            ExprId Atom(int i) => _arena.Const(Name("a" + i), []);
            string proof = "w" + _serial++;
            Add(ConstantKind.Axiom, proof, [], Domain(family, head, pu, pv, [.. args.Select(Atom)]), null);
            ExprId call = _arena.Const(Name(function), [_arena.Levels.Literal(u), _arena.Levels.Literal(v)]);
            foreach (int i in atoms) call = _arena.App(call, Atom(i));
            Add(ConstantKind.Definition, "d" + _serial++, [], _t, _arena.App(call, _arena.Const(Name(proof), [])));
        }

        // The same inside a declaration with levels u and v of its own. The function is used at the
        // levels that the first word names, and the proof is one of the family at the second.
        internal void CallInside(string function, string at, int[] atoms, string head, string proofAt, int[] args)
        {
            ExprId Atom(int i) => _arena.Const(Name("a" + i), []);
            NameId[] own = [Name("u"), Name("v")];
            string proof = "w" + _serial++;
            Add(ConstantKind.Axiom, proof, own, Domain("D", head, -1, -1, [.. args.Select(Atom)]), null);
            ExprId call = _arena.Const(Name(function), [Level(at[0], -1, -1), Level(at[1], -1, -1)]);
            foreach (int i in atoms) call = _arena.App(call, Atom(i));
            ExprId given = _arena.Const(Name(proof), [Level(proofAt[0], -1, -1), Level(proofAt[1], -1, -1)]);
            Add(ConstantKind.Definition, "d" + _serial++, own, _t, _arena.App(call, given));
        }
    }

    private static int[] Values(string head, int u, int v)
        => [.. head.Select(c => c switch { 'u' => u, 'v' => v, 'U' => u + 1, _ => c - '0' })];

    public static TheoryData<bool, string> Cases()
    {
        var data = new TheoryData<bool, string>();
        foreach (bool value in new[] { true, false })
            foreach (string head in Heads) data.Add(value, head);
        return data;
    }

    [Theory]
    [MemberData(nameof(Cases))]
    public void The_head_of_a_flat_domain_is_the_constant_at_its_levels(bool useValueChecker, string head)
    {
        var w = new World(useValueChecker);
        int[] variables = [2, 0, 1], atoms = [3, 4, 5], args = [5, 3, 4];
        string h = w.Function(head, 3, variables);
        int accepted = 0, refused = 0;
        // Twice: the second time every head and its levels are known.
        for (int round = 0; round < 2; round++)
            for (int u = 0; u < 3; u++)
                for (int v = 0; v < 3; v++)
                {
                    w.Call(h, u, v, atoms, "D", head, u, v, args);
                    Assert.Throws<TypeCheckException>(() => w.Call(h, u, v, atoms, "E", head, u, v, args));
                    // A proof for the levels of another call.
                    for (int pu = 0; pu < 3; pu++)
                        for (int pv = 0; pv < 3; pv++)
                        {
                            void Call() => w.Call(h, u, v, atoms, "D", head, pu, pv, args);
                            if (Values(head, u, v).SequenceEqual(Values(head, pu, pv))) { Call(); accepted++; }
                            else { Assert.Throws<TypeCheckException>(Call); refused++; }
                        }
                }
        Assert.Equal(162, accepted + refused);
        Assert.Equal(head.Any(char.IsLetter), refused > 0);
    }

    [Theory]
    [MemberData(nameof(Cases))]
    public void The_levels_of_the_caller_are_not_those_of_the_function(bool useValueChecker, string head)
    {
        var w = new World(useValueChecker);
        int[] variables = [2, 0, 1], atoms = [3, 4, 5], args = [5, 3, 4];
        string h = w.Function(head, 3, variables);
        string[] levels = ["uv", "vu", "uu", "21", "12", "Uv", "u0"];
        // The levels of the family that a use at these levels asks for.
        string[] Asked(string at) => [.. head.Select(c => c switch
            { 'u' => at[0].ToString(), 'v' => at[1].ToString(), 'U' => at[0] + "+1", _ => c.ToString() })
            .Select(l => l switch { "2+1" => "3", "1+1" => "2", _ => l })];
        for (int round = 0; round < 2; round++)
            foreach (string at in levels)
            {
                w.CallInside(h, at, atoms, head, at, args);
                foreach (string other in levels)
                {
                    void Call() => w.CallInside(h, at, atoms, head, other, args);
                    if (Asked(at).SequenceEqual(Asked(other))) Call();
                    else Assert.Throws<TypeCheckException>(Call);
                }
            }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Every_argument_of_a_flat_domain_is_compared(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        // More variables than the domain names, so that every place reads its own register.
        const int Count = 10;
        int[] atoms = [.. Enumerable.Range(0, Count)];
        foreach (string head in new[] { "", "u", "uv" })
            for (int arity = 1; arity <= 8; arity++)
                foreach (int step in new[] { 1, 3, 7, 9 })
                {
                    int[] variables = [.. Enumerable.Range(0, arity).Select(i => (i * step + arity) % Count)];
                    string h = w.Function(head, Count, variables);
                    for (int i = 0; i < 3; i++) w.Call(h, 1, 2, atoms, "D", head, 1, 2, variables);
                    for (int place = 0; place < arity; place++)
                        foreach (int other in new[] { (variables[place] + 1) % Count, (variables[place] + Count - 1) % Count, 15 })
                        {
                            int[] wrong = [.. variables];
                            wrong[place] = other;
                            Assert.Throws<TypeCheckException>(() => w.Call(h, 1, 2, atoms, "D", head, 1, 2, wrong));
                        }
                    w.Call(h, 1, 2, atoms, "D", head, 1, 2, variables);
                }
    }

    [Fact]
    public void A_head_is_known_only_under_its_own_key()
    {
        var store = new ValueStore();
        uint value = store.MkNatSmall(1), other = store.MkNatSmall(2);
        var key = new ExprId(77);
        int displaced = 0;
        for (uint i = 0; displaced < 3 && i < 8_000_000; i++)
        {
            // Another constant under the same levels, or the same constant under others.
            (ExprId expr, uint sub) = i % 2 == 0 ? (new ExprId(100 + i), 5u) : (key, 100 + i);
            store.PutEvalConst(key, 5, value);
            Assert.False(store.TryGetEvalConst(expr, sub, out _));
            store.PutEvalConst(expr, sub, other);
            Assert.True(store.TryGetEvalConst(expr, sub, out uint read) && read == other);
            if (store.TryGetEvalConst(key, 5, out read)) Assert.Equal(value, read);
            else displaced++;
        }
        Assert.Equal(3, displaced);
        store.PutEvalConst(key, 5, value);
        store.ResetSession();
        Assert.False(store.TryGetEvalConst(key, 5, out _));
    }

    [Fact]
    public void Applications_keep_their_identity_when_the_table_is_small_and_grows()
    {
        var store = new ValueStore(initialCapacity: 16);
        uint head = store.MkConst(new NameId(1), ValueStore.EmptyLevelList);
        var atoms = new uint[7];
        for (int i = 0; i < atoms.Length; i++) atoms[i] = store.MkNatSmall((ulong)i);
        var known = new Dictionary<string, uint>();
        var random = new Random(282);
        for (int i = 0; i < 60_000; i++)
        {
            uint[] args = [.. Enumerable.Range(0, 1 + i % 9).Select(_ => atoms[random.Next(atoms.Length)])];
            uint id = store.MkApp(head, args);
            string key = string.Join(',', args);
            if (!known.TryAdd(key, id)) Assert.Equal(known[key], id);
            Assert.Equal(args, store.SpinePool.AsSpan((int)store.Nodes[id].B, (int)store.Nodes[id].C).ToArray());
        }
        Assert.Equal(known.Count, known.Values.Distinct().Count());
    }
}
