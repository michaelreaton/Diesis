// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Where a chain of projections ends is remembered without the arguments that come after it. An
/// answer has to belong to the same record, field, structure and store, may only drop binders
/// that are passed on unchanged, and nothing may be kept from a search that did not finish.
/// </summary>
public sealed class Round35ChainEndTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    // M = { op : T -> T -> T, e : T }, G = { m : M, z : T }, H = { h : T -> T -> T }.
    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena A { get; }
        internal TypeChecker Tc { get; }
        internal ExprId T { get; }
        internal ExprId Two { get; }
        internal ExprId Prop { get; }

        internal World(int atoms = 4)
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = N("u"), UseValueChecker = true };
            Prop = A.Sort(LevelArena.Zero);
            ExprId type = A.Sort(Levels.Literal(1));
            Axiom("T", type);
            T = C("T");
            Two = Pi(T, Pi(T, T));
            for (int i = 0; i < atoms; i++) Axiom("a" + i, T);
            Axiom("f", Two);
            Axiom("k", Pi(T, Two));
            Structure("M", type, Pi(Two, Pi(T, C("M"))));
            Structure("G", type, Pi(C("M"), Pi(T, C("G"))));
            Structure("H", type, Pi(Two, C("H")));
            Axiom("m", C("M"));
            Axiom("maker", Pi(T, C("M")));
            Define("op", Pi(C("M"), Two), Lam(C("M"), Proj("M", 0, V(0))));
            Define("toM", Pi(C("G"), C("M")), Lam(C("G"), Proj("G", 0, V(0))));
            Define("h", Pi(C("H"), Two), Lam(C("H"), Proj("H", 0, V(0))));
            // The usual way from one class to another, and four that are not a plain passing on.
            Maker("same", Lam(T, Lam(T, App(C("op"), V(2), V(1), V(0)))));
            Maker("once", Lam(T, App(C("op"), V(1), V(0))));
            Maker("swap", Lam(T, Lam(T, App(C("op"), V(2), V(0), V(1)))));
            Maker("twice", Lam(T, Lam(T, App(C("op"), V(2), V(0), V(0)))));
            Maker("inner", Lam(T, Lam(T, App(C("op"), V(2), V(1), App(C("f"), V(1), V(0))))));
            Maker("reads", Lam(T, Lam(T, App(C("k"), V(1), V(1), V(0)))));
            // The function reads what surrounds the record, not the arguments.
            Define("held", Pi(T, C("H")), Lam(T, App(C("mkH"), Lam(T, Lam(T, App(C("k"), V(2), V(1), V(0)))))));
            Define("atom", Pi(T, C("G")), Lam(T, App(C("mkG"), App(C("mkM"), App(C("k"), V(0)), V(0)), V(0))));
        }

        private void Maker(string name, ExprId function)
            => Define(name, Pi(C("M"), C("H")), Lam(C("M"), App(C("mkH"), function)));
        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        internal ExprId V(uint i) => A.BVar(i);
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId Proj(string s, uint i, ExprId e) => A.Proj(N(s), i, e);
        internal ExprId App(ExprId f, params ExprId[] args) => args.Aggregate(f, (g, x) => A.App(g, x));
        internal ExprId Atom(int i) => C("a" + i);
        // The record of the chain below: an atom's own function k a, two records down.
        internal ExprId Of(string maker, int atom) => App(C(maker), App(C("toM"), App(C("atom"), Atom(atom))));
        internal ExprId Call(ExprId record, params int[] args)
            => App(App(C("h"), record), args.Select(Atom).ToArray());
        internal void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
        internal void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
        private void Structure(string name, ExprId type, ExprId constructor)
            => Tc.AddInductive(new InductiveDecl(N(name), [], type, 0, 0,
                [new ConstructorDecl(N("mk" + name), constructor)]), N("rec" + name));
    }

    private sealed class Bench
    {
        internal World W { get; }
        internal ValueChecker Checker { get; }
        internal ValueStore Store => Checker;
        internal Array Table { get; }

        internal Bench(int atoms = 4)
        {
            W = new World(atoms);
            Assert.True(W.Tc.IsDefEq(W.Atom(0), W.Atom(0)));
            Checker = W.Tc.ValueCheckerForTesting!;
            Table = (Array)Get("_chainEnds")!;
        }

        internal object? Get(string name) => typeof(ValueChecker).GetField(name, Hidden)!.GetValue(Checker);
        internal void Set(string name, object value) => typeof(ValueChecker).GetField(name, Hidden)!.SetValue(Checker, value);
        internal object? Invoke(string name, params object?[] args)
            => typeof(ValueChecker).GetMethod(name, Hidden)!.Invoke(Checker, args);
        internal uint Eval(ExprId e) => (uint)Invoke("Eval", e, ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        internal uint Follow(ExprId e) => (uint)Invoke("FollowProjections", Eval(e), null)!;
        internal uint? End(uint source, string structure, uint field, int rest)
        {
            object?[] args = [source, W.N(structure), field, rest, null];
            return (bool)typeof(ValueChecker).GetMethod("TryChainEnd", Hidden)!.Invoke(Checker, args)! ? (uint)args[4]! : null;
        }

        private static object? Part(object slot, string field) => slot.GetType().GetField(field, Hidden)!.GetValue(slot);
        internal int Place(uint source, uint field)
            => (int)(System.Numerics.BitOperations.Crc32C(source, field) & (uint)(Table.Length - 1));
        internal bool Holds(uint source, uint field = 0)
        {
            object slot = Table.GetValue(Place(source, field))!;
            return (uint)Part(slot, "Source")! == source && (uint)Part(slot, "Field")! == field
                && (uint)Part(slot, "Generation")! == (uint)Get("_generation")!;
        }
        internal uint Entry(uint source, string part) => (uint)Part(Table.GetValue(Place(source, 0))!, part)!;
        internal void Change(uint source, string part, object value)
        {
            object slot = Table.GetValue(Place(source, 0))!;
            slot.GetType().GetField(part, Hidden)!.SetValue(slot, value);
            Table.SetValue(slot, Place(source, 0));
        }
    }

    [Fact]
    public void A_chain_followed_once_ends_at_the_same_function_for_other_arguments()
    {
        var b = new Bench();
        World w = b.W;
        uint record = b.Eval(w.Of("same", 1)), k = b.Eval(w.App(w.C("k"), w.Atom(1)));
        Assert.False(b.Holds(record));
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++)
            {
                Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(1), w.Atom(i), w.Atom(j))), b.Follow(w.Call(w.Of("same", 1), i, j)));
                Assert.True(b.Holds(record));
                Assert.Equal(k, b.Entry(record, "Value"));
                Assert.Equal(2u, b.Entry(record, "Needs"));
            }
    }

    // Only a function that hands its arguments on as they come, and reads none of them, is dropped.
    [Theory]
    [InlineData("same", 1, 2, true)]
    [InlineData("once", 1, 2, true)]
    [InlineData("swap", 2, 1, false)]
    [InlineData("twice", 2, 2, false)]
    [InlineData("inner", 1, -1, false)]
    [InlineData("reads", 1, 2, false)]
    public void Only_arguments_passed_on_unchanged_are_dropped(string maker, int first, int second, bool passed)
    {
        var b = new Bench();
        World w = b.W;
        ExprId head = w.App(w.C("k"), w.Atom(maker == "reads" ? 1 : 3));
        ExprId last = second < 0 ? w.App(w.C("f"), w.Atom(1), w.Atom(2)) : w.Atom(second);
        for (int round = 0; round < 3; round++)
            Assert.Equal(b.Eval(w.App(head, w.Atom(first), last)), b.Follow(w.Call(w.Of(maker, 3), 1, 2)));
        uint record = b.Eval(w.Of(maker, 3));
        Assert.True(b.Holds(record));
        Assert.Equal(passed, b.Entry(record, "Value") == b.Eval(head));
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++)
                Assert.Equal(j == 2 && (i == 1 || maker == "twice"),
                    w.Tc.IsDefEq(w.Call(w.Of(maker, 3), i, j), w.App(head, w.Atom(first), last)));
    }

    [Fact]
    public void A_function_that_reads_what_surrounds_the_record_keeps_it()
    {
        var b = new Bench();
        World w = b.W;
        for (int round = 0; round < 2; round++)
            for (int i = 0; i < 4; i++)
            {
                ExprId held = w.App(w.C("held"), w.Atom(i));
                Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(i), w.Atom(2), w.Atom(3))), b.Follow(w.Call(held, 2, 3)));
                Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(i))), b.Entry(b.Eval(held), "Value"));
            }
    }

    // The function reads a variable far out, beyond the exact part of the variable mask.
    [Fact]
    public void Variables_far_out_are_read_from_the_right_place()
    {
        var b = new Bench();
        World w = b.W;
        for (uint depth = 26; depth <= 36; depth++)
            for (uint at = depth - 3; at < depth; at++)
            {
                // fun y0 .. y(depth-1) => h (mkH (fun p q => k y p q)) a1 a2, with y at the given index.
                ExprId body = w.Call(w.App(w.C("mkH"), w.Lam(w.T, w.Lam(w.T, w.App(w.C("k"), w.V(at + 2), w.V(1), w.V(0))))), 1, 2);
                for (uint i = 0; i < depth; i++) body = w.Lam(w.T, body);
                for (uint i = 0; i < depth; i++) body = w.App(body, w.Atom(depth - 1 - i == at ? 3 : 0));
                ExprId want = w.App(w.C("k"), w.Atom(3), w.Atom(1), w.Atom(2));
                Assert.Equal(b.Eval(want), b.Follow(body));
                Assert.True(w.Tc.IsDefEq(body, want));
                Assert.False(w.Tc.IsDefEq(body, w.App(w.C("k"), w.Atom(0), w.Atom(1), w.Atom(2))));
            }
    }

    // With one argument the function that takes two is not dropped, whichever call comes first.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void An_end_that_needs_more_arguments_does_not_answer(int first)
    {
        var b = new Bench();
        World w = b.W;
        uint record = b.Eval(w.Of("same", 1)), k = b.Eval(w.App(w.C("k"), w.Atom(1)));
        uint function = b.Eval(w.Lam(w.T, w.Lam(w.T, w.V(1))));
        uint? end = b.End(record, "H", 0, first);
        Assert.Equal(ValKind.Lam, b.Store.Nodes[function].Kind);
        if (first == 2)
        {
            Assert.Equal(k, end);
            Assert.Null(b.End(record, "H", 0, 1));
            Assert.Equal(k, b.End(record, "H", 0, 2));
            Assert.Equal(k, b.End(record, "H", 0, 3));
        }
        else
        {
            Assert.Equal(ValKind.Lam, b.Store.Nodes[end!.Value].Kind);
            Assert.Equal(end, b.End(record, "H", 0, 2)); // Not as far as it could be, and still right.
        }
        for (int round = 0; round < 2; round++)
        {
            Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(1), w.Atom(2), w.Atom(3))), b.Follow(w.Call(w.Of("same", 1), 2, 3)));
            Assert.True(w.Tc.IsDefEq(w.Call(w.Of("same", 1), 2), w.App(w.C("k"), w.Atom(1), w.Atom(2))));
            Assert.False(w.Tc.IsDefEq(w.Call(w.Of("same", 1), 2), w.App(w.C("k"), w.Atom(1), w.Atom(3))));
        }
    }

    [Fact]
    public void A_chain_stuck_at_a_record_that_is_none_ends_at_its_field()
    {
        var b = new Bench();
        World w = b.W;
        for (int round = 0; round < 2; round++)
            for (int i = 0; i < 3; i++)
            {
                Assert.Equal(b.Eval(w.App(w.Proj("M", 0, w.C("m")), w.Atom(i), w.Atom(3))),
                    b.Follow(w.Call(w.App(w.C("same"), w.C("m")), i, 3)));
                Assert.Equal(b.Eval(w.App(w.Proj("M", 0, w.App(w.C("maker"), w.Atom(i))), w.Atom(i), w.Atom(3))),
                    b.Follow(w.Call(w.App(w.C("same"), w.App(w.C("maker"), w.Atom(i))), i, 3)));
            }
        Assert.False(w.Tc.IsDefEq(w.Call(w.App(w.C("same"), w.C("m")), 1, 3), w.Call(w.App(w.C("same"), w.App(w.C("maker"), w.Atom(1))), 1, 3)));
    }

    // An entry with a wrong value under a key that differs in one part must never answer.
    [Theory]
    [InlineData("Source")]
    [InlineData("Field")]
    [InlineData("Generation")]
    [InlineData("Structure")]
    public void An_entry_that_differs_in_one_part_of_its_key_does_not_answer(string part)
    {
        var b = new Bench();
        World w = b.W;
        uint record = b.Eval(w.Of("same", 1)), k = b.Eval(w.App(w.C("k"), w.Atom(1))), wrong = b.Eval(w.App(w.C("k"), w.Atom(2)));
        Assert.Equal(k, b.End(record, "H", 0, 2));
        b.Change(record, "Value", wrong);
        Assert.Equal(wrong, b.End(record, "H", 0, 2)); // The entry is the one consulted.
        b.Change(record, part, part == "Structure" ? w.N("M") : b.Entry(record, part) + 1);
        Assert.Equal(k, b.End(record, "H", 0, 2));
    }

    [Fact]
    public void A_scratch_store_neither_reads_nor_writes_the_table()
    {
        var b = new Bench();
        World w = b.W;
        uint known = b.Eval(w.Of("same", 1)), fresh = b.Eval(w.Of("same", 2));
        Assert.NotNull(b.End(known, "H", 0, 2));
        b.Change(known, "Value", b.Eval(w.App(w.C("k"), w.Atom(3))));
        CheckerWays.EnterScratch(b.Checker, 1);
        Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(1), w.Atom(0), w.Atom(0))), b.Follow(w.Call(w.Of("same", 1), 0, 0)));
        Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(2), w.Atom(0), w.Atom(0))), b.Follow(w.Call(w.Of("same", 2), 0, 0)));
        CheckerWays.EnterScratch(b.Checker, -1);
        Assert.False(b.Holds(fresh));
    }

#if DIESIS_PLACES
    [Fact]
    public void Nothing_is_kept_once_an_absent_constant_was_read()
    {
        var b = new Bench();
        World w = b.W;
        uint record = b.Eval(w.Of("same", 1));
        b.Set("_absentRead", true);
        Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(1), w.Atom(2), w.Atom(3))), b.Follow(w.Call(w.Of("same", 1), 2, 3)));
        Assert.False(b.Holds(record));
        b.Set("_absentRead", false);
        Assert.False(b.Holds(record));
        b.Follow(w.Call(w.Of("same", 1), 2, 1));
        Assert.True(b.Holds(record));
    }
#endif

    [Fact]
    public void Chains_that_share_a_place_keep_their_own_ends()
    {
        // More records than places, so some must share one.
        const int Atoms = 2_100;
        var b = new Bench(Atoms);
        Assert.True(b.Table.Length < Atoms);
        World w = b.W;
        var seen = new Dictionary<int, int>();
        int collisions = 0;
        for (int i = 0; i < Atoms && collisions < 20; i++)
        {
            uint record = b.Eval(w.Of("same", i));
            if (seen.TryAdd(b.Place(record, 0), i)) continue;
            int j = seen[b.Place(record, 0)];
            uint other = b.Eval(w.Of("same", j));
            collisions++;
            for (int round = 0; round < 3; round++)
            {
                Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(i), w.Atom(0), w.Atom(1))), b.Follow(w.Call(w.Of("same", i), 0, 1)));
                Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(i))), b.End(record, "H", 0, 2));
                Assert.True(b.Holds(record));
                Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(j))), b.End(other, "H", 0, 2));
                Assert.False(b.Holds(record));
            }
        }
        Assert.Equal(20, collisions);
    }

    [Fact]
    public void A_new_generation_forgets_every_entry_even_when_the_counter_wraps()
    {
        var b = new Bench();
        World w = b.W;
        uint record = b.Eval(w.Of("same", 1));
        b.End(record, "H", 0, 2);
        Assert.True(b.Holds(record));
        b.Invoke("ResetPrograms");
        Assert.False(b.Holds(record));
        b.Set("_generation", uint.MaxValue);
        b.End(record, "H", 0, 2);
        Assert.True(b.Holds(record));
        b.Change(record, "Generation", 1u); // Left from the first time round.
        b.Invoke("ResetPrograms");
        Assert.Equal(1u, (uint)b.Get("_generation")!);
        Assert.False(b.Holds(record));
    }

    [Fact]
    public void Stopped_searches_leave_nothing_wrong_behind()
    {
        for (int limit = 1; limit <= 40; limit++)
        {
            var w = new World();
            ExprId chain = w.Call(w.Of("same", 1), 2, 3), end = w.App(w.C("k"), w.Atom(1), w.Atom(2), w.Atom(3));
            ExprId other = w.App(w.C("k"), w.Atom(1), w.Atom(3), w.Atom(2));
            w.Axiom("Is", w.Pi(w.T, w.Prop));
            w.Axiom("is", w.Pi(w.T, w.App(w.C("Is"), w.V(0))));
            long whole = w.Tc.FuelPerDeclaration;
            w.Tc.FuelPerDeclaration = limit;
            try { w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("t"), [], w.App(w.C("Is"), chain), w.App(w.C("is"), end)); }
            catch (BudgetExceededException) { }
            w.Tc.FuelPerDeclaration = whole;
            w.Tc.ResetFuel();
            for (int round = 0; round < 3; round++)
            {
                Assert.True(w.Tc.IsDefEq(chain, end));
                Assert.False(w.Tc.IsDefEq(chain, other));
            }
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("good"), [], w.App(w.C("Is"), chain), w.App(w.C("is"), end));
            Assert.Throws<TypeCheckException>(() => w.Tc.AddDeclaration(
                ConstantKind.Theorem, w.N("bad"), [], w.App(w.C("Is"), chain), w.App(w.C("is"), other)));
        }
    }
}
