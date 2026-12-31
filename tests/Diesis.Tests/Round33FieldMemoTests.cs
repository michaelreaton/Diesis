// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A field read again from the same value is answered from a fixed table instead of building the
/// record. An answer has to belong to the same value, field, structure and store, whichever
/// reads share a place, and nothing may be kept from a read that did not finish.
/// </summary>
public sealed class Round33FieldMemoTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    // R = { x : T, y : T, ok : P x }, O = { inner : R, z : T } and atoms a0, a1, ... : T.
    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena A { get; }
        internal TypeChecker Tc { get; }
        internal ExprId T { get; }
        internal ExprId Prop { get; }

        internal World(int atoms = 4)
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = N("u"), UseValueChecker = true };
            Prop = A.Sort(LevelArena.Zero);
            ExprId type = A.Sort(Levels.Literal(1));
            Axiom("T", type);
            T = C("T");
            for (int i = 0; i < atoms; i++) Axiom("a" + i, T);
            Axiom("P", Pi(T, Prop));
            Axiom("f", Pi(T, T));
            Axiom("p", Pi(T, App(C("P"), V(0))));
            Structure("R", type, Pi(T, Pi(T, Pi(App(C("P"), V(1)), C("R")))));
            Structure("O", type, Pi(C("R"), Pi(T, C("O"))));
            Define("getInner", Pi(C("O"), C("R")), Lam(C("O"), Proj("O", 0, V(0))));
            Define("getX", Pi(C("R"), T), Lam(C("R"), Proj("R", 0, V(0))));
            Define("getY", Pi(C("R"), T), Lam(C("R"), Proj("R", 1, V(0))));
            ExprId two = Pi(T, Pi(T, C("R")));
            Define("pair", two, Lam(T, Lam(T, R(App(C("f"), V(1)), App(C("f"), V(0))))));
            Define("outer", Pi(T, Pi(T, C("O"))), Lam(T, Lam(T,
                App(C("mkO"), R(App(C("f"), V(1)), App(C("f"), V(0))), App(C("f"), V(0))))));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        internal ExprId V(uint i) => A.BVar(i);
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId Proj(string s, uint i, ExprId e) => A.Proj(N(s), i, e);
        internal ExprId App(ExprId f, params ExprId[] args) => args.Aggregate(f, (g, x) => A.App(g, x));
        internal ExprId R(ExprId x, ExprId y) => App(C("mkR"), x, y, App(C("p"), x));
        internal ExprId F(int atom) => App(C("f"), C("a" + atom));
        internal ExprId Pair(int x, int y) => App(C("pair"), C("a" + x), C("a" + y));
        internal ExprId Outer(int x, int y) => App(C("outer"), C("a" + x), C("a" + y));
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
            Assert.True(W.Tc.IsDefEq(W.C("a0"), W.C("a0")));
            Checker = W.Tc.ValueCheckerForTesting!;
            Table = (Array)Get("_fieldReads")!;
        }

        internal object? Get(string name) => new CheckerMember(name).GetValue(Checker);
        internal void Set(string name, object value) => new CheckerMember(name).SetValue(Checker, value);
        internal object? Call(string name, params object?[] args)
            => typeof(ValueChecker).GetMethod(name, Hidden)!.Invoke(Checker, args);
        internal uint Eval(ExprId e) => (uint)Call("Eval", e, ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        internal uint? Read(uint target, string structure, uint field)
        {
            object?[] args = [target, W.N(structure), field, null];
            return (bool)typeof(ValueChecker).GetMethod("ReadField", Hidden)!.Invoke(Checker, args)! ? (uint)args[3]! : null;
        }
        internal bool Built(uint value) => Store.Memos[value].Whnf != 0;

        private static object? Part(object slot, string field) => slot.GetType().GetField(field, Hidden)!.GetValue(slot);
        internal int Place(uint target, uint field)
            => (int)(System.Numerics.BitOperations.Crc32C(target, field) & (uint)(Table.Length - 1));
        internal bool Holds(uint target, uint field)
        {
            object slot = Table.GetValue(Place(target, field))!;
            return (uint)Part(slot, "Target")! == target && (uint)Part(slot, "Field")! == field
                && (uint)Part(slot, "Generation")! == (uint)Get("_generation")!;
        }
        internal uint Entry(uint target, uint field, string part)
            => (uint)Part(Table.GetValue(Place(target, field))!, part)!;
        internal void Change(uint target, uint field, string part, object value)
        {
            object slot = Table.GetValue(Place(target, field))!;
            slot.GetType().GetField(part, Hidden)!.SetValue(slot, value);
            Table.SetValue(slot, Place(target, field));
        }
    }

    [Fact]
    public void Fields_are_read_on_their_own_seven_times_more_and_then_the_record_is_built()
    {
        var b = new Bench();
        uint r = b.Eval(b.W.Pair(0, 1)), x = b.Eval(b.W.F(0)), y = b.Eval(b.W.F(1));
        for (int i = 0; i < 5; i++) Assert.Equal(x, b.Read(r, "R", 0));
        Assert.True(b.Holds(r, 0));
        for (int i = 0; i < 5; i++) Assert.Equal(i % 2 == 0 ? y : x, b.Read(r, "R", (uint)((i + 1) % 2)));
        Assert.True(b.Holds(r, 1));
        Assert.False(b.Built(r));
        uint proof = b.Eval(b.W.App(b.W.C("p"), b.W.F(0)));
        Assert.Equal(proof, b.Read(r, "R", 2));
        // Two more reads after the first took their own steps. What the table forgets is stepped through again, up to seven times.
        for (int again = 3; again <= 8; again++)
        {
            Assert.False(b.Built(r));
            Array.Clear(b.Table);
            Assert.Equal(x, b.Read(r, "R", 0));
        }
        Assert.True(b.Built(r));
        Assert.Equal([x, y, proof], new[] { b.Read(r, "R", 0)!.Value, b.Read(r, "R", 1)!.Value, b.Read(r, "R", 2)!.Value });
        Assert.Null(b.Read(r, "R", 3));
    }

    [Fact]
    public void A_constant_builds_its_record_when_a_second_field_is_read()
    {
        var b = new Bench();
        b.W.Define("r", b.W.C("R"), b.W.R(b.W.F(0), b.W.F(1)));
        Assert.True(b.W.Tc.IsDefEq(b.W.C("a0"), b.W.C("a0")));
        uint r = b.Eval(b.W.C("r")), x = b.Eval(b.W.F(0)), y = b.Eval(b.W.F(1));
        for (int i = 0; i < 3; i++) Assert.Equal(x, b.Read(r, "R", 0));
        Assert.False(b.Built(r));
        Assert.Equal(y, b.Read(r, "R", 1));
        Assert.True(b.Built(r));
        Assert.Equal(x, b.Read(r, "R", 0));
    }

    private static bool CheapRead(Bench b, uint target, string definition, uint field, out uint value)
    {
        ConstantInfo info = ((Env)b.Get("_env")!).Find(b.W.N(definition))!;
        object?[] args = [target, info, b.W.N("R"), field, null, 0, 0, false, null, null, null, false];
        bool found = (bool)typeof(ValueChecker).GetMethod("TryProjectDefinitionWithInfo", Hidden)!.Invoke(b.Checker, args)!;
        value = (uint)args[4]!;
        return found;
    }

    // A cheap read may use what was kept for a record written in the definition itself. What a full
    // read found behind another definition would unfold more than a cheap read is allowed to.
    [Fact]
    public void A_cheap_read_takes_only_a_field_the_definition_writes_itself()
    {
        var b = new Bench();
        World w = b.W;
        w.Define("alias", w.Pi(w.T, w.Pi(w.T, w.C("R"))), w.Lam(w.T, w.Lam(w.T, w.App(w.C("pair"), w.V(1), w.V(0)))));
        Assert.True(w.Tc.IsDefEq(w.C("a0"), w.C("a0")));
        uint direct = b.Eval(w.Pair(0, 1)), alias = b.Eval(w.App(w.C("alias"), w.C("a2"), w.C("a3")));
        uint x = b.Eval(w.F(0)), z = b.Eval(w.F(2));
        Assert.True(CheapRead(b, direct, "pair", 0, out uint first));
        Assert.Equal(x, first);
        Assert.True(b.Holds(direct, 0));
        Assert.True(CheapRead(b, direct, "pair", 0, out uint second));
        Assert.Equal(x, second);
        Assert.False(CheapRead(b, direct, "pair", 1, out _)); // Marked, and this field was never read.
        Assert.Equal(z, b.Read(alias, "R", 0));
        Assert.True(b.Holds(alias, 0));
        Assert.False(CheapRead(b, alias, "alias", 0, out _));
        foreach (string part in new[] { "Target", "Field", "Generation", "Structure" })
        {
            object saved = b.Table.GetValue(b.Place(direct, 0))!;
            b.Change(direct, 0, part, part == "Structure" ? w.N("O") : b.Entry(direct, 0, part) + 1);
            Assert.False(CheapRead(b, direct, "pair", 0, out _));
            b.Table.SetValue(saved, b.Place(direct, 0));
        }
        CheckerWays.EnterScratch(b.Checker, 1);
        Assert.False(CheapRead(b, direct, "pair", 0, out _));
        CheckerWays.EnterScratch(b.Checker, -1);
        Assert.True(CheapRead(b, direct, "pair", 0, out _));
    }

    // An entry with a wrong value under a key that differs in one part must never answer.
    [Theory]
    [InlineData("Target")]
    [InlineData("Field")]
    [InlineData("Generation")]
    [InlineData("Structure")]
    public void An_entry_that_differs_in_one_part_of_its_key_does_not_answer(string part)
    {
        var b = new Bench();
        uint r = b.Eval(b.W.Pair(0, 1)), x = b.Eval(b.W.F(0)), wrong = b.Eval(b.W.F(2));
        Assert.Equal(x, b.Read(r, "R", 0));
        b.Change(r, 0, "Value", wrong);
        Assert.Equal(wrong, b.Read(r, "R", 0)); // The entry is the one consulted.
        b.Change(r, 0, part, part == "Structure" ? b.W.N("O") : b.Entry(r, 0, part) + 1);
        Assert.Equal(x, b.Read(r, "R", 0));
    }

    [Fact]
    public void A_scratch_store_neither_reads_nor_writes_the_table()
    {
        var b = new Bench();
        uint r = b.Eval(b.W.Pair(0, 1)), s = b.Eval(b.W.Pair(2, 3)), x = b.Eval(b.W.F(0)), wrong = b.Eval(b.W.F(2));
        Assert.Equal(x, b.Read(r, "R", 0));
        b.Change(r, 0, "Value", wrong);
        CheckerWays.EnterScratch(b.Checker, 1);
        Assert.Equal(x, b.Read(r, "R", 0));
        Assert.Equal(wrong, b.Read(s, "R", 0));
        CheckerWays.EnterScratch(b.Checker, -1);
        Assert.False(b.Holds(s, 0));
    }

#if DIESIS_PLACES
    [Fact]
    public void Nothing_is_kept_once_an_absent_constant_was_read()
    {
        var b = new Bench();
        uint r = b.Eval(b.W.Pair(0, 1)), x = b.Eval(b.W.F(0));
        b.Set("_absentRead", true);
        Assert.Equal(x, b.Read(r, "R", 0));
        Assert.False(b.Holds(r, 0));
        Assert.Equal(x, b.Read(r, "R", 0));
        b.Set("_absentRead", false);
        Assert.False(b.Holds(r, 0));
    }
#endif

    [Fact]
    public void Reads_that_share_a_place_keep_their_own_values()
    {
        const int Atoms = 100;
        var b = new Bench(Atoms);
        var seen = new Dictionary<int, (uint Target, int X)>();
        int collisions = 0;
        for (int i = 0; i < Atoms && collisions < 20; i++)
            for (int j = 0; j < Atoms && collisions < 20; j++)
            {
                uint target = b.Eval(b.W.Pair(i, j));
                if (seen.TryAdd(b.Place(target, 0), (target, i))) continue;
                var (other, x) = seen[b.Place(target, 0)];
                if (x == i || b.Built(target) || b.Built(other)) continue;
                collisions++;
                uint first = b.Eval(b.W.F(x)), second = b.Eval(b.W.F(i));
                Assert.NotEqual(first, second);
                Assert.Equal(first, b.Read(other, "R", 0));
                Assert.True(b.Holds(other, 0));
                Assert.Equal(second, b.Read(target, "R", 0));
                Assert.True(b.Holds(target, 0));
                Assert.False(b.Holds(other, 0));
                // Each read loses the other's entry. That is bounded: once one record is built its
                // reads leave the place alone, and the other is either built too or keeps its entry.
                for (int k = 0; k < 8; k++)
                {
                    Assert.Equal(first, b.Read(other, "R", 0));
                    Assert.Equal(second, b.Read(target, "R", 0));
                }
                Assert.True(b.Built(other));
                Assert.True(b.Built(target) || b.Holds(target, 0));
            }
        Assert.Equal(20, collisions);
    }

    [Fact]
    public void A_new_generation_forgets_every_entry_even_when_the_counter_wraps()
    {
        var b = new Bench();
        uint r = b.Eval(b.W.Pair(0, 1));
        b.Read(r, "R", 0);
        Assert.True(b.Holds(r, 0));
        b.Call("ResetPrograms");
        Assert.False(b.Holds(r, 0));
        b.Set("_generation", uint.MaxValue);
        uint s = b.Eval(b.W.Pair(1, 2));
        b.Read(s, "R", 0);
        b.Change(r, 0, "Target", r);
        b.Change(r, 0, "Generation", 1u); // Left from the first time round.
        b.Call("ResetPrograms");
        Assert.Equal(1u, (uint)b.Get("_generation")!);
        Assert.False(b.Holds(r, 0));
        Assert.False(b.Holds(s, 0));
    }

    // The inner record is only passed on as written. The next reads must take its fields from the
    // arguments of the call it is written in, both as part of a longer read and as a value.
    [Fact]
    public void A_record_kept_as_written_gives_the_fields_of_its_own_call()
    {
        var b = new Bench();
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++)
            {
                uint o = b.Eval(b.W.Outer(i, j)), inner = b.Eval(b.W.App(b.W.C("getInner"), b.W.Outer(i, j)));
                uint viaProjection = b.Eval(b.W.Proj("O", 0, b.W.Outer(i, j)));
                uint x = b.Eval(b.W.F(i)), y = b.Eval(b.W.F(j));
                Assert.Equal(x, b.Read(inner, "R", 0));
                Assert.True(b.Holds(o, 0));
                Assert.NotEqual(0u, b.Entry(o, 0, "Record"));
                Assert.Equal(y, b.Read(viaProjection, "R", 1)); // Another way in, with another field.
                Assert.False(b.Built(o));
                uint record = b.Read(o, "O", 0)!.Value; // Now as a value.
                Assert.Equal(b.Eval(b.W.R(b.W.F(i), b.W.F(j))), record);
                Assert.Equal(0u, b.Entry(o, 0, "Record"));
                Assert.Equal(record, b.Read(o, "O", 0));
                Assert.False(b.Built(o));
                Assert.Equal(y, b.Read(o, "O", 1));
            }
    }

    [Fact]
    public void Stopped_reads_leave_nothing_wrong_behind()
    {
        for (int limit = 1; limit <= 30; limit++)
        {
            var w = new World();
            ExprId read = w.App(w.C("getX"), w.App(w.C("getInner"), w.Outer(0, 1)));
            ExprId other = w.App(w.C("getY"), w.App(w.C("getInner"), w.Outer(0, 1)));
            w.Axiom("Is", w.Pi(w.T, w.Prop));
            w.Axiom("is", w.Pi(w.T, w.App(w.C("Is"), w.V(0))));
            long whole = w.Tc.FuelPerDeclaration;
            w.Tc.FuelPerDeclaration = limit;
            try { w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("t"), [], w.App(w.C("Is"), read), w.App(w.C("is"), w.F(0))); }
            catch (BudgetExceededException) { }
            w.Tc.FuelPerDeclaration = whole;
            w.Tc.ResetFuel();
            for (int round = 0; round < 3; round++)
            {
                Assert.True(w.Tc.IsDefEq(read, w.F(0)));
                Assert.False(w.Tc.IsDefEq(read, w.F(1)));
                Assert.True(w.Tc.IsDefEq(other, w.F(1)));
                Assert.False(w.Tc.IsDefEq(other, w.F(0)));
            }
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("good"), [], w.App(w.C("Is"), read), w.App(w.C("is"), w.F(0)));
            Assert.Throws<TypeCheckException>(() => w.Tc.AddDeclaration(
                ConstantKind.Theorem, w.N("bad"), [], w.App(w.C("Is"), read), w.App(w.C("is"), w.F(1))));
        }
    }

    // One value read at two universe lists is two values, and each keeps its own field.
    [Fact]
    public void Universe_instances_of_one_definition_do_not_share_an_entry()
    {
        var b = new Bench();
        World w = b.W;
        NameId u = w.N("w");
        LevelId p = w.Levels.Param(u), next = w.Levels.Succ(p);
        w.Tc.AddInductive(new InductiveDecl(w.N("Big"), [u], w.A.Sort(w.Levels.Succ(next)), 0, 0,
            [new ConstructorDecl(w.N("mkBig"), w.Pi(w.A.Sort(next), w.Pi(w.A.Sort(next), w.A.Const(w.N("Big"), [p]))))]), w.N("Big.rec"));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("sorts"), [u], w.A.Const(w.N("Big"), [p]),
            w.App(w.A.Const(w.N("mkBig"), [p]), w.A.Sort(p), w.Pi(w.A.Sort(p), w.A.Sort(p))));
        Assert.True(w.Tc.IsDefEq(w.C("a0"), w.C("a0")));
        for (int round = 0; round < 3; round++)
            for (int i = 0; i < 4; i++)
            {
                uint big = b.Eval(w.A.Const(w.N("sorts"), [w.Levels.Literal(i)]));
                Assert.Equal(b.Eval(w.A.Sort(w.Levels.Literal(i))), b.Read(big, "Big", 0));
                Assert.False(b.Built(big));
            }
    }

    // H = { make : T -> T -> R }. A read through make must give the field of the record the
    // stored function writes for these arguments, in this environment, and build nothing else.
    private static void AddMaker(World w)
    {
        ExprId two = w.Pi(w.T, w.Pi(w.T, w.C("R")));
        w.Tc.AddInductive(new InductiveDecl(w.N("H"), [], w.A.Sort(w.Levels.Literal(1)), 0, 0,
            [new ConstructorDecl(w.N("mkH"), w.Pi(two, w.C("H")))]), w.N("recH"));
        w.Define("make", w.Pi(w.C("H"), two), w.Lam(w.C("H"), w.Proj("H", 0, w.V(0))));
        w.Define("direct", w.C("H"), w.App(w.C("mkH"),
            w.Lam(w.T, w.Lam(w.T, w.R(w.App(w.C("f"), w.V(1)), w.App(w.C("f"), w.V(0)))))));
        w.Define("behind", w.C("H"), w.App(w.C("mkH"),
            w.Lam(w.T, w.Lam(w.T, w.App(w.C("pair"), w.V(0), w.V(1))))));
        w.Define("partly", w.C("H"), w.App(w.C("mkH"), w.Lam(w.T, w.App(w.C("pair"), w.V(0)))));
        w.Define("held", w.Pi(w.T, w.C("H")), w.Lam(w.T, w.App(w.C("mkH"),
            w.Lam(w.T, w.Lam(w.T, w.R(w.App(w.C("f"), w.V(2)), w.App(w.C("f"), w.V(0))))))));
        Assert.True(w.Tc.IsDefEq(w.C("a0"), w.C("a0")));
    }

    [Fact]
    public void A_record_written_by_a_stored_function_gives_one_field_without_the_others()
    {
        var b = new Bench();
        World w = b.W;
        AddMaker(w);
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++)
            {
                uint x = b.Eval(w.F(i)), y = b.Eval(w.F(j)), held = b.Eval(w.F(3 - i));
                uint Made(ExprId maker) => b.Eval(w.App(w.C("make"), maker, w.C("a" + i), w.C("a" + j)));
                uint direct = Made(w.C("direct")), behind = Made(w.C("behind")), partly = Made(w.C("partly"));
                uint closure = Made(w.App(w.C("held"), w.C("a" + (3 - i))));
                // A record that is there as an argument hands over the function itself, here
                // with nothing captured and with a captured variable.
                uint literal = Made(w.App(w.C("mkH"),
                    w.Lam(w.T, w.Lam(w.T, w.R(w.App(w.C("f"), w.V(1)), w.App(w.C("f"), w.V(0)))))));
                uint captured = b.Eval(w.App(w.Lam(w.T, w.App(w.C("make"), w.App(w.C("mkH"),
                    w.Lam(w.T, w.Lam(w.T, w.R(w.App(w.C("f"), w.V(2)), w.App(w.C("f"), w.V(0)))))),
                    w.C("a" + i), w.C("a" + j))), w.C("a" + (3 - i))));
                for (int round = 0; round < 3; round++)
                {
                    Assert.Equal(x, b.Read(literal, "R", 0));
                    Assert.Equal(y, b.Read(literal, "R", 1));
                    Assert.Equal(held, b.Read(captured, "R", 0));
                    Assert.Equal(y, b.Read(captured, "R", 1));
                    if (round == 0) Assert.False(b.Built(literal) || b.Built(captured)); // Later a read may have lost its place.
                    Assert.Equal(x, b.Read(direct, "R", 0));
                    Assert.Equal(y, b.Read(direct, "R", 1));
                    Assert.Equal(y, b.Read(behind, "R", 0));
                    Assert.Equal(x, b.Read(behind, "R", 1));
                    Assert.Equal(x, b.Read(partly, "R", 0));
                    Assert.Equal(y, b.Read(partly, "R", 1));
                    Assert.Equal(held, b.Read(closure, "R", 0));
                    Assert.Equal(y, b.Read(closure, "R", 1));
                }
                Assert.Equal(b.Eval(w.R(w.F(i), w.F(j))), (uint)b.Call("Whnf", direct)!);
            }
    }

    // What the short way must refuse, called on its own: another structure, a field past the end,
    // a body that is no record, and a call with too few or too many arguments.
    [Fact]
    public void The_field_of_an_applied_function_is_refused_unless_its_body_is_that_record()
    {
        var b = new Bench();
        World w = b.W;
        ExprId record = w.R(w.App(w.C("f"), w.V(1)), w.App(w.C("f"), w.V(0)));
        uint function = b.Eval(w.Lam(w.T, w.Lam(w.T, record)));
        uint call = b.Eval(w.Lam(w.T, w.Lam(w.T, w.App(w.C("pair"), w.V(1), w.V(0)))));
        uint shortOne = b.Eval(w.Lam(w.T, w.Lam(w.T, w.App(w.C("mkR"), w.V(1), w.V(0)))));
        uint argument = b.Eval(w.Pair(2, 3));
        int at = (int)b.Store.Nodes[argument].B;
        bool Try(uint f, int count, string structure, uint field, out uint value)
        {
            object?[] args = [f, at, count, w.N(structure), field, null];
            bool found = (bool)typeof(ValueChecker).GetMethod("TryAppliedField", Hidden)!.Invoke(b.Checker, args)!;
            value = (uint)args[5]!;
            return found;
        }
        Assert.True(Try(function, 2, "R", 0, out uint x));
        Assert.Equal(b.Eval(w.F(2)), x);
        Assert.True(Try(function, 2, "R", 1, out uint y));
        Assert.Equal(b.Eval(w.F(3)), y);
        Assert.True(Try(function, 2, "R", 2, out uint proof));
        Assert.Equal(b.Eval(w.App(w.C("p"), w.F(2))), proof);
        Assert.False(Try(function, 2, "R", 3, out _));
        Assert.False(Try(function, 2, "O", 0, out _));
        Assert.False(Try(function, 1, "R", 0, out _));
        Assert.False(Try(function, 3, "R", 0, out _));
        Assert.False(Try(call, 2, "R", 0, out _));
        Assert.False(Try(shortOne, 2, "R", 0, out _));
    }

    [Fact]
    public void An_applied_function_of_many_arguments_binds_each_to_its_own_variable()
    {
        const int Many = 40;
        var b = new Bench(Many);
        World w = b.W;
        ExprId type = w.C("R"), body = w.R(w.App(w.C("f"), w.V(Many - 1)), w.App(w.C("f"), w.V(3)));
        for (int i = 0; i < Many; i++) { type = w.Pi(w.T, type); body = w.Lam(w.T, body); }
        w.Tc.AddInductive(new InductiveDecl(w.N("H"), [], w.A.Sort(w.Levels.Literal(1)), 0, 0,
            [new ConstructorDecl(w.N("mkH"), w.Pi(type, w.C("H")))]), w.N("recH"));
        w.Define("make", w.Pi(w.C("H"), type), w.Lam(w.C("H"), w.Proj("H", 0, w.V(0))));
        w.Define("wide", w.C("H"), w.App(w.C("mkH"), body));
        Assert.True(w.Tc.IsDefEq(w.C("a0"), w.C("a0")));
        foreach (ExprId maker in new[] { w.C("wide"), w.App(w.C("mkH"), body) }) // The second hands over the function itself.
        {
            uint made = b.Eval(w.App(w.C("make"), [maker, .. Enumerable.Range(0, Many).Select(i => w.C("a" + i))]));
            Assert.Equal(b.Eval(w.F(0)), b.Read(made, "R", 0));
            Assert.Equal(b.Eval(w.F(Many - 4)), b.Read(made, "R", 1));
        }
    }

    // The same reads through whole declarations: right ones pass and wrong ones are refused.
    [Fact]
    public void Theorems_about_applied_functions_are_accepted_only_when_true()
    {
        var w = new World();
        AddMaker(w);
        w.Axiom("Is", w.Pi(w.T, w.Prop));
        w.Axiom("is", w.Pi(w.T, w.App(w.C("Is"), w.V(0))));
        int count = 0;
        foreach ((ExprId maker, int x, int y) in new[]
                 { (w.C("direct"), 0, 1), (w.C("behind"), 1, 0), (w.C("partly"), 0, 1), (w.App(w.C("held"), w.C("a2")), 2, 1) })
            foreach ((string get, int right) in new[] { ("getX", x), ("getY", y) })
            {
                ExprId goal = w.App(w.C("Is"), w.App(w.C(get), w.App(w.C("make"), maker, w.C("a0"), w.C("a1"))));
                for (int i = 0; i < 4; i++)
                {
                    NameId name = w.N("t" + count++);
                    ExprId proof = w.App(w.C("is"), w.F(i));
                    if (i == right) w.Tc.AddDeclaration(ConstantKind.Theorem, name, [], goal, proof);
                    else Assert.Throws<TypeCheckException>(() => w.Tc.AddDeclaration(ConstantKind.Theorem, name, [], goal, proof));
                }
            }
    }

    // A value that is an applied constructor is its own result after exactly one step, once, and
    // nothing is remembered while a constant was absent.
    [Fact]
    public void An_applied_constructor_takes_one_step_and_is_its_own_result()
    {
        var b = new Bench();
        World w = b.W;
        long Fuel() => (long)b.Get("_fuelBurned")!;
        uint record = b.Eval(w.R(w.F(0), w.F(1))), other = b.Eval(w.R(w.F(1), w.F(0)));
        long before = Fuel();
        Assert.Equal(record, (uint)b.Call("ReduceValue", record)!);
        Assert.Equal(before + 1, Fuel());
        Assert.Equal(record, b.Store.Memos[record].Whnf);
#if DIESIS_PLACES
        b.Set("_absentRead", true);
        Assert.Equal(other, (uint)b.Call("ReduceValue", other)!);
        Assert.Equal(0u, b.Store.Memos[other].Whnf);
        b.Set("_absentRead", false);
#endif
        uint call = b.Eval(w.Pair(2, 3));
        Assert.Equal(b.Eval(w.R(w.F(2), w.F(3))), (uint)b.Call("ReduceValue", call)!);
        uint stuck = b.Eval(w.F(2));
        Assert.Equal(stuck, (uint)b.Call("ReduceValue", stuck)!);
    }

#if DIESIS_PLACES
    // A constructor the declaration being checked may not see is not a constructor to it.
    [Fact]
    public void A_constructor_out_of_sight_is_not_taken_as_finished()
    {
        var b = new Bench();
        uint record = b.Eval(b.W.R(b.W.F(0), b.W.F(1)));
        b.Checker.SetVisibilityForTesting(0);
        b.Set("_absentRead", false);
        Assert.Equal(record, (uint)b.Call("ReduceValue", record)!);
        Assert.True((bool)b.Get("_absentRead")!);
        Assert.Equal(0u, b.Store.Memos[record].Whnf);
        Assert.Null(b.Read(record, "R", 0));
        b.Checker.SetVisibilityForTesting(int.MaxValue);
        b.Set("_absentRead", false);
        Assert.Equal(b.Eval(b.W.F(0)), b.Read(record, "R", 0));
    }
#endif
}
