// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Full reduction goes to the end of a chain of projections in one step, and an open value is
/// reduced at once when the other side takes no step and is no number. Both must arrive where
/// single steps arrive, in every store, for a whole value and for one field of a record.
/// </summary>
public sealed class Round35FullReductionTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    // M = { op : T -> T -> T, e : T }, H = { h : T -> T -> T }, S = { r : T -> M }, W = one | two T | three T W.
    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena A { get; }
        internal TypeChecker Tc { get; }
        internal ExprId T { get; }
        internal ExprId Two { get; }
        internal ExprId Type { get; }

        internal World()
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = N("u"), UseValueChecker = true };
            Type = A.Sort(Levels.Literal(1));
            Axiom("T", Type);
            T = C("T");
            Two = Pi(T, Pi(T, T));
            for (int i = 0; i < 4; i++) Axiom("a" + i, T);
            Axiom("k", Pi(T, Two));
            Inductive("M", ("mkM", Pi(Two, Pi(T, C("M")))));
            Inductive("H", ("mkH", Pi(Two, C("H"))));
            Inductive("S", ("mkS", Pi(Pi(T, C("M")), C("S"))));
            Inductive("W", ("one", C("W")), ("two", Pi(T, C("W"))), ("three", Pi(T, Pi(C("W"), C("W")))));
            Axiom("m", C("M"));
            Define("op", Pi(C("M"), Two), Lam(C("M"), Proj("M", 0, V(0))));
            Define("e", Pi(C("M"), T), Lam(C("M"), Proj("M", 1, V(0))));
            Define("h", Pi(C("H"), Two), Lam(C("H"), Proj("H", 0, V(0))));
            Define("r", Pi(C("S"), Pi(T, C("M"))), Lam(C("S"), Proj("S", 0, V(0))));
            Define("same", Pi(C("M"), C("H")), Lam(C("M"), App(C("mkH"), Lam(T, Lam(T, App(C("op"), V(2), V(1), V(0)))))));
            Define("swap", Pi(C("M"), C("H")), Lam(C("M"), App(C("mkH"), Lam(T, Lam(T, App(C("op"), V(2), V(0), V(1)))))));
            Define("atom", Pi(T, C("M")), Lam(T, App(C("mkM"), App(C("k"), V(0)), V(0))));
            // A record written by the function at the end: r (mkS (fun x => mkM (k x) y)) x.
            Define("made", Pi(T, C("S")), Lam(T, App(C("mkS"), Lam(T, App(C("mkM"), App(C("k"), V(0)), V(1))))));
            // W by three definitions on top of each other, each with its arguments the other way round.
            Define("d0", Pi(T, Pi(T, C("W"))), Lam(T, Lam(T, App(C("three"), V(1), App(C("two"), V(0))))));
            Define("d1", Pi(T, Pi(T, C("W"))), Lam(T, Lam(T, App(C("d0"), V(0), V(1)))));
            Define("d2", Pi(T, Pi(T, C("W"))), Lam(T, Lam(T, App(C("d1"), V(0), V(1)))));
            Define("sort", Pi(T, A.Sort(Levels.Literal(2))), Lam(T, Type));
            Define("type", Pi(T, Type), Lam(T, C("W")));
            Define("pick", Pi(T, Pi(T, T)), Lam(T, Lam(T, V(0))));
            Define("pick1", Pi(T, Pi(T, T)), Lam(T, Lam(T, App(C("pick"), V(0), V(1)))));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        internal ExprId V(uint i) => A.BVar(i);
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId Proj(string s, uint i, ExprId e) => A.Proj(N(s), i, e);
        internal ExprId App(ExprId f, params ExprId[] args) => args.Aggregate(f, (g, x) => A.App(g, x));
        internal ExprId Atom(int i) => C("a" + i);
        internal ExprId Call(string maker, int atom, int x, int y)
            => App(C("h"), App(C(maker), App(C("atom"), Atom(atom))), Atom(x), Atom(y));
        internal ExprId K(int atom, int x, int y) => App(C("k"), Atom(atom), Atom(x), Atom(y));
        // Under two binders, so that neither side is closed.
        internal bool Same(ExprId left, ExprId right)
        {
            bool one = Tc.IsDefEq(Lam(T, Lam(T, left)), Lam(T, Lam(T, right)));
            Assert.Equal(one, Tc.IsDefEq(Lam(T, Lam(T, right)), Lam(T, Lam(T, left))));
            return one;
        }
        internal void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
        internal void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
        private void Inductive(string name, params (string Name, ExprId Type)[] constructors)
            => Tc.AddInductive(new InductiveDecl(N(name), [], Type, 0, 0,
                constructors.Select(c => new ConstructorDecl(N(c.Name), c.Type)).ToArray()), N("rec" + name));
    }

    private sealed class Bench
    {
        internal World W { get; } = new();
        internal ValueChecker Checker { get; }
        internal ValueStore Store => (ValueStore)Field("_store").GetValue(Checker)!;
        internal Array Table => (Array)Field("_chainEnds").GetValue(Checker)!;

        internal Bench()
        {
            Assert.True(W.Tc.IsDefEq(W.Atom(0), W.Atom(0)));
            Checker = W.Tc.ValueCheckerForTesting!;
        }

        internal static FieldInfo Field(string name) => typeof(ValueChecker).GetField(name, Hidden)!;
        internal object? Invoke(string name, params object?[] args)
            => typeof(ValueChecker).GetMethod(name, Hidden)!.Invoke(Checker, args);
        internal uint Eval(ExprId e) => (uint)Invoke("Eval", e, ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        internal uint Whnf(ExprId e) => (uint)Invoke("Whnf", Eval(e))!;
        internal uint? Read(ExprId e, string structure, uint field)
        {
            object?[] args = [Eval(e), W.N(structure), field, null];
            return (bool)typeof(ValueChecker).GetMethod("ReadField", Hidden)!.Invoke(Checker, args)! ? (uint)args[3]! : null;
        }
        internal int Kept => Table.Cast<object>().Count(s => (uint)s.GetType().GetField("Source", Hidden)!.GetValue(s)! != 0);
        internal void PutEverywhere(uint value)
        {
            for (int i = 0; i < Table.Length; i++)
            {
                object slot = Table.GetValue(i)!;
                slot.GetType().GetField("Value", Hidden)!.SetValue(slot, value);
                Table.SetValue(slot, i);
            }
        }
    }

    [Fact]
    public void Full_reduction_arrives_where_single_steps_arrive()
    {
        var b = new Bench();
        World w = b.W;
        for (int round = 0; round < 2; round++)
            for (int atom = 0; atom < 4; atom++)
                for (int x = 0; x < 4; x++)
                {
                    int y = (x + atom) % 4;
                    Assert.Equal(b.Eval(w.K(atom, x, y)), b.Whnf(w.Call("same", atom, x, y)));
                    Assert.Equal(b.Eval(w.K(atom, y, x)), b.Whnf(w.Call("swap", atom, x, y)));
                }
        // A record that is none leaves its field standing, with the arguments behind it.
        for (int x = 0; x < 4; x++)
            Assert.Equal(b.Eval(w.App(w.Proj("M", 0, w.C("m")), w.Atom(x), w.Atom(0))),
                b.Whnf(w.App(w.C("h"), w.App(w.C("same"), w.C("m")), w.Atom(x), w.Atom(0))));
    }

    [Fact]
    public void Full_reduction_asks_the_table_only_in_the_main_store()
    {
        var b = new Bench();
        World w = b.W;
        int before = b.Kept;
        b.Whnf(w.Call("same", 1, 0, 0));
        Assert.True(b.Kept > before);
        b.PutEverywhere(b.Eval(w.App(w.C("k"), w.Atom(3))));
        Assert.Equal(b.Eval(w.K(3, 0, 1)), b.Whnf(w.Call("same", 1, 0, 1))); // The entry is the one consulted.
        Bench.Field("_scratchDepth").SetValue(b.Checker, 1);
        Assert.Equal(b.Eval(w.K(1, 0, 2)), b.Whnf(w.Call("same", 1, 0, 2)));
        int kept = b.Kept;
        Assert.Equal(b.Eval(w.K(2, 0, 2)), b.Whnf(w.Call("same", 2, 0, 2)));
        Assert.Equal(kept, b.Kept);
        Bench.Field("_scratchDepth").SetValue(b.Checker, 0);
    }

    // The function at the end writes the record down, so the wanted field comes without the record.
    [Fact]
    public void A_field_behind_a_chain_is_the_one_asked_for()
    {
        var b = new Bench();
        World w = b.W;
        for (int round = 0; round < 3; round++)
            for (int y = 0; y < 4; y++)
                for (int x = 0; x < 4; x++)
                {
                    ExprId record = w.App(w.C("r"), w.App(w.C("made"), w.Atom(y)), w.Atom(x));
                    Assert.Equal(b.Eval(w.App(w.C("k"), w.Atom(x))), b.Read(record, "M", 0));
                    Assert.Equal(b.Eval(w.Atom(y)), b.Read(record, "M", 1));
                    Assert.Null(b.Read(record, "M", 2));
                    Assert.Equal(b.Eval(w.K(x, y, 0)), b.Whnf(w.App(w.C("op"), record, w.Atom(y), w.Atom(0))));
                }
    }

    // One side cannot take a step and both have free variables: #1 and #0 are the two binders.
    [Fact]
    public void A_value_that_meets_a_finished_one_is_reduced_to_the_end()
    {
        var w = new World();
        ExprId Made(ExprId x, ExprId y) => w.App(w.C("three"), x, w.App(w.C("two"), y));
        for (uint i = 0; i < 2; i++)
        {
            ExprId x = w.V(i), y = w.V(1 - i);
            Assert.True(w.Same(w.App(w.C("d2"), x, y), Made(x, y)));
            Assert.False(w.Same(w.App(w.C("d2"), x, y), Made(y, x)));
            Assert.True(w.Same(w.App(w.C("d1"), x, y), Made(y, x)));
            Assert.False(w.Same(w.App(w.C("d2"), x, y), w.App(w.C("two"), y)));
            Assert.False(w.Same(w.App(w.C("d2"), x, y), w.C("one")));
            Assert.True(w.Same(w.App(w.C("pick1"), x, y), x));
            Assert.False(w.Same(w.App(w.C("pick1"), x, y), y));
            Assert.True(w.Same(w.App(w.C("pick1"), x, w.Atom(1)), x));
            Assert.True(w.Same(w.App(w.C("pick"), x, w.Atom(1)), w.Atom(1)));
            Assert.False(w.Same(w.App(w.C("pick"), x, w.Atom(1)), w.Atom(2)));
            Assert.True(w.Same(w.App(w.C("sort"), x), w.Type));
            Assert.False(w.Same(w.App(w.C("sort"), x), w.C("W")));
            Assert.True(w.Same(w.App(w.C("type"), x), w.C("W")));
            Assert.False(w.Same(w.App(w.C("type"), x), w.C("M")));
        }
    }

    // Eta still applies when the finished side is a function or a record and the other one is stuck.
    [Fact]
    public void A_stuck_value_meets_a_function_or_a_record_through_eta()
    {
        var w = new World();
        w.Define("mAgain", w.Pi(w.T, w.C("M")), w.Lam(w.T, w.C("m")));
        w.Define("kAgain", w.Pi(w.T, w.Two), w.Lam(w.T, w.App(w.C("k"), w.V(0))));
        ExprId again = w.App(w.C("mAgain"), w.V(0)), m = w.C("m");
        Assert.True(w.Same(again, w.App(w.C("mkM"), w.Proj("M", 0, m), w.Proj("M", 1, m))));
        Assert.False(w.Same(again, w.App(w.C("mkM"), w.Proj("M", 0, m), w.V(0))));
        Assert.True(w.Same(w.App(w.C("kAgain"), w.V(1)), w.Lam(w.T, w.Lam(w.T, w.App(w.C("k"), w.V(3), w.V(1), w.V(0))))));
        Assert.False(w.Same(w.App(w.C("kAgain"), w.V(1)), w.Lam(w.T, w.Lam(w.T, w.App(w.C("k"), w.V(3), w.V(0), w.V(1))))));
        // The field of a record that is none is finished too.
        w.Define("eAgain", w.Pi(w.T, w.T), w.Lam(w.T, w.App(w.C("e"), w.App(w.C("mAgain"), w.V(0)))));
        w.Define("eTwice", w.Pi(w.T, w.T), w.Lam(w.T, w.App(w.C("eAgain"), w.V(0))));
        Assert.True(w.Same(w.App(w.C("eTwice"), w.V(0)), w.Proj("M", 1, m)));
        Assert.False(w.Same(w.App(w.C("eTwice"), w.V(0)), w.V(0)));
        Assert.True(w.Same(w.App(w.C("op"), again, w.V(0), w.V(1)), w.App(w.Proj("M", 0, m), w.V(0), w.V(1))));
        Assert.False(w.Same(w.App(w.C("op"), again, w.V(0), w.V(1)), w.App(w.Proj("M", 0, m), w.V(1), w.V(0))));
    }

    [Fact]
    public void Stopped_reductions_leave_nothing_wrong_behind()
    {
        for (int limit = 1; limit <= 40; limit++)
        {
            var w = new World();
            ExprId prop = w.A.Sort(LevelArena.Zero);
            w.Axiom("Is", w.Pi(w.C("W"), prop));
            w.Axiom("is", w.Pi(w.C("W"), w.App(w.C("Is"), w.V(0))));
            ExprId x = w.V(1), y = w.Call("swap", 1, 2, 3);
            ExprId Claim(ExprId value) => w.Pi(w.T, w.Pi(w.T, w.App(w.C("Is"), value)));
            ExprId Proof(ExprId value) => w.Lam(w.T, w.Lam(w.T, w.App(w.C("is"), value)));
            ExprId Made(ExprId first, ExprId second) => w.App(w.C("three"), first, w.App(w.C("two"), second));
            ExprId left = w.App(w.C("d2"), x, y), right = Made(x, w.K(1, 3, 2)), other = Made(x, w.K(1, 2, 3));
            long whole = w.Tc.FuelPerDeclaration;
            w.Tc.FuelPerDeclaration = limit;
            try { w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("t"), [], Claim(left), Proof(right)); }
            catch (BudgetExceededException) { }
            w.Tc.FuelPerDeclaration = whole;
            w.Tc.ResetFuel();
            for (int round = 0; round < 2; round++)
            {
                Assert.True(w.Same(left, right));
                Assert.False(w.Same(left, other));
            }
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("good"), [], Claim(left), Proof(right));
            Assert.Throws<TypeCheckException>(() => w.Tc.AddDeclaration(
                ConstantKind.Theorem, w.N("bad"), [], Claim(left), Proof(other)));
        }
    }
}
#endif
