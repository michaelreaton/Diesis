// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// When a step of a recursion leads to the call of another recursor, only the branch that its major
/// premise selects is built. The value has to be the one that the whole call reduces to.
/// </summary>
/// <remarks>
/// Every body below stands in the step of one recursion on a number, once in a definition, which may choose a
/// branch by its own code, and once in the bare call, which may not. The terms are compared with what they
/// should be, and then each with each in both kernels, of which the one on terms builds every call.
/// </remarks>
public sealed class Round39Slot310BranchTests
{
    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena A { get; }
        internal TypeChecker Tc { get; }
        internal ExprId Nat => C("Nat");
        internal ExprId Bool => C("Bool");
        internal ExprId True => Of("Bool", "true");
        internal ExprId False => Of("Bool", "false");
        internal List<(string What, ExprId Term, ExprId Value)> Cases { get; } = [];

        internal World(bool useValueChecker)
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { UseValueChecker = useValueChecker, MotiveUniverse = N("u") };
            TestBuiltins.Reserve(Names, A, Tc).AddNat().AddBool().AddAdd();
            ExprId type = A.Sort(Levels.Literal(1)), prop = A.Sort(LevelArena.Zero);
            foreach (string x in (string[])["a", "b", "c"]) Add(x, Nat, null);
            Add("flag", Bool, null);
            Add("g", Pi(Nat, Nat, Nat), null);
            Add("g1", Pi(Nat, Nat), Lam([Nat], App(Of("Nat", "succ"), V(0))));
            Add("isZero", Pi(Nat, Bool), Lam([Nat], Rec("Nat", Bool, [True, Lam([Nat, Bool], False)], V(0))));

            Type("Tri", type, ("none", C("Tri")), ("one", Pi(Nat, C("Tri"))), ("two", Pi(Nat, Nat, Bool, C("Tri"))));
            Type("Pair", type, ("mk", Pi(Nat, Nat, C("Pair"))));
            Type("Unit", type, ("unit", C("Unit")));
            Type("Wide", type, ("mk", Pi([.. Enumerable.Repeat(Nat, 34), C("Wide")])), ("few", Pi([.. Enumerable.Repeat(Nat, 30), C("Wide")])));
            // A proof whose recursor reads a field that the type tells, so the major premise stays as it is written.
            Tc.AddInductive(new InductiveDecl(N("Of"), [], Pi(Nat, prop), 0, 1,
                [new ConstructorDecl(Names.Str(N("Of"), "mk"), Pi(Nat, App(C("Of"), V(0))))]), Names.Str(N("Of"), "rec"));
            Type("List", type, ("nil", C("List")), ("cons", Pi(Nat, C("List"), C("List"))));
            Tc.AddInductive(new InductiveDecl(N("Is"), [], Pi(Bool, prop), 0, 1,
                [new ConstructorDecl(Names.Str(N("Is"), "mk"), App(C("Is"), True))]), Names.Str(N("Is"), "rec"));
            Add("pair", C("Pair"), null);
            Add("tri", C("Tri"), null);
            Add("someUnit", C("Unit"), null);
            Add("ofThree", App(C("Of"), Lit(3)), App(Of("Of", "mk"), Lit(3)));
            Add("is", App(C("Is"), App(C("isZero"), Lit(0))), null);
            Add("isFlag", App(C("Is"), C("flag")), null);
            // tri3 0 = none, tri3 1 = one 0, tri3 (n + 2) = two (n + 1) n true
            Add("tri3", Pi(Nat, C("Tri")), Lam([Nat], Rec("Nat", C("Tri"), [Of("Tri", "none"),
                Lam([Nat, C("Tri")], Rec("Nat", C("Tri"), [App(Of("Tri", "one"), V(1)),
                    Lam([Nat, C("Tri")], App(Of("Tri", "two"), V(3), V(1), True))], V(1)))], V(0))));

            ExprId a = C("a"), b = C("b"), c = C("c"), flag = C("flag");
            // In a body, 1 is the number below the one recursed on, 0 the value for it.
            ExprId zero = App(C("isZero"), V(1)), down = V(0), below = V(1);

            Case("one of two", Bool2(Nat, G(a, down), b, zero), 1, b);
            Case("the other of two", Bool2(Nat, G(a, down), b, zero), 3, G(a, G(a, b)));
            Case("a choice in a choice", Bool2(Nat, Bool2(Nat, G(down, a), G(down, b), App(C("isZero"), Lit(3))), c, zero), 3, G(G(c, a), a));
            Case("no way to tell", Bool2(Nat, a, b, flag), 1, Bool2(Nat, a, b, flag));
            Case("no way to tell inside", Bool2(Nat, Bool2(Nat, a, down, flag), b, zero), 2, Bool2(Nat, a, b, flag));

            ExprId fields = Rec("Tri", Nat, [a, Lam([Nat], G(V(0), V(1))), Lam([Nat, Nat, Bool], G(V(2), V(1)))], App(C("tri3"), below));
            Case("no field", fields, 1, a);
            Case("one field", fields, 2, G(Lit(0), a));
            Case("two fields of three", fields, 3, G(Lit(1), Lit(0)));
            ExprId last = Rec("Tri", Nat, [a, Lam([Nat], b), Lam([Nat, Nat, Bool], Bool2(Nat, a, V(1), V(0)))], App(C("tri3"), below));
            Case("a choice on a field", last, 5, Lit(2));
            Case("a field that is not used", last, 2, b);
            Case("a function for a branch", Rec("Tri", Nat, [a, App(C("g"), b), Lam([Nat], Lam([Nat, Bool], G(V(0 + 1), V(2))))], App(C("tri3"), below)), 2, G(b, Lit(0)));
            Case("a function for a longer branch", Rec("Pair", Nat, [C("g")], App(Of("Pair", "mk"), down, below)), 2, G(G(a, Lit(0)), Lit(1)));
            Case("a stuck value of three", Rec("Tri", Nat, [a, Lam([Nat], b), Lam([Nat, Nat, Bool], c)], C("tri")), 1,
                Rec("Tri", Nat, [a, Lam([Nat], b), Lam([Nat, Nat, Bool], c)], C("tri")));

            ExprId toNat = Pi(Nat, Nat);
            Case("an argument after the major premise", App(Bool2(toNat, Lam([Nat], G(V(0), V(1))), Lam([Nat], G(b, V(0))), zero), G(a, below)), 1, G(b, G(a, Lit(0))));
            Case("an argument after it, the other branch", App(Bool2(toNat, Lam([Nat], G(V(0), V(1))), Lam([Nat], G(b, V(0))), zero), G(a, below)), 2,
                G(G(a, Lit(1)), G(b, G(a, Lit(0)))));
            Case("two arguments for one binder", App(Bool2(Pi(Nat, Nat, Nat), C("g"), Lam([Nat], App(C("g"), V(0))), zero), a, below), 1, G(a, Lit(0)));
            Case("two arguments for none", App(Bool2(Pi(Nat, Nat, Nat), C("g"), Lam([Nat], App(C("g"), V(0))), zero), a, below), 2, G(a, Lit(1)));
            Case("fields and arguments", App(Rec("Tri", toNat, [Lam([Nat], V(0)), Lam([Nat, Nat], G(V(0), V(1))), Lam([Nat, Nat, Bool, Nat], G(V(3), G(V(2), V(0))))],
                App(C("tri3"), below)), c), 3, G(Lit(1), G(Lit(0), c)));

            Case("a structure that is no constructor", Rec("Pair", Nat, [Lam([Nat, Nat], G(V(0), V(1)))], C("pair")), 1,
                G(A.Proj(N("Pair"), 1, C("pair")), A.Proj(N("Pair"), 0, C("pair"))));
            Case("a number, zero", Rec("Nat", Nat, [b, Lam([Nat, Nat], G(V(1), V(0)))], below), 1, b);
            Case("a number that needs its hypothesis", Rec("Nat", Nat, [b, Lam([Nat, Nat], G(V(1), V(0)))], below), 3, G(Lit(1), G(Lit(0), b)));
            Case("a list that needs its hypothesis", Rec("List", Nat, [b, Lam([Nat, C("List"), Nat], G(V(2), V(0)))],
                App(Of("List", "cons"), below, App(Of("List", "cons"), a, Of("List", "nil")))), 2, G(Lit(1), G(a, b)));
            Case("a list, the end", Rec("List", Nat, [b, Lam([Nat, C("List"), Nat], G(V(2), V(0)))], Of("List", "nil")), 2, b);
            Case("a proof as major premise", Is(G(a, below), App(C("isZero"), Lit(0)), C("is")), 2, G(a, Lit(1)));
            Case("a proof that tells nothing", Is(G(a, b), flag, C("isFlag")), 2, Is(G(a, b), flag, C("isFlag")));
            ExprId[] many = [.. Enumerable.Range(0, 34).Select(i => i == 0 ? below : i == 33 ? a : b)];
            ExprId[] ways = [Lam([.. Enumerable.Repeat(Nat, 34)], G(V(33), V(0))), Lam([.. Enumerable.Repeat(Nat, 30)], G(V(29), G(V(30), V(0))))];
            Case("more fields than there is room for", Rec("Wide", Nat, ways, App(Of("Wide", "mk"), many)), 3, G(Lit(2), a));
            Case("as many fields as there is room for", Rec("Wide", Nat, ways, App(Of("Wide", "few"), many[..30])), 1, G(Lit(0), G(a, b)));
            Case("a type with one value", Rec("Unit", Nat, [G(a, below)], C("someUnit")), 2, G(a, Lit(1)));
            Case("a value that has to be unfolded", Rec("Tri", Nat, [a, Lam([Nat], G(V(0), V(0))), Lam([Nat, Nat, Bool], c)], App(C("tri3"), App(C("g1"), Lit(0)))), 2, G(Lit(0), Lit(0)));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        internal ExprId Of(string type, string constructor) => A.Const(Names.Str(N(type), constructor), []);
        internal ExprId V(int i) => A.BVar((uint)i);
        internal ExprId Lit(ulong n) => A.NatLit(n);
        internal ExprId G(ExprId x, ExprId y) => App(C("g"), x, y);
        internal ExprId Pi(params ExprId[] types)
        {
            ExprId t = types[^1];
            for (int i = types.Length - 2; i >= 0; i--) t = A.Forall(N("x"), types[i], t);
            return t;
        }
        internal ExprId Lam(ExprId[] types, ExprId body)
        {
            for (int i = types.Length - 1; i >= 0; i--) body = A.Lam(N("x"), types[i], body);
            return body;
        }
        internal ExprId App(ExprId f, params ExprId[] args) => args.Aggregate(f, (g, x) => A.App(g, x));

        /// <summary>The recursor of a type without parameters, for a result of one type.</summary>
        internal ExprId Rec(string type, ExprId result, ExprId[] minors, ExprId major)
            => App(App(A.Const(Names.Str(N(type), "rec"), [Levels.Literal(1)]), Lam([C(type)], result)), [.. minors, major]);
        internal ExprId Bool2(ExprId result, ExprId whenFalse, ExprId whenTrue, ExprId major) => Rec("Bool", result, [whenFalse, whenTrue], major);
        private ExprId Is(ExprId value, ExprId flag, ExprId proof) => App(A.Const(Names.Str(N("Is"), "rec"), [Levels.Literal(1)]),
            Lam([Bool, App(C("Is"), V(0))], Nat), value, flag, proof);

        internal void Add(string name, ExprId type, ExprId? value) => Tc.AddDeclaration(
            value is null ? ConstantKind.Axiom : ConstantKind.Definition, N(name), [], type, value);
        private void Type(string name, ExprId sort, params (string Name, ExprId Type)[] constructors) => Tc.AddInductive(
            new InductiveDecl(N(name), [], sort, 0, 0, [.. constructors.Select(c => new ConstructorDecl(Names.Str(N(name), c.Name), c.Type))]),
            Names.Str(N(name), "rec"));

        /// <summary>A recursion with this step and <c>a</c> for zero, at a number, as a definition and written out.</summary>
        private void Case(string what, ExprId step, ulong at, ExprId value)
        {
            string name = "f" + Cases.Count;
            Add(name, Pi(Nat, Nat), Lam([Nat], Rec("Nat", Nat, [C("a"), Lam([Nat, Nat], step)], V(0))));
            Cases.Add((what, App(C(name), Lit(at)), value));
            Cases.Add((what + ", written out", Rec("Nat", Nat, [C("a"), Lam([Nat, Nat], step)], Lit(at)), value));
        }
    }

    [Fact]
    public void The_chosen_branch_is_what_the_call_reduces_to()
    {
        foreach (bool kernel in (bool[])[true, false])
        {
            var w = new World(kernel);
            foreach ((string what, ExprId term, ExprId value) in w.Cases)
            {
                Assert.True(w.Tc.IsDefEq(term, value), $"{what}, values: {kernel}");
                Assert.True(w.Tc.IsDefEq(value, term), $"{what}, turned round, values: {kernel}");
            }
        }
    }

    [Fact]
    public void Both_kernels_agree_on_every_pair()
    {
        World values = new(true), terms = new(false);
        int equal = 0, unequal = 0;
        for (int i = 0; i < values.Cases.Count; i++)
        {
            for (int j = 0; j < values.Cases.Count; j++)
            {
                bool answer = values.Tc.IsDefEq(values.Cases[i].Term, values.Cases[j].Value);
                Assert.True(answer == terms.Tc.IsDefEq(terms.Cases[i].Term, terms.Cases[j].Value), $"{values.Cases[i].What} and {values.Cases[j].What}");
                if (answer) equal++; else unequal++;
            }
        }
        Assert.True(equal > values.Cases.Count && unequal > 10 * equal, $"{equal} equal, {unequal} unequal");
    }

    [Fact]
    public void Terms_of_one_shape_with_other_constants_are_told_apart()
    {
        // The same place in the table may be asked for by the code of many terms, before and after a failed check.
        var w = new World(true);
        for (uint i = 0; i < 600; i++)
        {
            ExprId step = w.Bool2(w.Nat, w.G(w.Lit(i), w.V(0)), w.Lit(1_000 + i), w.App(w.C("isZero"), w.V(1)));
            w.Add("h" + i, w.Pi(w.Nat, w.Nat), w.Lam([w.Nat], w.Rec("Nat", w.Nat, [w.C("a"), w.Lam([w.Nat, w.Nat], step)], w.V(0))));
            ExprId call = w.App(w.C("h" + i), w.Lit(2));
            Assert.True(w.Tc.IsDefEq(call, w.G(w.Lit(i), w.Lit(1_000 + i))));
            Assert.False(w.Tc.IsDefEq(call, w.G(w.Lit(i), w.Lit(1_001 + i))));
            if (i % 50 == 7) Assert.Throws<TypeCheckException>(() => w.Add("bad", w.Nat, w.Nat));
        }
        for (uint i = 0; i < 600; i++)
            Assert.True(w.Tc.IsDefEq(w.App(w.C("h" + i), w.Lit(1)), w.Lit(1_000 + i)));
    }

    [Fact]
    public void Many_calls_in_one_comparison_are_told_apart() => DriverStack.Run(() =>
    {
        // In one comparison nothing is reset, and more calls are read than the table has places for.
        const int Calls = 6_000;
        foreach (int wrong in (int[])[-1, 0, 4_321])
        {
            var w = new World(true);
            ExprId terms = w.Lit(0), values = w.Lit(0);
            for (int i = 0; i < Calls; i++)
            {
                ExprId step = w.Bool2(w.Nat, w.C("a"), w.G(w.Lit((ulong)i), w.V(1)), w.App(w.C("isZero"), w.V(1)));
                terms = w.G(terms, w.Rec("Nat", w.Nat, [w.C("a"), w.Lam([w.Nat, w.Nat], step)], w.Lit(1)));
                values = w.G(values, w.G(w.Lit((ulong)(i == wrong ? i + 1 : i)), w.Lit(0)));
            }
            w.A.Mark(); // the terms before it count as lasting ones, whose calls are kept
            Assert.Equal(wrong < 0, w.Tc.IsDefEq(terms, values));
        }
    });

    [Fact]
    public void A_call_is_forgotten_with_its_term()
    {
        // Every round makes other terms with the ids of the round before.
        var w = new World(true);
        var ids = new HashSet<uint>();
        for (ulong i = 0; i < 50; i++)
        {
            ExprArena.ArenaMark mark = w.A.Mark();
            ExprId value = w.Lit(1_000 + i), other = w.Lit(2_000 + i);
            ExprId step = i % 2 == 0 ? w.Bool2(w.Nat, value, w.V(1), w.App(w.C("isZero"), w.V(1)))
                : w.Bool2(w.Nat, w.V(1), value, w.App(w.C("isZero"), w.V(1)));
            ids.Add(step.Value);
            ExprId call = w.Rec("Nat", w.Nat, [w.C("a"), w.Lam([w.Nat, w.Nat], step)], w.Lit(i % 2 == 0 ? 2UL : 1UL));
            // Behind a second mark the terms count as lasting ones, before it as passing ones.
            if (i % 4 >= 2) w.A.Mark();
            Assert.True(w.Tc.IsDefEq(call, value));
            Assert.False(w.Tc.IsDefEq(call, other));
            w.A.RollbackTo(mark);
        }
        Assert.True(ids.Count < 50);
    }

    [Fact]
    public void A_call_with_the_wrong_number_of_levels_stays()
    {
        World values = new(true), terms = new(false);
        foreach (World w in (World[])[values, terms])
        {
            ExprId Call(params LevelId[] levels)
            {
                ExprId head = w.A.Const(w.Names.Str(w.N("Bool"), "rec"), levels);
                ExprId step = w.App(head, w.Lam([w.Bool], w.Nat), w.C("a"), w.C("b"), w.App(w.C("isZero"), w.V(1)));
                return w.Rec("Nat", w.Nat, [w.C("a"), w.Lam([w.Nat, w.Nat], step)], w.Lit(1));
            }
            LevelId one = w.Levels.Literal(1);
            Assert.True(w.Tc.IsDefEq(Call(one), w.C("b")));
            Assert.False(w.Tc.IsDefEq(Call(), w.C("b")));
            Assert.False(w.Tc.IsDefEq(Call(one, one), w.C("b")));
        }
    }

    [Fact]
    public void A_proof_as_major_premise_is_taken_as_both_kernels_take_it()
    {
        World values = new(true), terms = new(false);
        foreach (string proof in (string[])["ofThree", "written"])
        {
            bool Answer(World w, ExprId wanted)
            {
                ExprId major = proof == "written" ? w.App(w.Of("Of", "mk"), w.Lit(3)) : w.C(proof);
                ExprId step = w.App(w.A.Const(w.Names.Str(w.N("Of"), "rec"), [w.Levels.Literal(1)]),
                    w.Lam([w.Nat, w.App(w.C("Of"), w.V(0))], w.Nat), w.Lam([w.Nat], w.G(w.V(0), w.V(2))), w.Lit(3), major);
                return w.Tc.IsDefEq(w.Rec("Nat", w.Nat, [w.C("a"), w.Lam([w.Nat, w.Nat], step)], w.Lit(2)), wanted);
            }
            Assert.Equal(Answer(terms, terms.G(terms.Lit(3), terms.Lit(1))), Answer(values, values.G(values.Lit(3), values.Lit(1))));
            Assert.False(Answer(values, values.G(values.Lit(1), values.Lit(3))));
        }
    }
#if DIESIS_V5

    [Fact]
    public void The_branch_that_is_not_chosen_is_not_built()
    {
        long Steps(int size)
        {
            var w = new World(true);
            ExprId large = w.V(0);
            for (int i = 0; i < size; i++) large = w.G(large, w.V(1));
            ExprId step = w.Bool2(w.Nat, w.App(w.A.Const(w.Names.Str(w.N("Nat"), "succ"), []), w.V(0)), large, w.App(w.C("isZero"), w.Lit(1)));
            w.Add("big", w.Pi(w.Nat, w.Nat), w.Lam([w.Nat], w.Rec("Nat", w.Nat, [w.Lit(0), w.Lam([w.Nat, w.Nat], step)], w.V(0))));
            ExprId call = w.App(w.C("big"), w.Lit(200));
            Assert.True(w.Tc.IsDefEq(call, w.Lit(200)));
            return w.Tc.TraverseStepsThisDeclaration;
        }
        long small = Steps(1), large = Steps(400);
        Assert.True(large < small + 5_000, $"{small} and {large} steps");
    }
#endif
}
