// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A type that was found once is given again for the same term under the same values. A table finds the
/// place by part of the key, so the rest of the key has to be compared. Each test brings two terms, or
/// one term under two values, to one place, where the first has a type and the second has none.
/// </summary>
public sealed class KeptJudgmentKeyTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ValueChecker Checker { get; }
        private int _order = 1 << 20;

        // A B T D : Type, P : T -> Type, some : (t : T) -> P t, use : (t : T) -> P t -> D, k : T -> T.
        // The type of the second argument of use names the first, so its value is needed.
        public World()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
            ExprId type = Arena.Sort(Levels.Literal(1));
            foreach (string s in (string[])["A", "B", "T", "D"]) Ax(s, type);
            Ax("P", Pi(C("T"), type));
            Ax("some", Pi(C("T"), App(C("P"), V(0))));
            Ax("use", Pi(C("T"), Pi(App(C("P"), V(0)), C("D"))));
            Ax("k", Pi(C("T"), C("T")));
            Checker = new ValueChecker(Tc, Env, Arena, Levels);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), []);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public void Ax(string name, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        // The term as an argument whose value is needed.
        public ExprId Used(ExprId term) => App(C("use"), term, App(C("some"), term));

        // Whether fun (x : outer) (y : inner) => body has the type outer -> inner -> result.
        public bool Holds(string outer, string inner, string result, ExprId body) => Holds(C(outer), C(inner), C(result), body);

        public bool Holds(ExprId outer, ExprId inner, ExprId result, ExprId body)
        {
            ExprId type = Pi(outer, Pi(inner, result));
            ExprId value = Arena.Lam(N("x"), outer, Arena.Lam(N("y"), inner, body));
            Exception? thrown = Record.Exception(() => Checker.CheckDeclaration(ConstantKind.Definition, N("case"), [], type,
                value, _order++, int.MaxValue, builtinsMask: 0, checkState: null, readableState: 0, cancellation: null,
                resourceBudget: null, nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous));
            Assert.True(thrown is null or TypeCheckException, thrown?.ToString());
            return thrown is null;
        }
    }

    // k (h x y) and k (h y x) differ in the order of the variables alone, below the arguments of k.
    [Fact]
    public void Two_applications_that_exchange_their_variables_are_two()
    {
        var w = new World();
        w.Ax("h", w.Pi(w.C("A"), w.Pi(w.C("B"), w.C("T"))));
        ExprId right = w.Used(w.App(w.C("k"), w.App(w.C("h"), w.V(1), w.V(0))));
        ExprId wrong = w.Used(w.App(w.C("k"), w.App(w.C("h"), w.V(0), w.V(1))));
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds("A", "B", "D", right));
            Assert.False(w.Holds("A", "B", "D", wrong));
            Assert.True(w.Holds("A", "B", "D", right));
            Assert.False(w.Holds("B", "A", "D", right));
            Assert.True(w.Holds("B", "A", "D", wrong));
        }
    }

    // k (f x) and k (x f), where the variable is the function.
    [Fact]
    public void Two_applications_of_different_variables_are_two()
    {
        var w = new World();
        ExprId function = w.Pi(w.C("A"), w.C("T"));
        ExprId right = w.Used(w.App(w.C("k"), w.App(w.V(1), w.V(0))));
        ExprId wrong = w.Used(w.App(w.C("k"), w.App(w.V(0), w.V(1))));
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds(function, w.C("A"), w.C("D"), right));
            Assert.False(w.Holds(function, w.C("A"), w.C("D"), wrong));
            Assert.True(w.Holds(w.C("A"), function, w.C("D"), wrong));
            Assert.False(w.Holds(w.C("A"), function, w.C("D"), right));
        }
    }

    // m (f a) (h f g) and m (g a) (h f g) differ in the function of the first argument alone.
    [Fact]
    public void Two_applications_that_apply_different_variables_are_two()
    {
        var w = new World();
        ExprId onA = w.Pi(w.C("A"), w.C("T")), onB = w.Pi(w.C("B"), w.C("T"));
        w.Ax("a", w.C("A"));
        w.Ax("h", w.Pi(onA, w.Pi(onB, w.C("T"))));
        w.Ax("m", w.Pi(w.C("T"), w.Pi(w.C("T"), w.C("T"))));
        ExprId both = w.App(w.C("h"), w.V(1), w.V(0));
        ExprId Of(uint function) => w.Used(w.App(w.C("m"), w.App(w.V(function), w.C("a")), both));
        ExprId right = Of(1), wrong = Of(0);
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds(onA, onB, w.C("D"), right));
            Assert.False(w.Holds(onA, onB, w.C("D"), wrong));
        }
    }

    // k (g s.1.1) and k (g s.2.1), where the two fields of s are boxes of different types.
    [Fact]
    public void Two_applications_that_read_a_field_of_different_fields_are_two()
    {
        var w = new World();
        ExprId type = w.Arena.Sort(w.Levels.Literal(1));
        ExprId Box(ExprId of) => w.App(w.C("Box"), of);
        w.Tc.AddInductive(new InductiveDecl(w.N("Box"), [], w.Pi(type, type), 1, 0,
            [new ConstructorDecl(w.Names.FromParts("Box", "mk"), w.Pi(type, w.Pi(w.V(0), Box(w.V(1)))))]), w.Names.FromParts("Box", "rec"));
        w.Tc.AddInductive(new InductiveDecl(w.N("S"), [], type, 0, 0,
            [new ConstructorDecl(w.Names.FromParts("S", "mk"), w.Pi(Box(w.C("A")), w.Pi(Box(w.C("B")), w.C("S"))))]), w.Names.FromParts("S", "rec"));
        w.Ax("g", w.Pi(w.C("A"), w.C("T")));
        ExprId Field(uint i) => w.Used(w.App(w.C("k"),
            w.App(w.C("g"), w.Arena.Proj(w.N("Box"), 0, w.Arena.Proj(w.N("S"), i, w.V(0))))));
        ExprId first = Field(0), second = Field(1);
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds("A", "S", "D", first));
            Assert.False(w.Holds("A", "S", "D", second));
        }
    }

    // k (g s.1) and k (g s.2) differ in the field alone.
    [Fact]
    public void Two_applications_that_read_different_fields_are_two()
    {
        var w = new World();
        w.Tc.AddInductive(new InductiveDecl(w.N("S"), [], w.Arena.Sort(w.Levels.Literal(1)), 0, 0,
            [new ConstructorDecl(w.Names.FromParts("S", "mk"), w.Pi(w.C("A"), w.Pi(w.C("B"), w.C("S"))))]), w.Names.FromParts("S", "rec"));
        w.Ax("g", w.Pi(w.C("A"), w.C("T")));
        ExprId Field(uint i) => w.Used(w.App(w.C("k"), w.App(w.C("g"), w.Arena.Proj(w.N("S"), i, w.V(0)))));
        ExprId first = Field(0), second = Field(1);
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds("A", "S", "D", first));
            Assert.False(w.Holds("A", "S", "D", second));
        }
    }

    // One term under two values that share a place in the table of copies.
    [Fact]
    public void Values_that_share_a_place_share_no_type()
    {
        var w = new World();
        w.Ax("g", w.Pi(w.C("A"), w.C("T")));
        w.Ax("a", w.C("A"));
        Assert.True(w.Holds("A", "B", "D", w.Used(w.App(w.C("k"), w.App(w.C("g"), w.V(1))))));
        MethodInfo infer = typeof(ValueChecker).GetMethod("Infer", Hidden, [typeof(ExprId), typeof(uint), typeof(uint), typeof(bool)])!;
        MethodInfo eval = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])!;
        uint Value(ExprId e) => (uint)eval.Invoke(w.Checker, [e, ValueStore.EmptyEnv, ValueStore.EmptySub])!;
        int places = ((Array)typeof(ValueChecker).GetField("_shifted", Hidden)!.GetValue(w.Checker)!).Length;
        // The key goes through a checksum in which equal places do not depend on the term.
        uint Place(uint value) => BitOperations.Crc32C(BitOperations.Crc32C(0u, value | ValueStore.CaptureTag), value) & (uint)(places - 2);

        uint a = Value(w.C("a")), other = 0;
        for (int i = 0; other == 0; i++)
        {
            Assert.True(i < 100_000, "no value shares the place");
            string name = "b" + i;
            w.Ax(name, w.C("B"));
            uint b = Value(w.C(name));
            if (Place(b) == Place(a)) other = b;
        }

        ExprId term = w.Used(w.App(w.C("k"), w.App(w.C("g"), w.V(0))));
        uint Under(uint value) => (uint)infer.Invoke(w.Checker,
            [term, w.Checker.StoreForTesting.EnvPush(ValueStore.EmptyEnv, value), ValueStore.EmptySub, true])!;
        Assert.Equal(Value(w.C("D")), Under(a));
        var thrown = Assert.Throws<TargetInvocationException>(() => Under(other));
        Assert.IsType<TypeCheckException>(thrown.InnerException);
    }

    // Two closed terms with one place in the table of closed terms, met in turn.
    [Fact]
    public void Closed_terms_that_share_a_place_share_no_type()
    {
        var w = new World();
        w.Ax("a", w.C("A"));
        w.Ax("toT", w.Pi(w.C("A"), w.C("T")));
        w.Ax("toD", w.Pi(w.C("A"), w.C("D")));
        ExprId a = w.C("a"), k = w.C("k"), toD = w.C("toD");
        ExprId good = w.App(w.C("toT"), a);
        int places = ((Array)typeof(ValueStore).GetField("_checkedExprSlots", Hidden)!.GetValue(w.Checker.StoreForTesting)!).Length;
        ExprId pad = k;
        while (((uint)w.Arena.End - good.Value) % (uint)places != 0) pad = w.Arena.App(pad, k);
        ExprId bad = w.App(toD, a);
        Assert.Equal(good.Value % (uint)places, bad.Value % (uint)places);
        Assert.NotEqual(good, bad);
        ExprId goodUse = w.App(k, good), badUse = w.App(k, bad);
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds("A", "B", "T", good));
            Assert.True(w.Holds("A", "B", "T", goodUse));
            Assert.False(w.Holds("A", "B", "T", badUse));
            Assert.True(w.Holds("A", "B", "D", bad));
            Assert.False(w.Holds("A", "B", "D", good));
        }
    }
}
