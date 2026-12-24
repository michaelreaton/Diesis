// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

public sealed class Round39Slot318FieldTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    // R has two entries. The first reads both arguments in reverse order,
    // the second reads a nested application and repeats the older argument.
    private sealed class World
    {
        private readonly NameTable _names = new();
        internal readonly ExprArena Arena = new(new LevelArena());
        internal readonly TypeChecker Tc;
        internal readonly ExprId Flat, Nested;
        // IsDefEq prepares the direct checker. The declaration checker can
        // still hold the limits that applied before the test set its budget.
        internal ValueChecker Checker => (ValueChecker)typeof(TypeChecker)
            .GetMethod("GetDirectValueChecker", Hidden)!.Invoke(Tc, null)!;
        internal NameId N(string name) => _names.FromParts(name);
        internal ExprId C(string name) => Arena.Const(N(name), ReadOnlySpan<LevelId>.Empty);
        internal ExprId App(string name, params ExprId[] args) => args.Aggregate(C(name), Arena.App);
        internal ExprId G(ExprId a, ExprId b) => App("g", a, b);
        internal World()
        {
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = true, MotiveUniverse = N("u") };
            void Axiom(string name, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            ExprId sort = Arena.Sort(Arena.Levels.Literal(1));
            Axiom("T", sort);
            ExprId t = C("T");
            ExprId Pi(ExprId result) => Arena.Forall(N("x"), t, result);
            ExprId Lam(ExprId result) => Arena.Lam(N("x"), t, result);
            Axiom("g", Pi(Pi(t)));
            foreach (string name in new[] { "a", "b", "c" }) Axiom(name, t);
            Tc.AddInductive(new InductiveDecl(N("R"), [], sort, 0, 0,
                [new ConstructorDecl(N("mkR"), Pi(Pi(C("R"))))]), N("recR"));
            Flat = G(Arena.BVar(0), Arena.BVar(1));
            Nested = G(Flat, Arena.BVar(1));
            Tc.AddDeclaration(ConstantKind.Definition, N("build"), [], Pi(Pi(C("R"))),
                Lam(Lam(App("mkR", Flat, Nested))));
        }

        internal void Start()
        {
            Tc.ResetFuel();
            Assert.False(Tc.IsDefEq(C("a"), C("b")));
            Assert.Equal(Tc.FuelPerDeclaration, (long)typeof(ValueChecker).GetField("_fuelGranted", Hidden)!.GetValue(Checker)!);
            Assert.Equal(Tc.MaxTraverseStepsPerDeclaration, (long)typeof(ValueChecker).GetField("_maxTraverseSteps", Hidden)!.GetValue(Checker)!);
        }

        internal uint Epoch => (uint)typeof(ValueChecker).GetField("_revEpoch", Hidden)!.GetValue(Checker)!;
        internal uint Eval(ExprId expr)
            => (uint)typeof(ValueChecker).GetMethod("Eval", Hidden)!.Invoke(Checker,
                [expr, ValueStore.EmptyEnv, ValueStore.EmptySub])!;

        // A public read can also find an already materialized record.
        // Exercise the definition's field itself as well as the complete read.
        internal uint Select(uint target, string name, ExprId selected)
        {
            var env = (Env)typeof(ValueChecker).GetField("_env", Hidden)!.GetValue(Checker)!;
            object?[] args = [null, target, env.Find(N(name))!, selected, default(NameId)];
            typeof(ValueChecker).GetMethod("SelectField", Hidden)!.Invoke(Checker, args);
            object view = args[0]!;
            return (uint)view.GetType().GetField("Value", Hidden)!.GetValue(view)!;
        }

        internal uint Read(uint target, uint field)
        {
            object?[] args = [target, N("R"), field, null];
            bool ok = (bool)typeof(ValueChecker).GetMethod("ReadField", Hidden)!.Invoke(Checker, args)!;
            Assert.True(ok);
            return (uint)args[3]!;
        }
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    public void Read_the_selected_field_of_each_new_call(int field)
    {
        var w = new World();
        w.Start();
        foreach (var (left, right) in new[] { ("a", "b"), ("b", "a"), ("c", "b"), ("a", "c") })
        {
            ExprId x = w.C(left), y = w.C(right);
            uint record = w.Eval(w.App("build", x, y));
            uint wanted = w.Eval(field == 0 ? w.G(y, x) : w.G(w.G(y, x), x));
            uint other = w.Eval(field == 0 ? w.G(x, y) : w.G(w.G(y, x), y));
            uint before = w.Epoch;
            Assert.Equal(wanted, w.Select(record, "build", field == 0 ? w.Flat : w.Nested));
            Assert.Equal(before, w.Epoch);
            uint result = w.Read(record, (uint)field);
            Assert.Equal(wanted, result);
            Assert.NotEqual(other, result);
            Assert.Equal(before, w.Epoch);
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Explicit_limits_keep_the_ordinary_read(bool fuel)
    {
        var w = new World();
        if (fuel) w.Tc.FuelPerDeclaration = 1_000_000;
        else w.Tc.MaxTraverseStepsPerDeclaration = 1_000_000;
        w.Start();
        ExprId x = w.C("a"), y = w.C("b");
        uint record = w.Eval(w.App("build", x, y));
        uint wanted = w.Eval(w.G(w.G(y, x), x));
        uint before = w.Epoch;
        Assert.Equal(wanted, w.Select(record, "build", w.Nested));
        Assert.NotEqual(before, w.Epoch);
        Assert.Equal(wanted, w.Read(record, 1));
        Assert.NotEqual(before, w.Epoch);
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    public void The_field_uses_the_universe_of_its_own_call(int field)
    {
        var w = new World();
        ExprArena a = w.Arena;
        NameId u = w.N("level");
        ExprId t = w.C("T");
        ExprId Arrow(ExprId body) => a.Forall(w.N("x"), t, body);
        ExprId H(LevelId level, ExprId arg) => a.App(a.Const(w.N("h"), [level]), arg);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("h"), [u], Arrow(t), null);
        LevelId parameter = a.Levels.Param(u);
        ExprId x = a.BVar(0);
        ExprId flat = H(parameter, x), nested = H(parameter, w.G(x, x));
        ExprId body = w.App("mkR", flat, nested);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("poly"), [u], Arrow(w.C("R")), a.Lam(w.N("x"), t, body));
        w.Start();
        ExprId arg = w.C("b");
        ExprId payload = field == 0 ? arg : w.G(arg, arg);
        for (int i = 0; i < 4; i++)
        {
            LevelId level = a.Levels.Literal(i);
            uint record = w.Eval(a.App(a.Const(w.N("poly"), [level]), arg));
            uint result = w.Read(record, (uint)field);
            Assert.Equal(result, w.Select(record, "poly", field == 0 ? flat : nested));
            Assert.Equal(w.Eval(H(level, payload)), result);
            Assert.NotEqual(w.Eval(H(a.Levels.Literal(i + 1), payload)), result);
        }
    }

    [Fact]
    public void Projections_are_distinct_in_either_order()
    {
        var w = new World();
        ExprId x = w.C("a"), y = w.C("b");
        ExprId record = w.App("build", x, y);
        ExprId first = w.Arena.Proj(w.N("R"), 0, record);
        ExprId second = w.Arena.Proj(w.N("R"), 1, record);
        for (int i = 0; i < 5; i++)
        {
            w.Tc.ResetFuel();
            Assert.True(w.Tc.IsDefEq(first, w.G(y, x)));
            Assert.True(w.Tc.IsDefEq(second, w.G(w.G(y, x), x)));
            Assert.False(w.Tc.IsDefEq(first, second));
            Assert.False(w.Tc.IsDefEq(second, first));
        }
    }
}
#endif
