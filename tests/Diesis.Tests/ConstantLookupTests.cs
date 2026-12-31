// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Unfolding, recursors and field reads find almost every constant with one read of a table.
/// Where that read says nothing they ask the ordinary lookup. Both ways have to give the same
/// answer, and a constant that may not be seen yet is found by neither.
/// </summary>
public sealed class ConstantLookupTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;

    private sealed class World
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        private readonly TypeChecker _tc;
        private readonly Env _env = new();
        private readonly ExprArena _a;
        public ExprId First { get; }
        public ExprId Second { get; }
        public ExprId Defined { get; }
        public ExprId Made { get; }
        public ExprId Maker { get; }
        public ExprId Reduced { get; }

        public World()
        {
            _a = new ExprArena(_levels);
            _tc = new TypeChecker(_env, _a) { UseValueChecker = true, MotiveUniverse = N("u") };
            LevelId one = _levels.Literal(1);
            ExprId type = _a.Sort(one), A = Axiom("A", type), B = Axiom("B", type);
            First = Axiom("a", A);
            Second = Axiom("b", B);
            // inductive Pair (X Y : Type) | mk (x : X) (y : Y)
            NameId pair = N("Pair"), mk = N("mk");
            ExprId made = Apply(_a.Const(pair, []), _a.BVar(3), _a.BVar(2));
            _tc.AddInductive(
                new InductiveDecl(pair, [], Pi(type, Pi(type, type)), 2, 0,
                    [new ConstructorDecl(mk, Pi(type, Pi(type, Pi(_a.BVar(1), Pi(_a.BVar(1), made)))))]),
                N("rec"));
            _tc.AddDeclaration(ConstantKind.Definition, N("d"), [], A, First);
            Defined = _a.Const(N("d"), []);
            Maker = Apply(_a.Const(mk, []), A, B);
            Made = Apply(Maker, First, Second);
            ExprId whole = Apply(_a.Const(pair, []), A, B);
            Reduced = Apply(_a.Const(N("rec"), [one]), A, B, _a.Lam(N("x"), whole, A),
                _a.Lam(N("x"), A, _a.Lam(N("y"), B, _a.BVar(1))), Made);
        }

        public NameId N(string s) => _names.FromParts(s);
        public int Place(string name) => _env.Find(N(name))!.Order;
        private ExprId Pi(ExprId d, ExprId b) => _a.Forall(N("x"), d, b);

        public ExprId Apply(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = _a.App(f, x);
            return f;
        }

        private ExprId Axiom(string name, ExprId type)
        {
            _tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return _a.Const(N(name), []);
        }

        public ValueChecker Checker()
        {
            var checker = new ValueChecker(_tc, _env, _a, _levels);
            // The limits of a checker are set by its first judgment.
            checker.CheckDeclaration(ConstantKind.Definition, N("entry"), [], _a.Const(N("A"), []), First,
                order: 100, visibleBelow: int.MaxValue, builtinsMask: 0, checkState: null, readableState: 0, cancellation: null,
                resourceBudget: null, nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);
            checker.SetVisibilityForTesting(int.MaxValue);
            return checker;
        }
    }

    private static object? Ask(ValueChecker checker, string method, params object[] arguments)
        => typeof(ValueChecker).GetMethod(method, Hidden)!.Invoke(checker, arguments);

    private static uint Value(ValueChecker checker, ExprId term)
        => (uint)Ask(checker, "Eval", term, ValueStore.EmptyEnv, ValueStore.EmptySub)!;

    // Without this the one read says nothing about any constant.
    private static ValueChecker Ordinary(ValueChecker checker, bool ordinary)
    {
        if (ordinary) typeof(ValueChecker).GetProperty("CheckDeclaredLevels", Hidden)!.SetValue(checker, false);
        return checker;
    }

    private static uint? Field(World w, ValueChecker checker, uint value, string structure, uint field)
    {
        object[] arguments = [value, w.N(structure), field, 0u];
        bool found = (bool)Ask(checker, "TryConstructorField", arguments)!;
        return found ? (uint)arguments[3] : null;
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_definition_unfolds_only_where_it_may_be_seen(bool ordinary)
    {
        var w = new World();
        ValueChecker checker = Ordinary(w.Checker(), ordinary);
        uint value = Value(checker, w.Defined);
        Assert.Equal(w.N("d"), ((ConstantInfo)Ask(checker, "DeltaTarget", value)!).Name);
        checker.SetVisibilityForTesting(w.Place("d"));
        Assert.Null(Ask(checker, "DeltaTarget", value));
        checker.SetVisibilityForTesting(w.Place("d") + 1);
        Assert.NotNull(Ask(checker, "DeltaTarget", value));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_recursor_reduces_only_where_it_may_be_seen(bool ordinary)
    {
        var w = new World();
        ValueChecker hidden = Ordinary(w.Checker(), ordinary), checker = Ordinary(w.Checker(), ordinary);
        uint value = Value(hidden, w.Reduced);
        hidden.SetVisibilityForTesting(w.Place("rec"));
        Assert.Equal(value, Ask(hidden, "ReduceCoreValue", value, false));
        value = Value(checker, w.Reduced);
        Assert.Equal(Value(checker, w.First), Ask(checker, "ReduceCoreValue", value, false));
    }

#if DIESIS_PLACES
    // What is kept says the latest constant it was found from, so both ways have to note what they read.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Every_constant_that_is_read_is_noted(bool ordinary)
    {
        var w = new World();
        ValueChecker checker = Ordinary(w.Checker(), ordinary);
        uint defined = Value(checker, w.Defined), made = Value(checker, w.Made), reduced = Value(checker, w.Reduced);
        FieldInfo latest = typeof(ValueChecker).GetField("_subtreeMaxOrder", Hidden)!;
        int After(Action read)
        {
            latest.SetValue(checker, -1);
            read();
            return (int)latest.GetValue(checker)!;
        }
        Assert.Equal(w.Place("d"), After(() => Ask(checker, "DeltaTarget", defined)));
        Assert.Equal(w.Place("mk"), After(() => Field(w, checker, made, "Pair", 0)));
        Assert.Equal(w.Place("rec"), After(() => Ask(checker, "ReduceCoreValue", reduced, false)));
    }
#endif

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_field_is_read_from_a_whole_constructor_of_its_structure_only(bool ordinary)
    {
        var w = new World();
        ValueChecker checker = Ordinary(w.Checker(), ordinary);
        uint made = Value(checker, w.Made);
        Assert.Equal(Value(checker, w.First), Field(w, checker, made, "Pair", 0));
        Assert.Equal(Value(checker, w.Second), Field(w, checker, made, "Pair", 1));
        Assert.Null(Field(w, checker, made, "Pair", 2));
        Assert.Null(Field(w, checker, made, "A", 0));
        foreach (ExprId other in (ExprId[])[w.Maker, w.Apply(w.Maker, w.First), w.Apply(w.Made, w.First), w.Defined])
            for (uint field = 0; field < 3; field++)
                Assert.Null(Field(w, checker, Value(checker, other), "Pair", field));
        checker.SetVisibilityForTesting(w.Place("mk"));
        Assert.Null(Field(w, checker, made, "Pair", 0));
    }
}
