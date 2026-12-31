// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A projection reads its field from the definition that writes the record down, without
/// evaluating the other fields. It must give the field full reduction gives, so every
/// acceptance has a near miss.
/// </summary>
public sealed class Round31FieldReadTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId Prop { get; }
        public ExprId Type0 { get; }
        public ExprId T { get; }

        private readonly bool _loaded;
        private bool _loading;
        private readonly List<Action> _afterLoad = [];

        /// <summary>
        /// With <paramref name="loaded"/>, terms belong to the loaded prefix of the arena, as those
        /// of an export do, and declarations wait for <see cref="EndLoad"/>.
        /// </summary>
        public Fixture(bool loaded = false)
        {
            _loaded = _loading = loaded;
            A = new ExprArena(Levels, blockShift: 8);
            if (loaded) A.BeginBulkLoad();
            Tc = new TypeChecker(Env, A) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
            Prop = A.Sort(LevelArena.Zero);
            Type0 = A.Sort(Levels.Literal(1));
            T = Ax("T", Type0);
            foreach (string n in new[] { "a", "b" }) Ax(n, T);
            Ax("P", Pi(T, Prop));
            Ax("Q", Pi(T, Type0));
            Ax("f", Pi(T, T));
        }

        public NameId N(string s) => Names.FromParts(s);
        // An export names each distinct term once. A bulk load does not look for repeats, so
        // share them here: a shortcut that compares terms by id would otherwise never succeed.
        private readonly Dictionary<object, ExprId> _shared = [];
        private ExprId Shared(object key, Func<ExprId> make)
        {
            if (!_shared.TryGetValue(key, out ExprId e)) _shared[key] = e = make();
            return e;
        }

        public ExprId C(string s) => Shared(s, () => A.Const(N(s), ReadOnlySpan<LevelId>.Empty));
        public ExprId V(uint i) => Shared(i, () => A.BVar(i));
        public ExprId Pi(ExprId d, ExprId b) => Shared(("pi", d, b), () => A.Forall(N("x"), d, b));
        public ExprId Lam(ExprId d, ExprId b) => Shared(("lam", d, b), () => A.Lam(N("x"), d, b));
        public ExprId App(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args)
            {
                ExprId head = fn;
                fn = Shared(("app", head, arg), () => A.App(head, arg));
            }
            return fn;
        }

        public ExprId Ax(string name, ExprId type)
        {
            Declare(() => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null));
            return C(name);
        }

        public ExprId Def(string name, ExprId type, ExprId value)
        {
            Declare(() => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value));
            return C(name);
        }

        public void Declare(Action declaration)
        {
            if (_loading) _afterLoad.Add(declaration);
            else declaration();
        }

        public void EndLoad()
        {
            if (_loaded)
            {
                int used = A.Count;
                while (!A.FillsBlocks()) A.BVar(0);
                A.EndBulkLoad();
                Assert.True(A.CompactLoadedBlocks());
                Assert.True(A.LoadedCount >= used);
            }
            _loading = false;
            foreach (Action declaration in _afterLoad) declaration();
        }

        private readonly Dictionary<ExprId, (ExprId Is, ExprId Holds)> _predicates = [];
        private readonly List<(bool Equal, ExprId Left, ExprId Right, ExprId Goal, ExprId Proof)> _cases = [];
        private int _checked;

        public void Same(ExprId type, ExprId left, ExprId right) => Case(true, type, left, right);
        public void Different(ExprId type, ExprId left, ExprId right) => Case(false, type, left, right);

        // A proof of Is left serves as a proof of Is right exactly when the two are equal.
        private void Case(bool equal, ExprId type, ExprId left, ExprId right)
        {
            if (!_predicates.TryGetValue(type, out var over))
            {
                int k = _predicates.Count;
                ExprId holds = Ax("Is" + k, Pi(type, Prop));
                _predicates[type] = over = (holds, Ax("is" + k, Pi(type, App(holds, V(0)))));
            }
            _cases.Add((equal, left, right, App(over.Is, right), App(over.Holds, left)));
            _cases.Add((equal, right, left, App(over.Is, left), App(over.Holds, right)));
        }

        /// <summary>Compares every pair twice, on its own and while a declaration is checked.</summary>
        public void Run()
        {
            EndLoad();
            for (int round = 0; round < 2; round++)
            {
                foreach (var c in _cases) Assert.Equal(c.Equal, Tc.IsDefEq(c.Left, c.Right));
                foreach (var c in _cases)
                    if (c.Equal) Tc.AddDeclaration(ConstantKind.Theorem, N("check" + _checked++), [], c.Goal, c.Proof);
                foreach (var c in _cases)
                    if (!c.Equal)
                        Assert.Throws<TypeCheckException>(() =>
                            Tc.AddDeclaration(ConstantKind.Theorem, N("check" + _checked++), [], c.Goal, c.Proof));
            }
        }

        /// <summary>A structure in Type with one constructor <c>mk</c> of the given type.</summary>
        public void Structure(string name, uint fields, ExprId mkType)
            => Tc.AddInductive(new InductiveDecl(N(name), [], Type0, 0, 0,
                [new ConstructorDecl(N("mk" + name), mkType)]), N("rec" + name));

        public ExprId Proj(string structure, uint field, ExprId e) => A.Proj(N(structure), field, e);
        public ValueChecker Values => Tc.ValueCheckerForTesting!;
    }

    // R = { x : T, y : T, ok : P x } and O = { inner : R, z : T }.
    private static Fixture Records()
    {
        var f = new Fixture();
        f.Structure("R", 3, f.Pi(f.T, f.Pi(f.T, f.Pi(f.App(f.C("P"), f.V(1)), f.C("R")))));
        f.Structure("O", 2, f.Pi(f.C("R"), f.Pi(f.T, f.C("O"))));
        f.Ax("p", f.Pi(f.T, f.App(f.C("P"), f.V(0))));
        f.Def("getInner", f.Pi(f.C("O"), f.C("R")), f.Lam(f.C("O"), f.Proj("O", 0, f.V(0))));
        f.Def("getX", f.Pi(f.C("R"), f.T), f.Lam(f.C("R"), f.Proj("R", 0, f.V(0))));
        f.Def("getY", f.Pi(f.C("R"), f.T), f.Lam(f.C("R"), f.Proj("R", 1, f.V(0))));
        return f;
    }

    private static ExprId MkR(Fixture f, ExprId x, ExprId y) => f.App(f.C("mkR"), x, y, f.App(f.C("p"), x));

    [Fact]
    public void Each_field_comes_from_its_own_position()
    {
        Fixture f = Records();
        ExprId r = f.Def("r", f.C("R"), MkR(f, f.C("a"), f.C("b")));
        f.Def("mkOf", f.Pi(f.T, f.Pi(f.T, f.C("R"))), f.Lam(f.T, f.Lam(f.T, MkR(f, f.V(0), f.App(f.C("f"), f.V(1))))));
        ExprId of = f.App(f.C("mkOf"), f.C("a"), f.C("b"));
        f.Same(f.T, f.Proj("R", 0, r), f.C("a"));
        f.Different(f.T, f.Proj("R", 0, r), f.C("b"));
        f.Same(f.T, f.Proj("R", 1, r), f.C("b"));
        f.Different(f.T, f.Proj("R", 1, r), f.C("a"));
        f.Same(f.T, f.App(f.C("getX"), of), f.C("b"));
        f.Different(f.T, f.App(f.C("getX"), of), f.C("a"));
        f.Same(f.T, f.App(f.C("getY"), of), f.App(f.C("f"), f.C("a")));
        f.Different(f.T, f.App(f.C("getY"), of), f.App(f.C("f"), f.C("b")));
        f.Run();
    }

    [Fact]
    public void A_record_written_inside_a_record_reads_the_arguments_of_the_outer_call()
    {
        Fixture f = Records();
        f.Def("o", f.Pi(f.T, f.Pi(f.T, f.C("O"))),
            f.Lam(f.T, f.Lam(f.T, f.App(f.C("mkO"), MkR(f, f.V(1), f.App(f.C("f"), f.V(0))), f.V(0)))));
        ExprId o = f.App(f.C("o"), f.C("a"), f.C("b")), inner = f.App(f.C("getInner"), o);
        f.Same(f.T, f.App(f.C("getX"), inner), f.C("a"));
        f.Different(f.T, f.App(f.C("getX"), inner), f.C("b"));
        f.Same(f.T, f.Proj("R", 1, f.Proj("O", 0, o)), f.App(f.C("f"), f.C("b")));
        f.Different(f.T, f.Proj("R", 1, f.Proj("O", 0, o)), f.App(f.C("f"), f.C("a")));
        f.Same(f.T, f.Proj("O", 1, o), f.C("b"));
        f.Different(f.T, f.Proj("O", 1, o), f.C("a"));
        f.Run();
    }

    [Fact]
    public void Reads_under_binders_keep_each_variable_apart()
    {
        Fixture f = Records();
        ExprId two = f.Pi(f.T, f.Pi(f.T, f.T));
        f.Def("pair", f.Pi(f.T, f.Pi(f.T, f.C("R"))), f.Lam(f.T, f.Lam(f.T, MkR(f, f.V(1), f.V(0)))));
        ExprId pair = f.App(f.C("pair"), f.V(1), f.V(0));
        ExprId first = f.Lam(f.T, f.Lam(f.T, f.V(1))), second = f.Lam(f.T, f.Lam(f.T, f.V(0)));
        f.Same(two, f.Lam(f.T, f.Lam(f.T, f.App(f.C("getX"), pair))), first);
        f.Different(two, f.Lam(f.T, f.Lam(f.T, f.App(f.C("getX"), pair))), second);
        f.Same(two, f.Lam(f.T, f.Lam(f.T, f.App(f.C("getY"), pair))), second);
        f.Different(two, f.Lam(f.T, f.Lam(f.T, f.App(f.C("getY"), pair))), first);
        f.Run();
    }

    [Fact]
    public void Definitions_and_lets_between_a_projection_and_its_record_are_stepped_through()
    {
        Fixture f = Records();
        ExprId last = f.Def("c0", f.C("R"), MkR(f, f.C("a"), f.C("b")));
        for (int i = 1; i < 6; i++) last = f.Def("c" + i, f.C("R"), last);
        ExprId let = f.Def("let", f.C("R"), f.A.Let(f.N("v"), f.T, f.C("b"), MkR(f, f.V(0), f.C("a"))));
        f.Same(f.T, f.App(f.C("getX"), last), f.C("a"));
        f.Different(f.T, f.App(f.C("getX"), last), f.C("b"));
        f.Same(f.T, f.App(f.C("getY"), last), f.C("b"));
        f.Same(f.T, f.App(f.C("getX"), let), f.C("b"));
        f.Different(f.T, f.App(f.C("getX"), let), f.C("a"));
        f.Same(f.T, f.App(f.C("getY"), let), f.C("a"));
        f.Run();
    }

    [Fact]
    public void A_projection_of_an_unknown_record_stays_stuck_on_that_record()
    {
        Fixture f = Records();
        ExprId s = f.Ax("s", f.C("O")), t = f.Ax("t", f.C("O"));
        ExprId alias = f.Def("alias", f.C("O"), s);
        ExprId left = f.App(f.C("getX"), f.App(f.C("getInner"), alias));
        f.Same(f.T, left, f.Proj("R", 0, f.Proj("O", 0, s)));
        f.Different(f.T, left, f.Proj("R", 0, f.Proj("O", 0, t)));
        f.Different(f.T, left, f.Proj("R", 1, f.Proj("O", 0, s)));
        f.Different(f.T, left, f.C("a"));
        f.Run();
    }

    [Fact]
    public void Universe_arguments_of_the_folded_call_reach_the_field()
    {
        var f = new Fixture();
        NameId u = f.N("w");
        LevelId w = f.Levels.Param(u);
        ExprId big = f.A.Sort(f.Levels.Succ(f.Levels.Succ(w)));
        f.Tc.AddInductive(new InductiveDecl(f.N("Big"), [u], big, 0, 0,
            [new ConstructorDecl(f.N("mkBig"), f.Pi(f.A.Sort(f.Levels.Succ(w)), f.A.Const(f.N("Big"), [w])))]), f.N("Big.rec"));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("sorts"), [u], f.A.Const(f.N("Big"), [w]),
            f.App(f.A.Const(f.N("mkBig"), [w]), f.A.Sort(w)));
        for (int round = 0; round < 2; round++)
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++)
                {
                    ExprId read = f.Proj("Big", 0, f.A.Const(f.N("sorts"), [f.Levels.Literal(i)]));
                    Assert.Equal(i == j, f.Tc.IsDefEq(read, f.A.Sort(f.Levels.Literal(j))));
                }
    }

    // Each record swaps the fields of the one before. Reading both ways at every level
    // would take 2^60 steps if a value read twice were not remembered.
    [Fact]
    public void Repeated_reads_of_a_long_chain_stay_linear()
    {
        Fixture f = Records();
        ExprId last = f.Def("d0", f.C("O"), f.App(f.C("mkO"), MkR(f, f.C("a"), f.C("b")), f.C("a")));
        for (int i = 1; i <= 60; i++)
        {
            ExprId inner = f.App(f.C("getInner"), last);
            last = f.Def("d" + i, f.C("O"), f.App(f.C("mkO"),
                MkR(f, f.App(f.C("getY"), inner), f.App(f.C("getX"), inner)), f.App(f.C("getX"), inner)));
        }
        ExprId end = f.App(f.C("getInner"), last);
        f.Same(f.T, f.App(f.C("getX"), end), f.C("a"));
        f.Different(f.T, f.App(f.C("getX"), end), f.C("b"));
        f.Same(f.T, f.App(f.C("getY"), end), f.C("b"));
        f.Same(f.T, f.Proj("O", 1, last), f.C("b"));
        f.Different(f.T, f.Proj("O", 1, last), f.C("a"));
        f.Tc.FuelPerDeclaration = 200_000;
        f.Run();
    }

    [Fact]
    public void A_read_stopped_at_any_step_leaves_no_wrong_answer_behind()
    {
        Fixture f = Records();
        ExprId last = f.Def("e0", f.C("O"), f.App(f.C("mkO"), MkR(f, f.C("a"), f.C("b")), f.C("a")));
        for (int i = 1; i <= 4; i++)
        {
            ExprId inner = f.App(f.C("getInner"), last);
            last = f.Def("e" + i, f.C("O"), f.App(f.C("mkO"),
                MkR(f, f.App(f.C("getY"), inner), f.App(f.C("getX"), inner)), f.App(f.C("getX"), inner)));
        }
        f.Ax("IsA", f.Pi(f.T, f.Prop));
        f.Ax("isA", f.App(f.C("IsA"), f.C("a")));
        ExprId read = f.App(f.C("getX"), f.App(f.C("getInner"), last));
        ExprId wrong = f.App(f.C("getY"), f.App(f.C("getInner"), last));
        long whole = f.Tc.FuelPerDeclaration;
        int stopped = 0;
        for (int limit = 1; limit <= 80; limit++)
        {
            f.Tc.FuelPerDeclaration = limit;
            try { f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("t" + limit), [], f.App(f.C("IsA"), read), f.C("isA")); }
            catch (BudgetExceededException) { stopped++; }
            f.Tc.FuelPerDeclaration = whole;
            f.Tc.ResetFuel();
            Assert.True(f.Tc.IsDefEq(read, f.C("a")));
            Assert.False(f.Tc.IsDefEq(read, f.C("b")));
            Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
                ConstantKind.Theorem, f.N("bad" + limit), [], f.App(f.C("IsA"), wrong), f.C("isA")));
        }
        Assert.InRange(stopped, 1, 79);
    }

    [Fact]
    public void A_record_chosen_by_a_recursor_gives_the_field_of_the_chosen_branch()
    {
        Fixture f = Records();
        // swap r = R.rec (fun x y _ => mkR y x _) r
        ExprId minor = f.Lam(f.T, f.Lam(f.T, f.Lam(f.App(f.C("P"), f.V(1)), MkR(f, f.V(1), f.V(2)))));
        f.Def("swap", f.Pi(f.C("R"), f.C("R")), f.Lam(f.C("R"),
            f.App(f.A.Const(f.N("recR"), [f.Levels.Literal(1)]), f.Lam(f.C("R"), f.C("R")), minor, f.V(0))));
        ExprId swapped = f.App(f.C("swap"), f.Def("r", f.C("R"), MkR(f, f.C("a"), f.C("b"))));
        f.Same(f.T, f.App(f.C("getX"), swapped), f.C("b"));
        f.Different(f.T, f.App(f.C("getX"), swapped), f.C("a"));
        f.Same(f.T, f.App(f.C("getY"), f.App(f.C("swap"), swapped)), f.C("b"));
        ExprId unknown = f.Ax("unknown", f.C("R"));
        f.Different(f.T, f.App(f.C("getX"), f.App(f.C("swap"), unknown)), f.Proj("R", 0, unknown));
        f.Same(f.T, f.App(f.C("getX"), f.App(f.C("swap"), unknown)), f.Proj("R", 1, unknown));
        f.Run();
    }

    // W = { l : R, r : R }. The record read is in the second field, behind functions of two arguments.
    private static Fixture Pairs()
    {
        Fixture f = Records();
        f.Structure("W", 2, f.Pi(f.C("R"), f.Pi(f.C("R"), f.C("W"))));
        ExprId pick = f.Pi(f.C("W"), f.Pi(f.C("W"), f.C("R")));
        f.Def("firstR", pick, f.Lam(f.C("W"), f.Lam(f.C("W"), f.Proj("W", 1, f.V(1)))));
        f.Def("secondR", pick, f.Lam(f.C("W"), f.Lam(f.C("W"), f.Proj("W", 1, f.V(0)))));
        return f;
    }

    [Fact]
    public void A_wrapper_reads_its_own_field_of_its_own_argument()
    {
        Fixture f = Pairs();
        ExprId a = f.C("a"), b = f.C("b"), fa = f.App(f.C("f"), a), fb = f.App(f.C("f"), b);
        ExprId v = f.Def("v", f.C("W"), f.App(f.C("mkW"), MkR(f, a, a), MkR(f, b, a)));
        ExprId w = f.Def("w", f.C("W"), f.App(f.C("mkW"), MkR(f, fa, a), MkR(f, fb, a)));
        ExprId first = f.App(f.C("getX"), f.App(f.C("firstR"), v, w)), second = f.App(f.C("getX"), f.App(f.C("secondR"), v, w));
        ExprId[] all = [a, b, fa, fb];
        foreach (ExprId value in all)
        {
            if (value == b) f.Same(f.T, first, value); else f.Different(f.T, first, value);
            if (value == fb) f.Same(f.T, second, value); else f.Different(f.T, second, value);
        }
        f.Run();
    }

    // The failed read remembers what its record reduces to. That must be the same field of the same record.
    [Fact]
    public void A_failed_read_remembers_the_projection_that_is_stuck()
    {
        Fixture f = Pairs();
        ExprId s = f.Ax("s", f.C("W")), t = f.Ax("t", f.C("W"));
        ExprId sAlias = f.Def("sAlias", f.C("W"), s), tAlias = f.Def("tAlias", f.C("W"), t);
        ExprId record = f.App(f.C("firstR"), sAlias, tAlias);
        f.Same(f.T, f.App(f.C("getX"), record), f.Proj("R", 0, f.Proj("W", 1, s)));
        f.Different(f.T, f.App(f.C("getX"), record), f.Proj("R", 0, f.Proj("W", 0, s)));
        f.Same(f.C("R"), record, f.Proj("W", 1, s));
        f.Different(f.C("R"), record, f.Proj("W", 0, s));
        f.Different(f.C("R"), record, f.Proj("W", 1, t));
        f.Run();
    }

    // A call is stepped through for a few fields, each on its own. Then it is reduced in full once
    // and remembered, so the work does not grow with the number of its fields.
    [Fact]
    public void A_call_read_for_many_fields_is_built_after_eight_of_them()
    {
        Fixture f = Records();
        const int Fields = 12;
        ExprId make = f.C("S"), record = f.C("mkS"), entry = f.V(0);
        for (int i = 0; i < Fields; i++)
        {
            make = f.Pi(f.T, make);
            record = f.App(record, entry);
            entry = f.App(f.C("f"), entry);
        }
        f.Structure("S", Fields, make);
        f.Def("series", f.Pi(f.T, f.C("S")), f.Lam(f.T, record));
        Assert.True(f.Tc.IsDefEq(f.C("a"), f.C("a")));
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        ValueChecker checker = f.Values;
        ValueStore store = checker;
        MethodInfo read = typeof(ValueChecker).GetMethod("ReadField", Hidden)!;
        uint call = store.MkApp1(store.MkConst(f.N("series"), ValueStore.EmptyLevelList), store.MkConst(f.N("a"), ValueStore.EmptyLevelList));
        uint expected = store.MkConst(f.N("a"), ValueStore.EmptyLevelList), function = store.MkConst(f.N("f"), ValueStore.EmptyLevelList);
        for (uint field = 0; field < Fields; field++)
        {
            object?[] args = [call, f.N("S"), field, null];
            Assert.True((bool)read.Invoke(checker, args)!);
            Assert.Equal(expected, (uint)args[3]!);
            Assert.Equal(field >= 8, store.Memos[call].Whnf != 0);
            expected = store.MkApp1(function, expected);
        }
    }

    // A first read of a constant builds no record. A second one reduces the value in full and
    // remembers it, since all its uses share it.
    [Fact]
    public void The_second_read_of_a_value_remembers_its_record()
    {
        Fixture f = Records();
        ExprId r = f.Def("r", f.C("R"), MkR(f, f.C("a"), f.C("b")));
        Assert.True(f.Tc.IsDefEq(f.C("a"), f.C("a")));
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        ValueChecker checker = f.Values;
        ValueStore store = checker;
        MethodInfo read = typeof(ValueChecker).GetMethod("ReadField", Hidden)!;
        uint value = store.MkConst(f.N("r"), ValueStore.EmptyLevelList);
        uint Read(uint field)
        {
            object?[] args = [value, f.N("R"), field, null];
            Assert.True((bool)read.Invoke(checker, args)!);
            return (uint)args[3]!;
        }
        uint x = Read(0);
        Assert.Equal(0u, store.Memos[value].Whnf);
        uint y = Read(1);
        Assert.NotEqual(0u, store.Memos[value].Whnf);
        Assert.NotEqual(x, y);
        Assert.Equal(x, Read(0));
        Assert.Equal(y, Read(1));
    }

    // No comparison reads this entry alone, so look at it directly.
    [Fact]
    public void The_result_kept_for_a_failed_read_names_the_field_and_record_that_were_read()
    {
        Fixture f = Pairs();
        f.Ax("s", f.C("W"));
        f.Def("sAlias", f.C("W"), f.C("s"));
        Assert.True(f.Tc.IsDefEq(f.C("a"), f.C("a")));
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        ValueStore store = f.Values;
        uint alias = store.MkConst(f.N("sAlias"), ValueStore.EmptyLevelList);
        uint record = store.MkApp(store.MkConst(f.N("firstR"), ValueStore.EmptyLevelList), [alias, alias]);
        object?[] args = [record, f.N("R"), 0u, null];
        Assert.False((bool)typeof(ValueChecker).GetMethod("ReadField", Hidden)!.Invoke(f.Values, args)!);
        uint kept = store.Memos[record].Whnf;
        Assert.NotEqual(0u, kept);
        ValNode stuck = store.Nodes[kept];
        Assert.Equal(ValKind.NeuProj, stuck.Kind);
        Assert.Equal((uint)f.N("W").Value, stuck.A);
        Assert.Equal(1u, stuck.B);
        Assert.Equal(alias, stuck.C);
    }
}
