// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A substitution that gives every parameter that parameter itself is the empty one. Any
/// other stays what it was, however near it comes.
/// </summary>
public sealed class Round37Slot284SubstitutionTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class Rig
    {
        public readonly NameTable Names = new();
        public readonly LevelArena Levels = new();
        public readonly ExprArena Exprs;
        public readonly ValueStore Store = new();
        public readonly ValueChecker Checker;
        public readonly Func<ExprId, uint, uint, uint> Eval;
        public readonly Func<LevelId, uint, LevelId> Level, Normal;

        public Rig()
        {
            Exprs = new ExprArena(Levels);
            Checker = new ValueChecker(new TypeChecker(new Env(), Exprs), new Env(), Exprs, Levels, Store);
            Store = Checker; // It has taken over what the store held.
            Type type = typeof(ValueChecker);
            Eval = type.GetMethod("Eval", Hidden)!.CreateDelegate<Func<ExprId, uint, uint, uint>>(Checker);
            Level = type.GetMethod("EvalLevel", Hidden)!.CreateDelegate<Func<LevelId, uint, LevelId>>(Checker);
            Normal = type.GetMethod("EvalLevelNormal", Hidden)!.CreateDelegate<Func<LevelId, uint, LevelId>>(Checker);
            type.GetProperty("_fuel", Hidden)!.SetValue(Checker, 1_000_000_000L);
            type.GetField("_maxTraverseSteps", Hidden)!.SetValue(Checker, long.MaxValue);
            Store.Shapes = Checker;
        }

        public NameId N(string s) => Names.FromParts(s);
        public LevelId P(string s) => Levels.Param(N(s));
        public uint List(params LevelId[] levels) => Store.InternLevelList(levels);
        public NameId[] Many(int count) => [.. Enumerable.Range(0, count).Select(i => N("u" + i))];
        public LevelId[] Same(NameId[] names) => [.. names.Select(n => Levels.Param(n))];
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(9)]
    public void Only_a_substitution_of_each_parameter_by_itself_is_the_empty_one(int count)
    {
        var r = new Rig();
        NameId[] names = r.Many(count);
        LevelId[] same = r.Same(names);
        for (int round = 0; round < 3; round++)
        {
            Assert.Equal(ValueStore.EmptySub, r.Store.InternSub(names, r.List(same)));
            Assert.Equal(ValueStore.EmptySub, r.Store.InternSub([.. names], r.List(same)));
            Assert.Equal(ValueStore.EmptySub, r.Store.InternSubForConst(r.N("c"), names, r.List(same)));
            for (int i = 0; i < count; i++)
            {
                LevelId[] others =
                [
                    r.P("w"), LevelArena.Zero, r.Levels.Succ(same[i]), r.Levels.Max(same[i], r.P("w")),
                    r.Levels.IMax(r.P("w"), same[i]), r.Levels.Literal(1), .. same.Where((_, j) => j != i),
                ];
                foreach (LevelId other in others)
                {
                    LevelId[] near = [.. same];
                    near[i] = other;
                    uint sub = r.Store.InternSub(names, r.List(near));
                    Assert.NotEqual(ValueStore.EmptySub, sub);
                    Assert.Equal(sub, r.Store.InternSub(names, r.List(near)));
                    Assert.Equal(sub, r.Store.InternSubForConst(r.N("d" + i + "." + other.Value), names, r.List(near)));
                    Assert.Equal(other, r.Level(same[i], sub));
                    for (int j = 0; j < count; j++) if (j != i) Assert.Equal(same[j], r.Level(same[j], sub));
                }
                // The same levels for parameters of which one has another name.
                NameId[] renamed = [.. names];
                renamed[i] = r.N("other");
                uint moved = r.Store.InternSub(renamed, r.List(same));
                Assert.NotEqual(ValueStore.EmptySub, moved);
                Assert.Equal(same[i], r.Level(r.P("other"), moved));
            }
            // The empty answer holds no more after the store begins again, and is found again.
            if (round == 1) r.Store.ResetSession();
        }
    }

    [Fact]
    public void A_list_of_another_length_is_not_taken_for_the_parameters()
    {
        var r = new Rig();
        NameId[] names = r.Many(4);
        LevelId[] same = r.Same(names);
        for (int n = 0; n < 4; n++)
        {
            Assert.NotEqual(ValueStore.EmptySub, r.Store.InternSub(names, r.List(same[..n])));
            if (n > 0) Assert.NotEqual(ValueStore.EmptySub, r.Store.InternSub(names[..n], r.List(same)));
        }
    }

    // The table grows with substitutions of both kinds in it.
    [Fact]
    public void Both_kinds_are_found_again_after_the_table_has_grown()
    {
        var r = new Rig();
        const int Count = 3_000;
        var subs = new uint[Count];
        for (int pass = 0; pass < 2; pass++)
            for (int i = 0; i < Count; i++)
            {
                NameId[] names = [r.N("a" + i), r.N("b" + i)];
                LevelId a = r.Levels.Param(names[0]), b = r.Levels.Param(names[1]);
                Assert.Equal(ValueStore.EmptySub, r.Store.InternSub(names, r.List(a, b)));
                uint swapped = r.Store.InternSub(names, r.List(b, a));
                Assert.Equal(b, r.Level(a, swapped));
                Assert.Equal(a, r.Level(b, swapped));
                if (pass == 0) subs[i] = swapped; else Assert.Equal(subs[i], swapped);
            }
        Assert.Equal(Count, subs.Distinct().Count());
        Assert.DoesNotContain(ValueStore.EmptySub, subs);
    }

    // The hash of the table, solved for two name lists that meet under one level list.
    [Fact]
    public void A_colliding_substitution_is_not_taken_for_the_empty_one()
    {
        var r = new Rig();
        NameId[] names = [r.N("a"), r.N("b")];
        uint list = r.List(r.Same(names));
        static uint Step(uint hash, uint name) => unchecked((hash ^ name) * 0xC2B2AE3Du);
        uint seed = unchecked((list * 0x9E3779B1u) ^ (2u * 0x85EBCA77u));
        uint first = (uint)r.N("c").Value;
        uint last = Step(seed, (uint)names[0].Value) ^ (uint)names[1].Value ^ Step(seed, first);
        NameId[] twin = [new NameId((int)first), new NameId(unchecked((int)last))];
        for (int round = 0; round < 2; round++)
        {
            Assert.Equal(ValueStore.EmptySub, r.Store.InternSub(names, list));
            uint other = r.Store.InternSub(twin, list);
            Assert.NotEqual(ValueStore.EmptySub, other);
            Assert.Equal(other, r.Store.InternSub(twin, list));
        }
    }

    // One store holds the values under the substitution as it was before, entered while no
    // checker was known, and under the empty one. Equal values are one node there.
    [Theory]
    [InlineData(1, 1)]
    [InlineData(2, 2)]
    [InlineData(3, 3)]
    [InlineData(4, 5)]
    [InlineData(5, 8)]
    public void Terms_have_the_value_that_they_had_under_the_full_substitution(int seed, int count)
    {
        var r = new Rig();
        var random = new Random(seed);
        NameId[] names = r.Many(count);
        LevelId[] same = r.Same(names);
        r.Store.Shapes = null;
        uint full = r.Store.InternSub(names, r.List(same));
        Assert.NotEqual(ValueStore.EmptySub, full);
        r.Store.Shapes = r.Checker;
        // One more than the substitution names.
        LevelId[] leaves = [.. same, r.P("free"), LevelArena.Zero];
        LevelId MakeLevel(int depth)
        {
            int kind = depth == 0 ? 0 : random.Next(4);
            if (kind == 0) return leaves[random.Next(leaves.Length)];
            LevelId left = MakeLevel(depth - 1);
            if (kind == 1) return r.Levels.Succ(left);
            LevelId right = MakeLevel(depth - 1);
            return kind == 2 ? r.Levels.Max(left, right) : r.Levels.IMax(left, right);
        }
        ExprId Make(int depth)
        {
            int kind = depth == 0 ? random.Next(3) : random.Next(6);
            if (kind == 0) return r.Exprs.Sort(MakeLevel(4));
            if (kind == 1) return r.Exprs.BVar((uint)random.Next(3));
            if (kind == 2) return r.Exprs.Const(r.N("c" + random.Next(3)), [.. Enumerable.Range(0, random.Next(1, 4)).Select(_ => MakeLevel(3))]);
            return r.Exprs.App(Make(depth - 1), Make(depth - 1));
        }
        uint env = ValueStore.EmptyEnv;
        for (int i = 0; i < 3; i++) env = r.Store.EnvPush(env, r.Store.MkConstMono(r.N("v" + i)));
        for (int i = 0; i < 400; i++)
        {
            LevelId level = MakeLevel(1 + i % 7);
            Assert.Equal(r.Normal(level, full), r.Normal(level, ValueStore.EmptySub));
            Assert.Equal(r.Levels.Normalize(r.Level(level, full)), r.Levels.Normalize(r.Level(level, ValueStore.EmptySub)));
        }
        for (int i = 0; i < 300; i++)
        {
            ExprId e = r.Exprs.App(r.Exprs.Const(r.N("h"), []), Make(1 + i % 4));
            if (i % 2 == 0) Assert.Equal(r.Eval(e, env, full), r.Eval(e, env, ValueStore.EmptySub));
            else Assert.Equal(r.Eval(e, env, ValueStore.EmptySub), r.Eval(e, env, full));
        }
    }

    private sealed class File
    {
        public readonly NameTable Names = new();
        public readonly LevelArena Levels = new();
        public readonly ExprArena A;
        public readonly TypeChecker Checker;

        public File(bool useValueChecker)
        {
            A = new ExprArena(Levels);
            Checker = new TypeChecker(new Env(), A) { UseValueChecker = useValueChecker };
        }

        public NameId N(string s) => Names.FromParts(s);
        public LevelId P(string s) => Levels.Param(N(s));
        public ExprId Type(LevelId l) => A.Sort(Levels.Succ(l));
        public ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        public ExprId V(int i) => A.BVar((uint)i);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId App(ExprId f, params ExprId[] args) => args.Aggregate(f, A.App);
        public void Add(ConstantKind kind, string name, string[] parameters, ExprId type, ExprId? value)
            => Checker.AddDeclaration(kind, N(name), [.. parameters.Select(N)], type, value);

        // Tag.{u, v} : Type u -> Type v -> Type, and pick.{u, v}, a definition over it whose
        // value holds both parameters, so that unfolding substitutes them.
        public void Begin()
        {
            LevelId u = P("u"), v = P("v");
            Add(ConstantKind.Axiom, "Tag", ["u", "v"], Pi(Type(Levels.Succ(u)), Pi(Type(Levels.Succ(v)), Type(LevelArena.Zero))), null);
            Add(ConstantKind.Definition, "pick", ["u", "v"], Pi(Type(LevelArena.Zero), Type(LevelArena.Zero)),
                Lam(Type(LevelArena.Zero), App(C("Tag", u, v), Type(u), Type(v))));
            Add(ConstantKind.Axiom, "T", [], Type(LevelArena.Zero), null);
            Add(ConstantKind.Axiom, "mk", ["u", "v"], App(C("Tag", u, v), Type(u), Type(v)), null);
        }

        // name.{parameters} : pick.{a, b} T := mk.{c, d}
        public void Use(string name, string[] parameters, LevelId a, LevelId b, LevelId c, LevelId d)
            => Add(ConstantKind.Definition, name, parameters, App(C("pick", a, b), C("T")), C("mk", c, d));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Declarations_are_told_apart_by_their_parameters(bool useValueChecker)
    {
        var f = new File(useValueChecker);
        f.Begin();
        LevelId u = f.P("u"), v = f.P("v"), w = f.P("w");
        int serial = 0;
        void Good(string[] ps, LevelId a, LevelId b, LevelId c, LevelId d) => f.Use("good" + serial++, ps, a, b, c, d);
        void Bad(string[] ps, LevelId a, LevelId b, LevelId c, LevelId d)
        {
            Assert.Throws<TypeCheckException>(() => f.Use("bad" + serial++, ps, a, b, c, d));
        }
        for (int round = 0; round < 3; round++)
        {
            Good(["u", "v"], u, v, u, v);
            Bad(["u", "v"], u, v, v, u);
            Bad(["u", "v"], v, u, u, v);
            Good(["u", "v"], v, u, v, u);
            Good(["v", "u"], u, v, u, v);
            Bad(["u", "v"], u, v, u, u);
            Bad(["u", "v"], u, u, u, v);
            Bad(["u", "v"], u, v, u, f.Levels.Succ(v));
            Bad(["u", "v"], u, f.Levels.Max(u, v), u, v);
            Good(["u", "v"], u, f.Levels.Max(v, v), u, v);
            Good(["u", "v", "w"], u, w, u, w);
            Bad(["u", "v", "w"], u, w, u, v);
            // The names that the definition has, in a declaration that lacks one of them.
            Bad(["u"], u, v, u, v);
            Bad(["v"], u, v, u, v);
            Bad([], u, v, u, v);
            Bad(["u", "w"], u, v, u, v);
            Good(["u"], u, u, u, u);
        }
    }

    // The parameters of a definition stand for themselves in one use and for each other in
    // the next, below a binder and through a second definition.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Functions_unfold_with_the_parameters_of_each_use(bool useValueChecker)
    {
        var f = new File(useValueChecker);
        f.Begin();
        LevelId u = f.P("u"), v = f.P("v");
        // twice.{u, v} := fun x => pick.{v, u} x, so that it swaps them once more.
        f.Add(ConstantKind.Definition, "twice", ["u", "v"], f.Pi(f.Type(LevelArena.Zero), f.Type(LevelArena.Zero)),
            f.Lam(f.Type(LevelArena.Zero), f.App(f.C("pick", v, u), f.V(0))));
        int serial = 0;
        void Define(LevelId a, LevelId b, LevelId c, LevelId d)
            => f.Add(ConstantKind.Definition, "d" + serial++, ["u", "v"],
                f.Pi(f.C("T"), f.App(f.C("twice", a, b), f.C("T"))), f.Lam(f.C("T"), f.C("mk", c, d)));
        for (int round = 0; round < 2; round++)
        {
            Define(u, v, v, u);
            Assert.Throws<TypeCheckException>(() => Define(u, v, u, v));
            Define(v, u, u, v);
            Assert.Throws<TypeCheckException>(() => Define(v, u, v, u));
            Define(u, u, u, u);
            Assert.Throws<TypeCheckException>(() => Define(u, u, u, v));
        }
    }
}
