// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 33, slot 243: the exact entries that answer an application at once, the variables of a
/// term below many binders, and levels read straight from a substitution.
/// </summary>
public sealed class Round33EvaluationTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    // A long application below 40 or 70 binders. Each argument reads another binder, so a
    // variable that is lost or moved gives another value.
    [Theory]
    [InlineData(40, true)]
    [InlineData(40, false)]
    [InlineData(70, true)]
    [InlineData(70, false)]
    public void Long_applications_below_many_binders_keep_every_variable(int depth, bool useValueChecker)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = useValueChecker };
        NameId N(string s) => names.FromParts(s);
        ExprId C(string s) => a.Const(N(s), []);
        ExprId type = a.Sort(levels.Literal(1));
        void Axiom(string s, ExprId t) => tc.AddDeclaration(ConstantKind.Axiom, N(s), [], t, null);
        Axiom("T", type);
        ExprId t = C("T");
        ExprId Pi(ExprId d, ExprId b) => a.Forall(N("x"), d, b);
        ExprId Arrow(int n, ExprId r) { for (int i = 0; i < n; i++) r = Pi(t, r); return r; }
        Axiom("a", t);
        Axiom("b", t);
        const int Arity = 21;
        Axiom("g", Arrow(Arity, t));
        Axiom("P", Pi(Pi(t, t), type));
        // f = fun x0 .. xn => fun y => g (every third variable) and y in between
        ExprId body = C("g");
        var read = new HashSet<int>();
        for (int i = 0; i < Arity; i++)
        {
            int index = i % 4 == 3 ? 0 : 1 + (i * 3 + 2) % depth;
            if (index > 0) read.Add(depth - index);
            body = a.App(body, a.BVar((uint)index));
        }
        ExprId value = a.Lam(N("y"), t, body);
        for (int i = 0; i < depth; i++) value = a.Lam(N("x"), t, value);
        tc.AddDeclaration(ConstantKind.Definition, N("f"), [], Arrow(depth, Pi(t, t)), value);
        ExprId Call(int changed)
        {
            ExprId e = C("f");
            for (int i = 0; i < depth; i++) e = a.App(e, C(i == changed ? "b" : "a"));
            return e;
        }
        Axiom("p", a.App(C("P"), Call(-1)));
        int serial = 0;
        void Define(int changed) => tc.AddDeclaration(ConstantKind.Definition, N("d" + serial++), [], a.App(C("P"), Call(changed)), C("p"));
        for (int i = 0; i < depth; i++)
        {
            int at = i;
            if (read.Contains(i)) Assert.Throws<TypeCheckException>(() => Define(at));
            else Define(at);
        }
    }

    private static object? Read(object owner, string name) => (owner.GetType().GetField(name, Hidden) ?? typeof(ValueStore).GetField(name, Hidden))!.GetValue(owner);

    private sealed class Rig
    {
        public readonly NameTable Names = new();
        public readonly LevelArena Levels = new();
        public readonly ExprArena Exprs;
        public readonly ValueStore Store = new();
        public readonly ValueChecker Checker;
        public readonly Func<ExprId, uint, uint, uint> Eval;
        public readonly Func<ExprId, ulong> Wide;
        public readonly Func<LevelId, uint, LevelId> Level;

        public Rig()
        {
            Exprs = new ExprArena(Levels);
            Checker = new ValueChecker(new TypeChecker(new Env(), Exprs), new Env(), Exprs, Levels, Store);
            Store = Checker; // It has taken over what the store held.
            Type type = typeof(ValueChecker);
            Eval = type.GetMethod("Eval", Hidden)!.CreateDelegate<Func<ExprId, uint, uint, uint>>(Checker);
            Wide = type.GetMethod("GetWide1Support", Hidden)!.CreateDelegate<Func<ExprId, ulong>>(Checker);
            Level = type.GetMethod("EvalLevelSlow", Hidden)!.CreateDelegate<Func<LevelId, uint, LevelId>>(Checker);
            type.GetProperty("_fuel", Hidden)!.SetValue(Checker, 1_000_000_000L);
            type.GetField("_maxTraverseSteps", Hidden)!.SetValue(Checker, long.MaxValue);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] levels) => Exprs.Const(N(s), levels);
        public ExprId V(int i) => Exprs.BVar((uint)i);

        public ulong Slow(ExprId e, int under = 0)
        {
            switch (Exprs.Kind(e))
            {
                case ExprKind.BVar:
                    int i = (int)Exprs[e].A - under;
                    return i < 0 ? 0 : 1UL << i;
                case ExprKind.App: return Slow(Exprs.AppFn(e), under) | Slow(Exprs.AppArg(e), under);
                case ExprKind.Lam:
                case ExprKind.ForallE: return Slow(Exprs.BindingDomain(e), under) | Slow(Exprs.BindingBody(e), under + 1);
                default: return 0;
            }
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Wide_supports_name_exactly_the_variables_that_occur(int seed)
    {
        var rig = new Rig();
        var random = new Random(seed);
        ExprArena a = rig.Exprs;
        // Terms of every kind over 64 variables, with spines longer than one visit reads.
        ExprId Make(int depth)
        {
            int kind = depth == 0 ? 0 : random.Next(8);
            if (kind == 0) return random.Next(6) == 0 ? rig.C("c") : rig.V(random.Next(56));
            if (kind == 1) return a.Lam(rig.N("x"), Make(depth - 1), Make(depth - 1));
            if (kind == 2) return a.Forall(rig.N("x"), Make(depth - 1), Make(depth - 1));
            ExprId f = random.Next(2) == 0 ? rig.C("f") : Make(depth - 1);
            for (int n = random.Next(1, 24); n > 0; n--) f = a.App(f, Make(random.Next(depth)));
            return f;
        }
        int wide = 0;
        for (int i = 0; i < 400; i++)
        {
            ExprId e = Make(3);
            if (a.LooseBVars(e) is 0 or > 64) continue;
            if (a.LooseBVars(e) > 31) wide++;
            ulong expected = rig.Slow(e);
            Assert.Equal(expected, rig.Wide(e));
            // Every prefix by itself, before and after it was read as a part.
            for (ExprId p = e; a.Kind(p) == ExprKind.App; p = a.AppFn(p))
                if (a.LooseBVars(p) != 0) Assert.Equal(rig.Slow(p), rig.Wide(p));
            Assert.Equal(expected, rig.Wide(e));
        }
        Assert.True(wide > 100);
    }

    // Two to the power of 3,000 paths, and prefixes that are parts of one another.
    [Fact]
    public void Wide_supports_of_shared_prefixes_take_one_visit_each()
    {
        var rig = new Rig();
        ExprId e = rig.Exprs.App(rig.V(40), rig.V(35));
        for (int i = 0; i < 3000; i++) e = rig.Exprs.App(e, e);
        Assert.Equal((1UL << 40) | (1UL << 35), rig.Wide(e));
    }

    // Deeper than the direct walk goes, on both sides, with parameters past the third.
    [Fact]
    public void Compound_levels_agree_with_the_general_rule_at_every_depth()
    {
        var rig = new Rig();
        LevelArena lv = rig.Levels;
        var random = new Random(7);
        foreach (int count in new[] { 1, 2, 3, 4, 7 })
        {
            NameId[] names = Enumerable.Range(0, count).Select(i => rig.N("u" + i)).ToArray();
            LevelId Leaf() => random.Next(8) switch
            {
                0 => LevelArena.Zero,
                1 => lv.Literal(2),
                2 => lv.Param(rig.N("missing")),
                _ => lv.Param(names[random.Next(count)]),
            };
            LevelId Make(int depth) => depth == 0 ? Leaf() : random.Next(4) switch
            {
                0 => lv.Succ(Make(depth - 1)),
                1 => lv.IMax(Make(depth - 1), Make(random.Next(depth))),
                2 => lv.IMax(Make(random.Next(depth)), Make(depth - 1)),
                _ => lv.Max(Make(depth - 1), Make(random.Next(depth))),
            };
            for (int turn = 0; turn < 12; turn++)
            {
                LevelId[] values = Enumerable.Range(0, count).Select(i => lv.Normalize(turn == 0 ? lv.Param(names[i]) : random.Next(5) switch
                {
                    0 => LevelArena.Zero,
                    1 => lv.Param(rig.N("a")),
                    2 => lv.Max(lv.Param(rig.N("a")), lv.Succ(lv.Param(rig.N("b")))),
                    3 => lv.IMax(lv.Param(rig.N("a")), lv.Param(rig.N("b"))),
                    _ => lv.Literal(random.Next(4)),
                })).ToArray();
                uint sub = rig.Store.InternSub(names, rig.Store.InternLevelList(values));
                for (int depth = 0; depth < 11; depth++)
                    for (int i = 0; i < 12; i++)
                    {
                        LevelId level = Make(depth);
                        LevelId expected = lv.Normalize(lv.InstantiateParams(level, names, values));
                        Assert.Equal(expected, rig.Level(level, sub));
                        Assert.Equal(expected, rig.Level(level, sub));
                        // The same levels in the list of a constant, alone and with others.
                        LevelId[] list = [.. Enumerable.Range(0, i % 4).Select(_ => Make(random.Next(3))), level];
                        LevelId[] normal = list.Select(l => lv.Normalize(lv.InstantiateParams(l, names, values))).ToArray();
                        Assert.Equal(rig.Eval(rig.C("k", normal), 0, 0), rig.Eval(rig.C("k", list), 0, sub));
                    }
            }
        }
    }

    // An entry for another term, environment or epoch gives no answer, and one whose node has no
    // value yet is evaluated.
    [Theory]
    [InlineData("Expr")]
    [InlineData("Env")]
    [InlineData("Epoch")]
    public void An_exact_closure_entry_that_differs_in_one_part_gives_no_answer(string differs)
    {
        var rig = new Rig();
        ExprArena a = rig.Exprs;
        uint Value(string s) => rig.Eval(rig.C(s), 0, 0);
        ExprId term = a.App(a.App(rig.C("g"), rig.V(0)), rig.V(1)), other = a.App(rig.C("h"), rig.V(0));
        uint env = rig.Store.EnvPush(rig.Store.EnvPush(0, Value("a")), Value("b"));
        uint expected = rig.Eval(a.App(a.App(rig.C("g"), rig.C("b")), rig.C("a")), 0, 0);
        uint wrong = rig.Eval(other, env, 0);
        Assert.NotEqual(expected, wrong);

        var slots = (Array)Read(rig.Store, "_exactClosures")!;
        int At(ExprId e) => (int)((uint)typeof(ValueStore).GetMethod("ExactClosureHash", BindingFlags.Static | BindingFlags.NonPublic)!
            .Invoke(null, [e.Value, env])! & (uint)(slots.Length - 1));
        object taken = slots.GetValue(At(other))!;
        FieldInfo F(string name) => taken.GetType().GetField(name, Hidden)!;
        int foreign = (int)F("Closure").GetValue(taken)!;
        object entry = taken;
        F("Expr").SetValue(entry, term.Value);
        F("Env").SetValue(entry, env);
        F("Epoch").SetValue(entry, rig.Store.Epoch);
        F("Closure").SetValue(entry, foreign);
        // The whole key matches, so this entry is believed. That shows the test reaches it.
        slots.SetValue(entry, At(term));
        Assert.Equal(wrong, rig.Eval(term, env, 0));
        F(differs).SetValue(entry, (uint)F(differs).GetValue(entry)! + 1);
        slots.SetValue(entry, At(term));
        Assert.Equal(expected, rig.Eval(term, env, 0));
        Assert.Equal(expected, rig.Eval(term, env, 0));

        // The node loses its value. The entry still leads to it, and the value comes back.
        int own = (int)F("Closure").GetValue(slots.GetValue(At(term))!)!;
        rig.Store.Graph[own].Value = 0;
        Assert.Equal(expected, rig.Eval(term, env, 0));
        Assert.Equal(expected, rig.Store.Graph[own].Value);
    }

    // A function is known by the values it reads, and by all of them. The far variable is
    // outside the inline support.
    [Theory]
    [InlineData(1)]
    [InlineData(45)]
    public void A_function_is_shared_exactly_when_the_values_it_reads_agree(int far)
    {
        var rig = new Rig();
        ExprArena a = rig.Exprs;
        uint x = rig.Eval(rig.C("a"), 0, 0), y = rig.Eval(rig.C("b"), 0, 0);
        ExprId term = a.Lam(rig.N("z"), rig.C("t"), a.App(a.App(a.App(rig.C("g"), rig.V(0)), rig.V(1)), rig.V(far + 1)));
        uint Env(uint first, uint last, uint rest)
        {
            uint env = rig.Store.EnvPush(0, last);
            for (int i = 1; i < far; i++) env = rig.Store.EnvPush(env, rest);
            return rig.Store.EnvPush(env, first);
        }
        uint[] expected = [rig.Eval(term, Env(x, x, x), 0), rig.Eval(term, Env(x, y, x), 0),
            rig.Eval(term, Env(y, x, x), 0), rig.Eval(term, Env(y, y, x), 0)];
        Assert.Equal(4, expected.Distinct().Count());
        for (int turn = 0; turn < 3; turn++)
            for (int i = 0; i < 4; i++)
                Assert.Equal(expected[i], rig.Eval(term, Env(i < 2 ? x : y, (i & 1) == 0 ? x : y, turn == 1 ? y : x), 0));
        // Each step changes one of the two values alone, the near one first.
        foreach (int i in new[] { 0, 2, 3, 1, 0, 2, 0, 1, 3 })
            Assert.Equal(expected[i], rig.Eval(term, Env(i < 2 ? x : y, (i & 1) == 0 ? x : y, x), 0));
        // As an argument the function is read by another path, which gives the same value.
        for (int i = 0; i < 4; i++)
        {
            uint applied = rig.Eval(a.App(rig.C("h"), term), Env(i < 2 ? x : y, (i & 1) == 0 ? x : y, y), 0);
            uint again = rig.Eval(a.App(rig.C("h"), term), Env(i < 2 ? x : y, (i & 1) == 0 ? x : y, x), 0);
            Assert.Equal(applied, again);
            for (int j = 0; j < i; j++)
                Assert.NotEqual(applied, rig.Eval(a.App(rig.C("h"), term), Env(j < 2 ? x : y, (j & 1) == 0 ? x : y, y), 0));
        }
    }

    // The same syntax and environment numbers mean other values once the store starts over.
    [Fact]
    public void No_entry_outlives_the_store_it_was_made_in()
    {
        var rig = new Rig();
        ExprArena a = rig.Exprs;
        ExprId term = a.App(a.App(rig.C("g"), rig.V(0)), rig.V(1));
        Action reset = typeof(ValueChecker).GetMethod("ResetSessionStore", Hidden)!.CreateDelegate<Action>(rig.Checker);
        string[] atoms = ["a", "b", "c", "d"];
        for (int round = 0; round < 8; round++)
        {
            string x = atoms[round % 4], y = atoms[(round / 2 + 1) % 4];
            uint env = rig.Store.EnvPush(rig.Store.EnvPush(0, rig.Eval(rig.C(x), 0, 0)), rig.Eval(rig.C(y), 0, 0));
            uint got = rig.Eval(term, env, 0);
            Assert.Equal(got, rig.Eval(term, env, 0));
            Assert.Equal(rig.Eval(a.App(a.App(rig.C("g"), rig.C(y)), rig.C(x)), 0, 0), got);
            reset();
        }
    }
}
