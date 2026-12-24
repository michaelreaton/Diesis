// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Replacing universe parameters gives the plain walk's answer however the names are listed, one
/// walk over a field type lifts it twice as two walks would, and two terms that differ only in
/// binder names and annotations are found equal
/// without letting through a term that differs in anything else.
/// </summary>
public sealed class Round31Slot238Tests
{
    private static LevelId Reference(LevelArena lv, LevelId l, NameId[] ps, LevelId[] args)
    {
        switch (lv.Kind(l))
        {
            case LevelKind.Param:
                int at = Array.IndexOf(ps, lv.ParamName(l));
                return at < 0 ? l : args[at];
            case LevelKind.Succ:
                return lv.Succ(Reference(lv, lv.ChildA(l), ps, args));
            case LevelKind.Max:
                return lv.Max(Reference(lv, lv.ChildA(l), ps, args), Reference(lv, lv.ChildB(l), ps, args));
            case LevelKind.IMax:
                return lv.IMax(Reference(lv, lv.ChildA(l), ps, args), Reference(lv, lv.ChildB(l), ps, args));
            default:
                return l;
        }
    }

    private static NameId[] SixNames(NameTable table)
    {
        var names = new NameId[6];
        for (int i = 0; i < names.Length; i++) names[i] = table.FromParts("u" + i);
        return names;
    }

    private static List<LevelId> Pool(LevelArena lv, NameId[] names, Random random, int count)
    {
        var pool = new List<LevelId> { LevelArena.Zero, lv.MVar(0) };
        foreach (NameId name in names) pool.Add(lv.Param(name));
        for (int i = 0; i < count; i++)
        {
            // Small operands are preferred, so many levels read one to three parameters.
            LevelId a = pool[random.Next(Math.Min(pool.Count, 24))], b = pool[random.Next(pool.Count)];
            pool.Add(random.Next(3) switch { 0 => lv.Succ(b), 1 => lv.Max(a, b), _ => lv.IMax(b, a) });
        }
        return pool;
    }

    private static void Compare(LevelArena lv, List<LevelId> pool, NameId[] names, Random random, int rounds)
    {
        for (int round = 0; round < rounds; round++)
        {
            // A name may be given twice, when the first counts, or not at all.
            var ps = new NameId[random.Next(7)];
            var args = new LevelId[ps.Length];
            for (int i = 0; i < ps.Length; i++)
            {
                ps[i] = names[random.Next(names.Length)];
                args[i] = pool[random.Next(8)];
            }
            foreach (LevelId l in pool)
            {
                LevelId expected = Reference(lv, l, ps, args);
                Assert.Equal(expected, lv.InstantiateParams(l, ps, args));
                Assert.Equal(expected, lv.InstantiateParams(l, ps, args));
            }
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Instantiated_levels_agree_with_a_plain_walk(int seed)
    {
        var random = new Random(seed);
        NameId[] names = SixNames(new NameTable());
        var lv = new LevelArena();
        List<LevelId> pool = Pool(lv, names, random, 150);
        Compare(lv, pool, names, random, 60);

        // Frozen, it is only read. Every answer already exists or is made in a fork.
        lv.Freeze();
        LevelArena fork = lv.Fork();
        Compare(fork, pool, names, random, 20);
        lv.Thaw();
        Compare(lv, pool, names, random, 20);
    }

    [Fact]
    public void The_place_of_a_name_in_the_list_and_the_names_not_read_do_not_matter()
    {
        NameId[] n = SixNames(new NameTable());
        var lv = new LevelArena();
        LevelId a = lv.Param(n[0]), b = lv.Param(n[1]), one = lv.Literal(1), two = lv.Literal(2);
        LevelId l = lv.IMax(lv.Succ(a), b);
        LevelId expected = lv.IMax(lv.Succ(one), two);
        Assert.Equal(expected, lv.InstantiateParams(l, [n[0], n[1]], [one, two]));
        Assert.Equal(expected, lv.InstantiateParams(l, [n[1], n[0]], [two, one]));
        Assert.Equal(expected, lv.InstantiateParams(l, [n[2], n[1], n[3], n[0]], [a, two, b, one]));
        Assert.Equal(expected, lv.InstantiateParams(l, [n[0], n[1], n[0]], [one, two, two]));
        // Swapped values are another request, and so is a name left out.
        Assert.Equal(lv.IMax(lv.Succ(two), one), lv.InstantiateParams(l, [n[0], n[1]], [two, one]));
        Assert.Equal(lv.IMax(lv.Succ(one), b), lv.InstantiateParams(l, [n[0]], [one]));
        Assert.Equal(lv.IMax(lv.Succ(a), two), lv.InstantiateParams(l, [n[1]], [two]));
        Assert.Equal(l, lv.InstantiateParams(l, [n[4]], [one]));
        Assert.Equal(expected, lv.InstantiateParams(l, [n[0], n[1]], [one, two]));
    }

    [Theory]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(6)]
    public void Levels_reading_many_parameters_keep_them_apart(int reads)
    {
        NameId[] n = SixNames(new NameTable());
        var lv = new LevelArena();
        LevelId l = lv.Param(n[0]);
        for (int i = 1; i < reads; i++) l = lv.Max(l, lv.Succ(lv.Param(n[i])));
        LevelId twice = lv.IMax(l, l);
        var args = new LevelId[6];
        for (int changed = 0; changed < 6; changed++)
        {
            for (int i = 0; i < 6; i++) args[i] = lv.Literal(i == changed ? 9 : 0);
            Assert.Equal(Reference(lv, l, n, args), lv.InstantiateParams(l, n, args));
            Assert.Equal(Reference(lv, twice, n, args), lv.InstantiateParams(twice, n, args));
        }
    }

    [Fact]
    public void A_refused_request_leaves_nothing_behind()
    {
        NameId[] n = SixNames(new NameTable());
        var lv = new LevelArena();
        LevelId l = lv.Max(lv.Succ(lv.Param(n[0])), lv.Param(n[1]));
        var foreign = new LevelId(100);
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.InstantiateParams(l, [n[0]], [foreign]));
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.InstantiateParams(l, [n[0]], [foreign]));
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.InstantiateParams(foreign, [n[0]], [l]));
        // The same number, once the arena has given it to a level, is an ordinary request.
        LevelId top = LevelArena.Zero;
        while (top.Value < foreign.Value) top = lv.Succ(top);
        Assert.Equal(foreign, top);
        Assert.Equal(lv.Max(lv.Succ(top), lv.Param(n[1])), lv.InstantiateParams(l, [n[0]], [foreign]));
    }

    [Fact]
    public void A_level_too_deep_is_declined_each_time_and_then_answered_on_a_large_stack()
    {
        NameId[] n = SixNames(new NameTable());
        var lv = new LevelArena();
        LevelId u = lv.Param(n[0]), v = lv.Param(n[1]), deep = u, expected = v;
        for (int i = 0; i < 100_000; i++)
        {
            deep = lv.Succ(deep);
            expected = lv.Succ(expected);
        }
        int declined = 0;
        On(512 * 1024, () =>
        {
            for (int i = 0; i < 2; i++)
                try { lv.InstantiateParams(deep, [n[0]], [v]); }
                catch (BudgetExceededException) { declined++; }
        });
        Assert.Equal(2, declined);
        LevelId answer = default;
        On(1 << 30, () => answer = lv.InstantiateParams(deep, [n[0]], [v]));
        Assert.Equal(expected, answer);
    }

    [Fact]
    public void A_frozen_arena_answers_several_threads_at_once()
    {
        var random = new Random(11);
        NameId[] names = SixNames(new NameTable());
        var lv = new LevelArena();
        List<LevelId> pool = Pool(lv, names, random, 120);
        var ps = new NameId[] { names[0], names[1], names[2] };
        var args = new LevelId[] { pool[0], pool[1], pool[5] };
        var expected = new LevelId[pool.Count];
        for (int i = 0; i < expected.Length; i++) expected[i] = Reference(lv, pool[i], ps, args);
        lv.Freeze();
        int wrong = 0;
        var threads = new Thread[4];
        for (int t = 0; t < threads.Length; t++)
        {
            threads[t] = new Thread(() =>
            {
                for (int round = 0; round < 200; round++)
                    for (int i = 0; i < expected.Length; i++)
                        if (lv.InstantiateParams(pool[i], ps, args) != expected[i]) Interlocked.Increment(ref wrong);
            });
            threads[t].Start();
        }
        foreach (Thread thread in threads) thread.Join();
        Assert.Equal(0, wrong);
        lv.Thaw();
    }

    private static void On(int stack, Action work)
    {
        var thread = new Thread(() => work(), maxStackSize: stack);
        thread.Start();
        thread.Join();
    }

    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(Func<Env, ExprArena, TypeChecker>? make = null)
        {
            Arena = new ExprArena(Levels);
            Tc = make?.Invoke(Env, Arena) ?? new TypeChecker(Env, Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = N("u");
            ExprId nat = C("Nat");
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("Nat.zero"), nat),
                new ConstructorDecl(N("Nat.succ"), Pi("n", nat, nat)),
            ]), N("Nat.rec"));
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Pi(string x, ExprId domain, ExprId body, BinderInfo info = BinderInfo.Default)
            => Arena.Forall(N(x), domain, body, info);
        public ExprId Lam(string x, ExprId domain, ExprId body, BinderInfo info = BinderInfo.Default)
            => Arena.Lam(N(x), domain, body, info);
    }

    [Fact]
    public void Terms_that_differ_in_binder_names_and_annotations_are_equal()
    {
        var w = new World();
        ExprId nat = w.C("Nat"), v0 = w.Arena.BVar(0), v1 = w.Arena.BVar(1);
        ExprId x = w.Pi("a", nat, w.Pi("b", nat, w.Arena.App(w.C("Nat.succ"), v1), BinderInfo.Implicit));
        ExprId y = w.Pi("c", nat, w.Pi("d", nat, w.Arena.App(w.C("Nat.succ"), v1)), BinderInfo.InstImplicit);
        Assert.NotEqual(x, y);
        Assert.True(w.Tc.IsDefEq(x, y));
        Assert.True(w.Tc.IsDefEq(y, x));
        Assert.True(w.Tc.IsDefEq(w.Lam("a", nat, v0), w.Lam("b", nat, v0, BinderInfo.StrictImplicit)));
    }

    [Fact]
    public void Terms_that_differ_in_anything_else_are_still_compared_or_refused()
    {
        var w = new World();
        ExprId nat = w.C("Nat"), v0 = w.Arena.BVar(0), v1 = w.Arena.BVar(1);
        ExprId zero = w.C("Nat.zero"), one = w.Arena.App(w.C("Nat.succ"), zero);
        Assert.False(w.Tc.IsDefEq(zero, one));
        // Which variable a body names is not an annotation.
        Assert.False(w.Tc.IsDefEq(
            w.Lam("a", nat, w.Lam("b", nat, v0)), w.Lam("a", nat, w.Lam("b", nat, v1, BinderInfo.Implicit))));
        Assert.False(w.Tc.IsDefEq(w.Pi("a", nat, nat), w.Pi("a", nat, w.Type0, BinderInfo.Implicit)));
        Assert.False(w.Tc.IsDefEq(w.Pi("a", nat, nat), w.Pi("a", w.Type0, nat, BinderInfo.Implicit)));
        Assert.False(w.Tc.IsDefEq(
            w.Pi("a", w.Arena.Sort(w.Levels.Literal(1)), nat), w.Pi("b", w.Arena.Sort(w.Levels.Literal(2)), nat)));
        // Equal by reduction only, so the walk over the terms cannot say so.
        Assert.True(w.Tc.IsDefEq(w.Arena.App(w.Lam("a", nat, v0), one), one));
        Assert.True(w.Tc.IsDefEq(w.Lam("a", nat, w.Arena.App(w.C("Nat.succ"), v0)), w.C("Nat.succ")));
    }

    [Fact]
    public void Universe_parameters_out_of_place_are_refused_wherever_they_stand()
    {
        var w = new World();
        ExprId nat = w.C("Nat"), sv = w.Arena.Sort(w.Levels.Param(w.N("v")));
        ExprId good = w.Arena.Sort(w.Levels.Param(w.N("w")));
        ExprId[] places =
        [
            sv, w.Pi("a", sv, nat), w.Pi("a", nat, sv), w.Lam("a", good, sv), w.Lam("a", sv, good),
            w.Arena.App(sv, nat), w.Arena.App(nat, sv), w.Arena.Let(w.N("a"), sv, nat, nat),
            w.Arena.Let(w.N("a"), nat, sv, nat), w.Arena.Let(w.N("a"), nat, nat, sv),
            w.Arena.Proj(w.N("Nat"), 0, sv), w.C("Nat", w.Levels.Succ(w.Levels.Param(w.N("v")))),
        ];
        NameId[] declared = [w.N("w")];
        foreach (ExprId place in places)
        {
            Assert.Throws<TypeCheckException>(() => w.Tc.CheckLevelParamsDeclared(declared, place));
            // A refusal is not remembered as a pass.
            Assert.Throws<TypeCheckException>(() => w.Tc.CheckLevelParamsDeclared(declared, place));
            w.Tc.CheckLevelParamsDeclared([w.N("w"), w.N("v")], place);
        }
        Assert.Throws<TypeCheckException>(
            () => w.Tc.CheckLevelParamsDeclared(declared, w.Pi("a", nat, w.Arena.MVar(0))));
        w.Tc.CheckLevelParamsDeclared(declared, w.Pi("a", good, nat));
    }

    private static World WithBox()
    {
        var w = new World();
        ExprId v0 = w.Arena.BVar(0), type = w.Type0;
        // Box (α : Type) : Type, with one constructor that holds an α.
        w.Tc.AddInductive(new InductiveDecl(w.N("Box"), [], w.Pi("α", type, type), 1, 0,
        [
            new ConstructorDecl(w.N("Box.mk"),
                w.Pi("α", type, w.Pi("a", v0, w.Arena.App(w.C("Box"), w.Arena.BVar(1))))),
        ]), w.N("Box.rec"));
        return w;
    }

    private static int Recursors(World w, params ExprId[] constructors)
    {
        var ctors = new ConstructorDecl[constructors.Length];
        for (int i = 0; i < ctors.Length; i++) ctors[i] = new ConstructorDecl(w.N("Tree.c" + i), constructors[i]);
        return w.Tc.AddInductiveFamily([new InductiveDecl(w.N("Tree"), [], w.Type0, 0, 0, ctors)],
            [w.N("Tree.rec")], k => w.N($"Tree.rec_{k}")).Length;
    }

    [Theory]
    [InlineData(0, 2)]
    [InlineData(1, 2)]
    [InlineData(2, 2)]
    [InlineData(3, 2)]
    [InlineData(4, 1)]
    [InlineData(5, 1)]
    [InlineData(6, 1)]
    public void Nested_and_plain_occurrences_are_told_apart_in_every_position(int shape, int recursors)
    {
        World w = WithBox();
        ExprId nat = w.C("Nat"), tree = w.C("Tree");
        ExprId boxTree = w.Arena.App(w.C("Box"), tree), boxNat = w.Arena.App(w.C("Box"), nat);
        ExprId field = shape switch
        {
            0 => w.Pi("a", boxTree, tree),
            1 => w.Pi("n", nat, w.Pi("a", boxTree, tree)),
            2 => w.Pi("f", w.Pi("n", nat, boxTree), tree),
            3 => w.Pi("a", w.Arena.App(w.C("Box"), boxTree), w.Pi("t", tree, tree)),
            4 => w.Pi("a", boxNat, tree),
            5 => w.Pi("t", tree, w.Pi("a", boxNat, tree)),
            _ => w.Pi("f", w.Pi("a", boxNat, tree), tree),
        };
        // A container of a container needs a recursor for each.
        if (shape == 3) recursors = 3;
        Assert.Equal(recursors, Recursors(w, tree, field));
        Assert.NotNull(w.Env.Find(w.N("Tree")));
    }

    [Fact]
    public void An_occurrence_to_the_left_of_an_arrow_is_refused_beside_any_other_field()
    {
        for (int shape = 0; shape < 3; shape++)
        {
            World w = WithBox();
            ExprId nat = w.C("Nat"), tree = w.C("Tree");
            ExprId bad = w.Pi("x", tree, nat);
            ExprId field = shape switch
            {
                0 => w.Pi("f", bad, tree),
                1 => w.Pi("n", w.Arena.App(w.C("Box"), nat), w.Pi("f", bad, tree)),
                _ => w.Pi("f", w.Arena.App(w.C("Box"), bad), tree),
            };
            Assert.Throws<InductiveException>(() => Recursors(w, tree, field));
            Assert.Null(w.Env.Find(w.N("Tree")));
            Assert.Equal(1, Recursors(w, tree, w.Pi("t", tree, tree)));
        }
    }

#if DIESIS_V5
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void One_walk_lifts_a_term_as_two_walks_do(int seed)
    {
        var random = new Random(seed);
        var w = new World();
        ExprArena a = w.Arena;
        var pool = new List<ExprId> { w.C("Nat"), w.Type0, a.FVar(3) };
        for (uint i = 0; i < 9; i++) pool.Add(a.BVar(i));
        for (uint i = 61; i < 68; i++) pool.Add(a.BVar(i));
        for (int i = 0; i < 1_500; i++)
        {
            ExprId Pick() => pool[random.Next(3) == 0 ? random.Next(pool.Count) : random.Next(Math.Max(0, pool.Count - 40), pool.Count)];
            ExprId x = Pick(), y = Pick(), z = Pick();
            var info = (BinderInfo)random.Next(4);
            pool.Add(random.Next(6) switch
            {
                0 => w.Lam("x" + random.Next(3), x, y, info),
                1 => w.Pi("y" + random.Next(3), x, y, info),
                2 => a.Let(w.N("z"), x, y, z),
                3 => a.Proj(w.N("Nat"), (uint)random.Next(2), x),
                _ => a.App(x, y),
            });
        }
        ulong known = 0;
        int first = 1, second = 1, left = 0;
        foreach (ExprId e in pool)
        {
            // Calls with the same amounts pass on what they know of the variables.
            if (left-- == 0) (known, first, second, left) = (0, 1 + random.Next(4), 1 + random.Next(8), random.Next(9));
            int cutoff = random.Next(6);
            (ExprId one, ExprId two) = w.Tc.LiftTwice(e, cutoff, first, second, ref known);
            Assert.Equal(Subst.LiftAt(a, e, cutoff, first), one);
            Assert.Equal(Subst.LiftAt(a, e, cutoff, second), two);
        }
    }

    [Fact]
    public void One_walk_lifts_shared_and_deep_terms_without_repeating_or_recursing()
    {
        var w = new World();
        ExprArena a = w.Arena;
        // As a tree, this has 2^200 leaves.
        ExprId shared = a.App(a.BVar(0), a.BVar(4));
        for (int i = 0; i < 200; i++) shared = a.App(shared, shared);
        // The same subterm under two depths of binders is two different questions.
        ExprId both = w.Lam("x", shared, a.App(shared, w.Lam("y", shared, shared)));
        ExprId deep = a.BVar(1), wide = a.BVar(1);
        for (int i = 0; i < 100_000; i++)
        {
            deep = w.Pi("x", w.C("Nat"), a.App(deep, a.BVar((uint)i + 1)));
            wide = a.App(wide, a.BVar((uint)(i % 7)));
        }
        Exception? failure = null;
        On(256 * 1024, () =>
        {
            try
            {
                ulong known = 0;
                foreach (ExprId e in new[] { shared, both, deep, wide, shared })
                {
                    (ExprId one, ExprId two) = w.Tc.LiftTwice(e, 1, 1, 5, ref known);
                    Assert.Equal(Subst.LiftAt(a, e, 1, 1), one);
                    Assert.Equal(Subst.LiftAt(a, e, 1, 5), two);
                }
            }
            catch (Exception e) { failure = e; }
        });
        Assert.Null(failure);
    }

    [Fact]
    public void Subterms_that_share_a_slot_of_the_lift_table_keep_their_own_answers()
    {
        var w = new World();
        ExprArena a = w.Arena;
        // The slot as the walk picks it, in the table of 256 it starts with.
        static int Slot(ExprId e, uint cutoff)
            => (int)(((((ulong)cutoff << 32) | e.Value) * 0x9E3779B97F4A7C15UL) >> 32) & 255;

        var bySlot = new Dictionary<int, List<ExprId>>();
        for (uint i = 0; i < 120; i++)
            for (uint j = 0; j < 120; j++)
            {
                ExprId e = a.App(a.BVar(i + 1), a.BVar(j + 1));
                int slot = Slot(e, 1);
                if (!bySlot.TryGetValue(slot, out List<ExprId>? row)) bySlot[slot] = row = [];
                row.Add(e);
            }
        List<ExprId> together = [];
        foreach (List<ExprId> row in bySlot.Values) if (row.Count > together.Count) together = row;
        Assert.True(together.Count >= 40);
        together = together.GetRange(0, 40);

        // Every one is met twice at one cutoff, and once more under a binder. The walk starts to
        // remember after 32 compound subterms, which the spine alone passes.
        ExprId all = a.BVar(1);
        for (int pass = 0; pass < 2; pass++)
            foreach (ExprId e in together) all = a.App(all, e);
        foreach (ExprId e in together) all = a.App(all, w.Lam("x", e, e));
        ulong known = 0;
        (ExprId one, ExprId two) = w.Tc.LiftTwice(all, 1, 2, 7, ref known);
        Assert.Equal(Subst.LiftAt(a, all, 1, 2), one);
        Assert.Equal(Subst.LiftAt(a, all, 1, 7), two);
    }

    [Fact]
    public void A_lift_that_overflows_an_index_is_refused_and_leaves_the_next_one_right()
    {
        var w = new World();
        ExprArena a = w.Arena;
        ExprId last = a.BVar(uint.MaxValue - 3), e = a.App(a.App(a.BVar(2), a.BVar(3)), last);
        for (int i = 0; i < 40; i++) e = a.App(a.App(a.BVar(2), a.BVar((uint)i)), e);
        Assert.Throws<OverflowException>(() => Subst.LiftAt(a, e, 1, 9));
        Assert.Throws<OverflowException>(() =>
        {
            ulong unused = 0;
            w.Tc.LiftTwice(e, 1, 1, 9, ref unused);
        });
        ExprId f = a.App(a.BVar(2), a.App(a.BVar(0), a.BVar(3)));
        for (int i = 0; i < 40; i++) f = a.App(a.App(a.BVar(2), a.BVar((uint)i)), f);
        ulong known = 0;
        (ExprId one, ExprId two) = w.Tc.LiftTwice(f, 1, 2, 9, ref known);
        Assert.Equal(Subst.LiftAt(a, f, 1, 2), one);
        Assert.Equal(Subst.LiftAt(a, f, 1, 9), two);
    }

    [Fact]
    public void A_recursor_is_the_same_with_and_without_a_step_ceiling()
    {
        World w = WithBox();
        ExprId type = w.Type0, v0 = w.Arena.BVar(0), v1 = w.Arena.BVar(1), v2 = w.Arena.BVar(2);
        (ExprId Type, ExprId[] Rules) Build(string name)
        {
            ExprId T(ExprId x) => w.Arena.App(w.C(name), x);
            var decl = new InductiveDecl(w.N(name), [], w.Pi("α", type, type), 1, 0,
            [
                new ConstructorDecl(w.N(name + ".a"), w.Pi("α", type, w.Pi("x", v0,
                    w.Pi("f", w.Pi("y", v1, w.Arena.App(w.C("Box"), v2)), T(v2), BinderInfo.InstImplicit)))),
                new ConstructorDecl(w.N(name + ".b"), w.Pi("α", type, w.Pi("t", T(v0),
                    w.Pi("g", w.Pi("y", v1, T(v2)), T(v2)), BinderInfo.Implicit))),
            ]);
            RecursorMeta rec = w.Tc.AddInductive(decl, w.N(name + ".rec"));
            return (w.Env.Find(w.N(name + ".rec"))!.Type, rec.RuleRightHandSides);
        }

        (ExprId freeType, ExprId[] freeRules) = Build("S");
        w.Tc.MaxTraverseStepsPerDeclaration = 1_000_000;
        (ExprId type2, ExprId[] rules2) = Build("T");
        // The two declarations differ in their names only.
        string[] parts = ["", ".a", ".b", ".rec"];
        ExprId InT(ExprId e) => Rename(w, e, parts);
        Assert.Equal(type2, InT(freeType));
        Assert.Equal(2, freeRules.Length);
        for (int i = 0; i < 2; i++) Assert.Equal(rules2[i], InT(freeRules[i]));
    }

    // Writes T for S in the constants of a term.
    private static ExprId Rename(World w, ExprId e, string[] parts)
    {
        ExprArena a = w.Arena;
        switch (a.Kind(e))
        {
            case ExprKind.Const:
                foreach (string part in parts)
                    if (a.ConstName(e) == w.N("S" + part)) return a.Const(w.N("T" + part), a.ConstLevels(e));
                return e;
            case ExprKind.App: return a.App(Rename(w, a.AppFn(e), parts), Rename(w, a.AppArg(e), parts));
            case ExprKind.Lam:
                return a.Lam(a.BinderName(e), Rename(w, a.BindingDomain(e), parts), Rename(w, a.BindingBody(e), parts), a.Binder(e));
            case ExprKind.ForallE:
                return a.Forall(a.BinderName(e), Rename(w, a.BindingDomain(e), parts), Rename(w, a.BindingBody(e), parts), a.Binder(e));
            default: return e;
        }
    }

    [Fact]
    public void Only_an_unbounded_question_is_answered_from_the_terms_alone()
    {
        var w = new World();
        ExprId nat = w.C("Nat");
        ExprId x = w.Pi("a", nat, nat), y = w.Pi("b", nat, nat, BinderInfo.Implicit);
        long before = w.Tc.ValueCheckerDirectCalls;
        Assert.True(w.Tc.IsDefEq(x, y));
        Assert.Equal(before, w.Tc.ValueCheckerDirectCalls);

        w.Tc.FuelPerDeclaration = 1_000;
        w.Tc.ResetFuel();
        Assert.True(w.Tc.IsDefEq(x, y));
        Assert.Equal(before + 1, w.Tc.ValueCheckerDirectCalls);
        w.Tc.FuelPerDeclaration = TypeChecker.NoLimit;
        w.Tc.MaxTraverseStepsPerDeclaration = 1_000_000;
        w.Tc.ResetFuel();
        Assert.True(w.Tc.IsDefEq(x, y));
        Assert.Equal(before + 2, w.Tc.ValueCheckerDirectCalls);
        w.Tc.MaxTraverseStepsPerDeclaration = TypeChecker.NoLimit;
        w.Tc.ResetFuel();
        Assert.False(w.Tc.IsDefEq(x, w.Pi("b", nat, w.Type0, BinderInfo.Implicit)));
        Assert.Equal(before + 3, w.Tc.ValueCheckerDirectCalls);
    }

    [Fact]
    public void A_question_under_a_resource_budget_takes_the_checked_route()
    {
        var w = new World((env, arena) => new TypeChecker(env, arena, new OpenBudget()) { UseValueChecker = true });
        ExprId nat = w.C("Nat");
        long before = w.Tc.ValueCheckerDirectCalls;
        Assert.True(w.Tc.IsDefEq(w.Pi("a", nat, nat), w.Pi("b", nat, nat, BinderInfo.Implicit)));
        Assert.Equal(before + 1, w.Tc.ValueCheckerDirectCalls);
    }

    private sealed class OpenBudget : IResourceBudget
    {
        public void Check(string phase, long progress) { }
    }
#endif
}
