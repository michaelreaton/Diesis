// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Level lists and substitutions of levels stay in the store when its values go. The next
/// session has to check as one that starts with nothing.
/// </summary>
public sealed class Round37Slot286Tests
{
    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal Env Env { get; } = new();
        internal ExprArena Arena { get; }
        internal TypeChecker Tc { get; }
        private int _serial;

        internal World(bool useValueChecker, int budget)
        {
            Arena = new ExprArena(new LevelArena());
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker, ValueSessionBudget = budget };
        }

        internal LevelArena L => Arena.Levels;
        internal NameId N(string name) => Names.FromParts(name);
        internal LevelId P(string name) => L.Param(N(name));
        internal ExprId V(int index) => Arena.BVar((uint)index);
        internal ExprId Sort(LevelId level) => Arena.Sort(level);
        internal ExprId C(string name, params ReadOnlySpan<LevelId> levels) => Arena.Const(N(name), levels);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        internal ExprId Apps(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }
        internal void Axiom(string name, ExprId type, params string[] levels)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [.. levels.Select(N)], type, null);
        internal void Define(ExprId type, ExprId value, params string[] levels)
            => Tc.AddDeclaration(ConstantKind.Definition, N("d" + _serial++), [.. levels.Select(N)], type, value);
        internal void Reject(ExprId type, ExprId value, params string[] levels)
            => Assert.Throws<TypeCheckException>(() => Define(type, value, levels));
    }

    // F.{u, v} : Sort u -> Sort v -> Sort (max u v), and mk.{u, v} : (A : Sort u) -> (B : Sort v) -> F.{u, v} A B
    private static World Polymorphic(bool useValueChecker, int budget)
    {
        var w = new World(useValueChecker, budget);
        ExprId f = w.Pi(w.Sort(w.P("u")), w.Pi(w.Sort(w.P("v")), w.Sort(w.L.Succ(w.L.Max(w.P("u"), w.P("v"))))));
        w.Axiom("F", f, "u", "v");
        w.Axiom("mk", w.Pi(w.Sort(w.P("u")), w.Pi(w.Sort(w.P("v")),
            w.Apps(w.C("F", w.P("u"), w.P("v")), w.V(1), w.V(0)))), "u", "v");
        return w;
    }

    [Theory]
    [InlineData(true, 1)]
    [InlineData(true, 64)]
    [InlineData(true, 1 << 20)]
    [InlineData(false, 1)]
    public void Every_pair_of_levels_is_told_from_every_other_in_sessions_of_any_length(bool useValueChecker, int budget)
    {
        World w = Polymorphic(useValueChecker, budget);
        LevelId[] levels =
        [
            w.L.Literal(1), w.L.Literal(2), w.P("a"), w.P("b"), w.L.Succ(w.P("a")),
            w.L.Succ(w.L.Max(w.P("a"), w.P("b"))), w.L.Succ(w.L.IMax(w.P("a"), w.P("b"))),
        ];
        string[] names = ["a", "b"];
        for (int i = 0; i < levels.Length; i++) w.Axiom("t" + i, w.Sort(levels[i]), names);
        ExprId T(int i) => w.C("t" + i, w.P("a"), w.P("b"));
        for (int round = 0; round < 2; round++)
            for (int i = 0; i < levels.Length; i++)
                for (int j = 0; j < levels.Length; j++)
                {
                    ExprId type = w.Apps(w.C("F", levels[i], levels[j]), T(i), T(j));
                    w.Define(type, w.Apps(w.C("mk", levels[i], levels[j]), T(i), T(j)), names);
                    int other = (j + 1) % levels.Length;
                    w.Reject(type, w.Apps(w.C("mk", levels[i], levels[other]), T(i), T(j)), names);
                    w.Reject(type, w.Apps(w.C("mk", levels[i], levels[other]), T(i), T(other)), names);
                    if (i != j) w.Reject(type, w.Apps(w.C("mk", levels[j], levels[i]), T(j), T(i)), names);
                }
    }

    [Theory]
    [InlineData(true, 1)]
    [InlineData(true, 1 << 20)]
    [InlineData(false, 1)]
    public void A_level_checked_in_one_session_is_checked_again_for_other_parameters(bool useValueChecker, int budget)
    {
        World w = Polymorphic(useValueChecker, budget);
        w.Axiom("s", w.Sort(w.P("a")), "a");
        ExprId s = w.C("s", w.P("a"));
        ExprId call = w.Apps(w.C("mk", w.P("a"), w.P("a")), s, s);
        ExprId type = w.Apps(w.C("F", w.P("a"), w.P("a")), s, s);
        for (int i = 0; i < 3; i++)
        {
            w.Define(type, call, "a");
            w.Define(type, call, "b", "a");
            w.Reject(type, call);
            w.Reject(type, call, "b");
            w.Define(type, call, "a", "c");
        }
    }

    [Theory]
    [InlineData(true, 1)]
    [InlineData(true, 1 << 20)]
    [InlineData(true, 64)]
    public void A_constant_that_comes_back_with_its_parameters_in_another_order_gets_a_substitution_of_its_own(bool useValueChecker, int budget)
    {
        World w = Polymorphic(useValueChecker, budget);
        w.Axiom("one", w.Sort(w.L.Literal(1)));
        w.Axiom("two", w.Sort(w.L.Literal(2)));
        ExprId type = w.Pi(w.Sort(w.P("u")), w.Pi(w.Sort(w.P("v")), w.Sort(w.L.Literal(1))));
        ExprId right = w.Apps(w.C("g", w.L.Literal(1), w.L.Literal(2)), w.C("one"), w.C("two"));
        ExprId swapped = w.Apps(w.C("g", w.L.Literal(1), w.L.Literal(2)), w.C("two"), w.C("one"));
        for (int i = 0; i < 3; i++)
        {
            w.Axiom("g", type, "u", "v");
            w.Define(w.Sort(w.L.Literal(1)), right);
            w.Reject(w.Sort(w.L.Literal(1)), swapped);
            w.Env.Withdraw(w.N("g"));
            w.Axiom("g", type, "v", "u");
            w.Define(w.Sort(w.L.Literal(1)), swapped);
            w.Reject(w.Sort(w.L.Literal(1)), right);
            w.Env.Withdraw(w.N("g"));
        }
    }

    [Theory]
    [InlineData(true, 1)]
    [InlineData(true, 1 << 20)]
    [InlineData(false, 1)]
    public void A_level_list_made_after_a_rollback_is_not_taken_for_the_one_that_had_its_id(bool useValueChecker, int budget)
    {
        World w = Polymorphic(useValueChecker, budget);
        w.Axiom("one", w.Sort(w.L.Literal(1)));
        w.Axiom("two", w.Sort(w.L.Literal(2)));
        LevelId[] levels = [w.L.Literal(1), w.L.Literal(2)];
        ExprArena.ArenaMark mark = w.Arena.Mark();
        for (int i = 0; i < 4; i++)
        {
            ExprId a = w.C(i % 2 == 0 ? "one" : "two"), b = w.C(i % 2 == 0 ? "two" : "one");
            LevelId u = levels[i % 2], v = levels[1 - i % 2];
            // The list of this constant has the same id in each turn, and other levels.
            ExprId call = w.Apps(w.C("mk", u, v), a, b);
            ExprId type = w.Apps(w.C("F", u, v), a, b);
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("turn"), [], type, call);
            w.Reject(type, w.Apps(w.C("mk", u, v), b, a));
            w.Env.Withdraw(w.N("turn"));
            w.Arena.RollbackTo(mark);
        }
    }

#if DIESIS_V5
    private static readonly BindingFlags Hidden = BindingFlags.NonPublic | BindingFlags.Instance;

    private static NameId[] Params(int count) => [.. Enumerable.Range(1, count).Select(i => new NameId(i))];

    private static void SetField(object target, string name, object value)
        => target.GetType().GetField(name, Hidden)!.SetValue(target, value);

    [Fact]
    public void Kept_levels_answer_with_the_same_ids_and_dropped_ones_with_none()
    {
        var levels = new LevelArena();
        var store = new ValueStore();
        LevelId[] Row(int i) => [levels.Literal(i), levels.Literal(i + 1)];
        uint[] lists = [.. Enumerable.Range(0, 5_000).Select(i => store.InternLevelList(Row(i)))];
        uint single = store.InternLevelList1(levels.Literal(7));
        uint sub = store.InternSubForConst(new NameId(9), Params(2), lists[3]);
        store.PutLevelListSubst(sub, 11, lists[4]);
        store.PutIdentLevelList(12, lists[5]);
        store.PutLevelSubst(sub, levels.Literal(1), levels.Literal(2));

        store.ResetSession(1 << 20, keepLevels: true);
        Assert.NotEqual(1, store.LevelListCount);
        Assert.Equal(1, store.ValueCount);
        for (int i = 0; i < lists.Length; i++) Assert.Equal(lists[i], store.InternLevelList(Row(i)));
        Assert.Equal(single, store.InternLevelList1(levels.Literal(7)));
        Assert.Equal(sub, store.InternSubForConst(new NameId(9), Params(2), lists[3]));
        Assert.Equal(sub, store.InternSub(Params(2), lists[3]));
        Assert.True(store.TryGetLevelListSubst(sub, 11, out uint list) && list == lists[4]);
        Assert.True(store.TryGetIdentLevelList(12, out list) && list == lists[5]);
        Assert.True(store.TryGetLevelSubst(sub, levels.Literal(1), out LevelId level) && level == levels.Literal(2));

        store.ResetSession(1 << 20, keepLevels: false);
        Assert.Equal(1, store.LevelListCount);
        Assert.Equal(1, store.LevelListCount);
        Assert.Equal(1, store.SubCount);
        Assert.False(store.TryGetLevelListSubst(sub, 11, out _));
        Assert.False(store.TryGetIdentLevelList(12, out _));
        Assert.False(store.TryGetLevelSubst(sub, levels.Literal(1), out _));
        // The first list now gets the first id, whatever had it before.
        uint first = store.InternLevelList(Row(4_999));
        Assert.Equal(lists[0], first);
        Assert.Equal(Row(4_999), store.LevelListSpan(first).ToArray());
        uint again = store.InternSubForConst(new NameId(9), Params(2), first);
        Assert.Equal(first, store.Subs[again].LevelListId);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Levels_live_and_go_by_their_own_stamp_when_either_stamp_starts_over(bool valueStamp)
    {
        var levels = new LevelArena();
        var store = new ValueStore();
        LevelId[] row = [levels.Literal(3), levels.Literal(5)], other = [levels.Literal(5), levels.Literal(3)];
        uint Fill()
        {
            uint list = store.InternLevelList(row);
            store.PutLevelListSubst(store.InternSubForConst(new NameId(2), Params(2), list), 11, list);
            return list;
        }
        // Entries with the stamp that comes after the last one.
        uint old = Fill();
        SetField(store, valueStamp ? "_epoch" : "_levelEpoch", uint.MaxValue);
        uint kept = Fill();
        if (valueStamp)
        {
            Assert.Equal(old, kept);
            store.ResetSession(1 << 20, keepLevels: true);
            Assert.NotEqual(1, store.LevelListCount);
            Assert.Equal(1u, store.Epoch);
            Assert.Equal(kept, store.InternLevelList(row));
            Assert.True(store.TryGetLevelListSubst(1, 11, out uint list) && list == kept);
        }
        store.ResetSession(1 << 20, keepLevels: false);
        Assert.Equal(1, store.LevelListCount);
        Assert.False(store.TryGetLevelListSubst(1, 11, out _));
        uint fresh = store.InternLevelList(other);
        Assert.Equal(other, store.LevelListSpan(fresh).ToArray());
        Assert.NotEqual(fresh, store.InternLevelList(row));
    }

    [Fact]
    public void Levels_that_outgrew_what_a_session_may_leave_behind_are_dropped()
    {
        var levels = new LevelArena();
        var store = new ValueStore();
        for (int i = 0; i < 40_000; i++) store.InternLevelList([levels.Literal(i % 200), levels.Literal(i / 200)]);
        store.ResetSession(1, keepLevels: true);
        Assert.Equal(1, store.LevelListCount);
        Assert.Equal(1, store.LevelListCount);
        uint list = store.InternLevelList([levels.Literal(1), levels.Literal(2)]);
        Assert.Equal([levels.Literal(1), levels.Literal(2)], store.LevelListSpan(list).ToArray());
    }

    [Theory]
    [InlineData(1)]
    [InlineData(1 << 20)]
    public void A_rollback_alone_ends_the_levels_too(int budget)
    {
        World w = Polymorphic(true, budget);
        w.Axiom("one", w.Sort(w.L.Literal(1)));
        w.Axiom("two", w.Sort(w.L.Literal(2)));
        var checker = new ValueChecker(w.Tc, w.Env, w.Arena, w.L) { SessionValueBudget = budget };
        int order = 100;
        void Check(ExprId type, ExprId value)
            => checker.CheckDeclaration(ConstantKind.Definition, w.N("test"), [], type, value,
                order++, int.MaxValue, builtinsMask: 0, checkState: null, readableState: 0,
                cancellation: null, resourceBudget: null, nat: null, str: null,
                natName: NameId.Anonymous, stringName: NameId.Anonymous);
        LevelId one = w.L.Literal(1), two = w.L.Literal(2);
        ExprId a = w.C("one"), b = w.C("two"), type = w.Sort(w.L.Literal(3));
        ExprArena.ArenaMark mark = w.Arena.Mark();
        for (int i = 0; i < 4; i++)
        {
            // Nothing is withdrawn or refused before the rollback. The one list has the same id each time.
            (LevelId u, LevelId v, ExprId x, ExprId y) = i % 2 == 0 ? (one, two, a, b) : (two, one, b, a);
            Check(type, w.Apps(w.C("F", u, v), x, y));
            w.Arena.RollbackTo(mark);
        }
        Check(type, w.Apps(w.C("F", one, two), a, b));
        w.Arena.RollbackTo(mark);
        Assert.Throws<TypeCheckException>(() => Check(type, w.Apps(w.C("F", two, one), a, b)));
    }

    [Fact]
    public void A_session_keeps_the_levels_and_one_after_a_refusal_or_a_withdrawal_does_not()
    {
        World w = Polymorphic(true, 1);
        w.Axiom("s", w.Sort(w.P("a")), "a");
        ExprId s = w.C("s", w.P("a"));
        // Another term each time: a declaration that repeats one is not checked again.
        int turn = 0;
        ExprId type = w.Sort(w.L.Succ(w.L.Max(w.P("a"), w.P("a"))));
        void Right()
        {
            string atom = "x" + turn++;
            w.Axiom(atom, w.Sort(w.P("a")), "a");
            w.Define(type, w.Apps(w.C("F", w.P("a"), w.P("a")), s, w.C(atom, w.P("a"))), "a");
        }
        ValueStore Store() => w.Tc.ValueCheckerForTesting!.StoreForTesting;
        uint Stamp() => (uint)typeof(ValueStore).GetField("_levelEpoch", Hidden)!.GetValue(Store())!;

        Right();
        uint stamp = Stamp(), values = Store().Epoch;
        Right();
        Right();
        Assert.Equal(stamp, Stamp());
        Assert.NotEqual(values, Store().Epoch);

        w.Reject(w.Sort(w.L.Literal(1)), w.Apps(w.C("F", w.P("a"), w.P("a")), s, s), "a");
        Right();
        Assert.NotEqual(stamp, Stamp());

        w.Axiom("gone", w.Sort(w.L.Literal(1)));
        Right();
        stamp = Stamp();
        w.Env.Withdraw(w.N("gone"));
        Right();
        Right();
        Assert.NotEqual(stamp, Stamp());
    }
#endif
}
