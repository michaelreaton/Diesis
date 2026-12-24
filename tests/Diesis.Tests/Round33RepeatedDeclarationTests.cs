// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A declaration whose type and value are the very terms of one this checker has already
/// checked, under the same universe parameters, needs no second check. Everything that is not
/// exactly that is checked as before.
/// </summary>
public sealed class Round33RepeatedDeclarationTests
{
    private sealed class Kernel
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId Type, Prop, D, E;

        public Kernel(bool values = true, IResourceBudget? budget = null)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena, budget) { UseValueChecker = values };
            Type = Arena.Sort(Levels.Literal(1));
            Prop = Arena.Sort(LevelArena.Zero);
            D = Ax("D", Type);
            E = Ax("E", Type);
            Ax("d", D);
            Ax("P", Prop);
            Ax("p", C("P"));
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Fun(ExprId domain, uint body = 0) => Arena.Lam(N("x"), domain, Arena.BVar(body));
        public ExprId Arrow(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);

        public ExprId Ax(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        public ConstantInfo Add(string name, ExprId type, ExprId? value,
            ConstantKind kind = ConstantKind.Definition, params string[] levels)
            => Tc.AddDeclaration(kind, N(name), [.. levels.Select(N)], type, value);

        public void Refuses(string name, ExprId type, ExprId? value,
            ConstantKind kind = ConstantKind.Definition, params string[] levels)
        {
            Assert.False(Env.Contains(N(name)), "the name must be free, or it is the name that is refused");
            Assert.Throws<TypeCheckException>(() => Add(name, type, value, kind, levels));
            Assert.False(Env.Contains(N(name)));
        }

#if DIESIS_V5
        public long Repeats => Tc.RepeatedDeclarations;
#else
        public long Repeats { get; }
#endif
    }

    private static void AssertRepeats(long expected, Kernel k)
    {
#if DIESIS_V5
        Assert.Equal(expected, k.Repeats);
#else
        Assert.Equal(0, k.Repeats);
#endif
    }

    [Theory]
    [InlineData(ConstantKind.Definition)]
    [InlineData(ConstantKind.Theorem)]
    [InlineData(ConstantKind.Opaque)]
    public void The_same_terms_are_checked_once_and_admitted_as_stated(ConstantKind kind)
    {
        var k = new Kernel();
        ConstantInfo first = k.Add("a", k.C("P"), k.C("p"), kind);
        ConstantInfo again = k.Tc.AddDeclaration(kind, k.N("b"), [], k.C("P"), k.C("p"), ReducibilityKind.Abbrev, 7);
        AssertRepeats(1, k);
        Assert.Same(again, k.Env.Get(k.N("b")));
        Assert.Equal((kind, k.N("b"), ReducibilityKind.Abbrev, 7u), (again.Kind, again.Name, again.Reducibility, again.Height));
        Assert.True(again.Order > first.Order);
        // It is a constant like any other: it can be used, and wrongly used.
        k.Add("c", k.C("P"), k.C("b"));
        k.Refuses("bad", k.D, k.C("b"));
    }

    [Fact]
    public void Another_kind_is_checked_for_what_that_kind_asks()
    {
        var k = new Kernel();
        ExprId type = k.Arrow(k.D, k.D), value = k.Fun(k.D);
        k.Add("a", type, value);
        // A theorem must state a proposition, and an axiom has no value.
        // A refusal forgets what was checked before it, so each question gets a new record.
        k.Refuses("t", type, value, ConstantKind.Theorem);
        k.Add("a1", type, value);
        k.Refuses("x", type, value, ConstantKind.Axiom);
        k.Add("a2", type, value);
        k.Refuses("n", type, null);
        k.Add("a3", type, value);
        k.Add("o", type, value, ConstantKind.Opaque);
        AssertRepeats(0, k);
    }

    [Fact]
    public void One_term_in_common_proves_nothing()
    {
        var k = new Kernel();
        ExprId dd = k.Arrow(k.D, k.D), ee = k.Arrow(k.E, k.E), onD = k.Fun(k.D), onE = k.Fun(k.E);
        int made = 0;
        void Records()
        {
            k.Add("a" + made, dd, onD);
            k.Add("b" + made++, ee, onE);
        }
        for (int i = 0; i < 3; i++)
        {
            Records();
            k.Refuses("x", dd, onE);
            Records();
            k.Refuses("y", ee, onD);
            Records();
            k.Refuses("z", onD, onD);
            Records();
            k.Refuses("w", onD, dd);
        }
        AssertRepeats(0, k);
        Records();
        k.Add("c", dd, onD);
        AssertRepeats(1, k);
    }

    [Fact]
    public void A_refusal_forgets_what_was_checked_before_it()
    {
        var k = new Kernel();
        k.Add("a", k.D, k.C("d"));
        k.Refuses("bad", k.E, k.C("d"));
        k.Add("b", k.D, k.C("d"));
        AssertRepeats(0, k);
        k.Add("c", k.D, k.C("d"));
        AssertRepeats(1, k);
    }

    [Fact]
    public void Universe_parameters_must_be_the_same_list()
    {
        var k = new Kernel();
        ExprId sort = k.Arena.Sort(k.Levels.Param(k.N("u")));
        ExprId type = k.Arrow(sort, sort), value = k.Fun(sort);
        k.Add("a", type, value, ConstantKind.Definition, "u");
        k.Refuses("none", type, value);
        k.Add("a1", type, value, ConstantKind.Definition, "u");
        k.Refuses("other", type, value, ConstantKind.Definition, "v");
        k.Add("a2", type, value, ConstantKind.Definition, "u");
        k.Refuses("twice", type, value, ConstantKind.Definition, "u", "u");
        AssertRepeats(0, k);
        k.Add("more", type, value, ConstantKind.Definition, "u", "v");
        k.Add("turned", type, value, ConstantKind.Definition, "v", "u");
        AssertRepeats(0, k);
        k.Add("same", type, value, ConstantKind.Definition, "v", "u");
        AssertRepeats(1, k);
        // The last list seen decides nothing for another one.
        k.Refuses("still none", type, value);
    }

    [Fact]
    public void What_was_refused_is_refused_again()
    {
        var k = new Kernel();
        for (int i = 0; i < 4; i++)
        {
            k.Refuses("a", k.E, k.C("d"));
            k.Refuses("b", k.C("d"), k.C("d"));
            k.Refuses("c", k.D, k.C("unknown"));
        }
        k.Add("ok", k.D, k.C("d"));
        k.Refuses("a", k.E, k.C("d"));
        AssertRepeats(0, k);
    }

    [Fact]
    public void A_name_is_still_declared_once_and_free_variables_are_still_refused()
    {
        var k = new Kernel();
        k.Add("a", k.D, k.C("d"));
        Assert.Throws<TypeCheckException>(() => k.Add("a", k.D, k.C("d")));
        ExprId free = k.Arena.FVar(3);
        k.Refuses("f", k.D, free);
        k.Refuses("f", k.D, free);
        AssertRepeats(0, k);
    }

    // A constant holds the array its caller gave. Changing it later must not make a record of
    // a list that nobody checked.
    [Fact]
    public void A_list_of_parameters_the_caller_changes_later_is_not_the_list_that_was_checked()
    {
        var k = new Kernel();
        ExprId sort = k.Arena.Sort(k.Levels.Param(k.N("u")));
        ExprId type = k.Arrow(sort, sort), value = k.Fun(sort);
        NameId[] own = [k.N("u")];
        k.Tc.AddDeclaration(ConstantKind.Definition, k.N("a"), own, type, value);
        own[0] = k.N("v");
        k.Refuses("b", type, value, ConstantKind.Definition, "v");
        own[0] = k.N("u");
        k.Tc.AddDeclaration(ConstantKind.Definition, k.N("a1"), own, type, value);
        own[0] = k.N("v");
        Assert.Throws<TypeCheckException>(() => k.Tc.AddDeclaration(ConstantKind.Definition, k.N("b"), own, type, value));
        AssertRepeats(0, k);
        k.Add("a2", type, value, ConstantKind.Definition, "u");
        k.Add("b", type, value, ConstantKind.Definition, "u");
        AssertRepeats(1, k);
        // Many lists, of which several share a place among the copies.
        for (int i = 0; i < 300; i++)
        {
            k.Add("l" + i, type, value, ConstantKind.Definition, "u", "w" + i);
            k.Add("m" + i, type, value, ConstantKind.Definition, "u", "w" + i);
        }
        AssertRepeats(301, k);
        for (int i = 0; i < 100; i++)
        {
            k.Refuses("c", type, value, ConstantKind.Definition, "w" + i);
            k.Add("n" + i, type, value, ConstantKind.Definition, "u", "w" + i);
            k.Refuses("c", type, value, ConstantKind.Definition, "w" + i, "w" + i);
            k.Add("o" + i, type, value, ConstantKind.Definition, "u", "w" + i);
        }
        AssertRepeats(301, k);
    }

    [Fact]
    public void A_record_that_no_check_made_is_no_proof()
    {
        // The caller vouches for these two, or promises a later check. Neither is one.
        var k = new Kernel();
        k.Tc.AdmitPreverified(ConstantKind.Definition, k.N("vouched"), [], k.E, k.C("d"), ReducibilityKind.Regular, 1);
        k.Refuses("a", k.E, k.C("d"));
        k.Tc.Register(ConstantKind.Definition, k.N("promised"), [], k.Arrow(k.E, k.E), k.Fun(k.D));
        k.Refuses("b", k.Arrow(k.E, k.E), k.Fun(k.D));
        AssertRepeats(0, k);
    }

    [Fact]
    public void A_withdrawn_record_is_no_proof()
    {
        var k = new Kernel();
        InductiveAdmission open = k.Tc.OpenAdmission();
        ExprId t = k.Ax("t", k.D);
        k.Add("a", k.D, t);
        k.Add("b", k.D, t);
        AssertRepeats(1, k);
        open.Dispose();

        k.Refuses("a", k.D, t);
        k.Ax("t", k.E);
        k.Refuses("a", k.D, t);
        k.Refuses("c", k.D, t);
        // The name is back, with other terms behind it.
        k.Add("a", k.E, t);
        k.Refuses("f", k.D, t);
        AssertRepeats(1, k);
        k.Add("e", k.E, t);
        k.Add("e1", k.E, t);
        AssertRepeats(2, k);
    }

    [Fact]
    public void A_constant_withdrawn_and_declared_with_another_type_is_another_constant()
    {
        var k = new Kernel();
        InductiveAdmission open = k.Tc.OpenAdmission();
        ExprId t = k.Ax("t", k.D);
        k.Add("a", k.D, t);
        open.Dispose();
        // Nothing is refused in between, so it is the withdrawal that must have been noticed.
        k.Ax("t", k.E);
        k.Refuses("a", k.D, t);
        AssertRepeats(0, k);
    }

    [Fact]
    public void A_withdrawn_name_that_is_back_with_the_same_terms_is_no_proof_either()
    {
        var k = new Kernel();
        InductiveAdmission open = k.Tc.OpenAdmission();
        ExprId t = k.Ax("t", k.D);
        k.Add("a", k.D, t);
        open.Dispose();
        k.Ax("t", k.E);
        // Vouched for under the old name, with the very terms of the record.
        k.Tc.AdmitPreverified(ConstantKind.Definition, k.N("a"), [], k.D, t, ReducibilityKind.Regular, 1);
        k.Refuses("b", k.D, t);
        AssertRepeats(0, k);
    }

    [Fact]
    public void A_term_id_that_was_handed_out_again_is_another_term()
    {
        var k = new Kernel();
        ExprArena.ArenaMark mark = k.Arena.Mark();
        ExprId type = k.Arrow(k.D, k.D), value = k.Fun(k.D);
        k.Add("a", type, value);
        k.Arena.RollbackTo(mark);
        // The same ids now hold a type and a function that do not belong together.
        ExprId type2 = k.Arrow(k.E, k.D), value2 = k.Fun(k.D);
        Assert.Equal((type.Value, value.Value), (type2.Value, value2.Value));
        k.Refuses("b", type2, value2);
        AssertRepeats(0, k);
    }

    [Fact]
    public void Records_older_than_the_mark_outlive_a_rollback()
    {
        var k = new Kernel();
        ExprId type = k.Arrow(k.D, k.D), value = k.Fun(k.D);
        k.Add("a", type, value);
        ExprArena.ArenaMark mark = k.Arena.Mark();
        k.Arrow(k.E, k.Arrow(k.E, k.D));
        k.Arena.RollbackTo(mark);
        k.Add("b", type, value);
        AssertRepeats(1, k);

        // One record from before the next mark and one from after it. The later one goes, and
        // the ids it had now hold a type and a function that do not belong together.
        mark = k.Arena.Mark();
        ExprId type2 = k.Arrow(k.E, k.E), value2 = k.Fun(k.E);
        k.Add("c", type2, value2);
        k.Arena.RollbackTo(mark);
        // A second rollback, to a later place, must not hide the first.
        ExprId type3 = k.Arrow(k.E, k.D), value3 = k.Fun(k.E);
        k.Arena.RollbackTo(k.Arena.Mark());
        Assert.Equal((type2.Value, value2.Value), (type3.Value, value3.Value));
        k.Refuses("g", type3, value3);
        AssertRepeats(1, k);
        k.Add("e", type, value);
        k.Add("f", type, value);
        Assert.True(!HasTable || k.Repeats >= 2);
    }

    [Fact]
    public void Under_a_ceiling_every_declaration_is_checked()
    {
        var k = new Kernel();
        ExprId type = k.Arrow(k.D, k.Arrow(k.D, k.D)), value = k.Arena.Lam(k.N("x"), k.D, k.Fun(k.D));
        k.Add("a", type, value);
        k.Tc.MaxTraverseStepsPerDeclaration = 1;
        Assert.Throws<BudgetExceededException>(() => k.Add("b", type, value));
        k.Tc.MaxTraverseStepsPerDeclaration = TypeChecker.NoLimit;
        k.Add("a1", type, value);
        k.Tc.FuelPerDeclaration = 0;
        Assert.Throws<BudgetExceededException>(() => k.Add("b", type, value));
        k.Tc.FuelPerDeclaration = TypeChecker.NoLimit;
        AssertRepeats(0, k);
        k.Add("a2", type, value);
        k.Add("b", type, value);
        AssertRepeats(1, k);
    }

    private sealed class Watching : IResourceBudget
    {
        public int Asked;
        public void Check(string phase, long progress) => Asked++;
    }

    [Fact]
    public void Under_a_resource_budget_every_declaration_is_checked()
    {
        var budget = new Watching();
        var k = new Kernel(budget: budget);
        k.Add("a", k.D, k.C("d"));
        int before = budget.Asked;
        k.Add("b", k.D, k.C("d"));
        Assert.True(budget.Asked > before);
        AssertRepeats(0, k);
    }

    // What a checker that has seen no other definition answers to each question below.
    private static readonly System.Collections.Generic.Dictionary<(int, int, int, ConstantKind), bool> s_alone = [];

    // Every pair of few types and values, right and wrong, asked many times over. The answer is
    // the one a checker gives that has seen no other definition, also when all records compete
    // for the same few entries. A refusal forgets the records, so before each question some that
    // share a term with it are made again.
    [Theory]
    [InlineData(1, false)]
    [InlineData(2, false)]
    [InlineData(3, true)]
    public void Repeats_change_no_answer(int seed, bool crowded)
    {
        var random = new Random(seed);
        var shared = new Kernel();
        int taken = 0, refused = 0, made = 0;
        var good = new System.Collections.Generic.List<(int T, int V, int Levels, ConstantKind Kind)>();
        for (int i = 0; i < 3000; i++)
        {
            int t = random.Next(7), v = random.Next(7), levels = random.Next(4);
            ConstantKind kind = random.Next(3) switch { 0 => ConstantKind.Theorem, 1 => ConstantKind.Opaque, _ => ConstantKind.Definition };

            bool Ask(Kernel k, string name, int t, int v, int levels, ConstantKind kind)
            {
                ExprId sort = k.Arena.Sort(k.Levels.Param(k.N("u")));
                ExprId[] types = [k.D, k.E, k.C("P"), k.Arrow(k.D, k.D), k.Arrow(k.C("P"), k.C("P")), k.Arrow(sort, sort), k.Type];
                ExprId[] values = [k.C("d"), k.D, k.C("p"), k.Fun(k.D), k.Fun(k.C("P")), k.Fun(sort), k.Prop];
                string[] names = levels switch { 0 => [], 1 => ["u"], 2 => ["v"], _ => ["u", "v"] };
                try { k.Add(name, types[t], values[v], kind, names); return true; }
                catch (TypeCheckException) { return false; }
            }

#if DIESIS_V5
            if (crowded)
            {
                FieldInfo table = typeof(TypeChecker).GetField("_checkedNames", BindingFlags.Instance | BindingFlags.NonPublic)!;
                table.SetValue(shared.Tc, new int[2]);
                typeof(TypeChecker).GetField("_checkedParams", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(shared.Tc, new int[2]);
                typeof(TypeChecker).GetField("_checkedNamesCount", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(shared.Tc, 0);
            }
#endif
            if (!s_alone.TryGetValue((t, v, levels, kind), out bool alone))
                s_alone[(t, v, levels, kind)] = alone = Ask(new Kernel(), "x", t, v, levels, kind);
            (int T, int V, int Levels, ConstantKind Kind)[] near = [.. good.Where(g => g.T == t || g.V == v)];
            random.Shuffle(near);
            foreach (var g in near.Take(4))
                Assert.True(Ask(shared, "g" + made++, g.T, g.V, g.Levels, g.Kind));
            Assert.Equal(alone, Ask(shared, "n" + i, t, v, levels, kind));
            if (alone) taken++; else refused++;
            if (alone && !good.Contains((t, v, levels, kind))) good.Add((t, v, levels, kind));
        }
        Assert.True(taken > 100 && refused > 100, $"{taken} taken, {refused} refused");
        if (!crowded) Assert.True(shared.Repeats > 20 || !HasTable, $"{shared.Repeats} repeats, {taken} taken");
    }

    // Many records at once, so that the table grows and entries meet.
    [Fact]
    public void Every_record_is_found_again_after_the_table_has_grown()
    {
        var k = new Kernel();
        const int count = 3000;
        ExprId type = k.D, value = k.C("d");
        var pairs = new (ExprId Type, ExprId Value)[count];
        for (int i = 0; i < count; i++)
        {
            // The type is D by way of a definition of its own, so no two pairs agree.
            k.Add("T" + i, k.Type, i == 0 ? type : k.C("T" + (i - 1)));
            pairs[i] = (k.C("T" + i), value);
            k.Add("a" + i, pairs[i].Type, pairs[i].Value);
        }
        AssertRepeats(0, k);
        for (int i = 0; i < count; i++) k.Add("b" + i, pairs[i].Type, pairs[i].Value);
        if (HasTable) Assert.True(k.Repeats > count * 9 / 10, $"{k.Repeats} of {count} found");
        for (int i = 0; i < count; i += 100)
        {
            k.Refuses("bad", pairs[i].Type, k.C("p"));
            k.Add("c" + i, pairs[i].Type, pairs[i].Value);
        }
    }

#if DIESIS_V5
    private static bool HasTable => true;
#else
    private static bool HasTable => false;
#endif
}
