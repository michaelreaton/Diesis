// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Numbers that a program makes up itself and hands to the arena or the checker. A file never leads to them:
/// a number no term begins at, a variable that no environment reaches, a name more than the table holds.
/// </summary>
public sealed class NumbersFromCallersTests
{
    private static (ExprArena Arena, LevelArena Levels, ExprId Last) Loaded(bool compact)
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels, blockShift: 8);
        arena.BeginBulkLoad();
        for (uint i = 0; i < 1024; i++) arena.BVar(i % 13);
        arena.EndBulkLoad();
        if (compact) Assert.True(arena.CompactLoadedBlocks());
        return (arena, levels, Nth(compact ? arena.LoadedNodes.Length / TermNodes.Step - 1 : arena.Count - 1));
    }

    private static void IsNoTerm(ExprId id, Action use)
        => Assert.Equal(id.Value, Assert.IsType<uint>(Assert.Throws<ArgumentOutOfRangeException>(use).ActualValue));

    [Fact]
    public void Terms_begin_at_the_numbers_that_the_arena_gives_out_and_at_no_other()
    {
        for (uint number = 0; number < 10_000; number++) Assert.Equal(number % TermNodes.Step == 0, TermNodes.Begins(number));
        for (uint number = uint.MaxValue; number > uint.MaxValue - 10_000; number--) Assert.Equal(number % TermNodes.Step == 0, TermNodes.Begins(number));
    }

    // The last words of such a term lie behind the array.
    [Fact]
    public void A_number_inside_of_the_last_loaded_term_is_refused_and_nothing_behind_the_table_is_read()
    {
        (ExprArena arena, _, ExprId last) = Loaded(compact: true);
        Assert.Equal(arena.LoadedNodes.Length, (int)last.Value + TermNodes.Step);
        Assert.Equal(ExprKind.BVar, arena.Kind(last));
        for (uint more = 1; more < TermNodes.Step; more++)
        {
            var inside = new ExprId(last.Value + more);
            Assert.ThrowsAny<Exception>(() => arena.Kind(inside));
            Assert.ThrowsAny<Exception>(() => arena.BVarIndex(inside));
            Assert.ThrowsAny<Exception>(() => arena.LooseBVars(inside));
            Assert.ThrowsAny<Exception>(() => arena.SameLeaf(inside, last));
        }
        arena.Freeze();
        ExprArena fork = arena.Fork(arena.Levels.Fork());
        Assert.ThrowsAny<Exception>(() => fork.Kind(new ExprId(last.Value + 1)));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Terms_are_compared_and_made_only_of_terms(bool compact)
    {
        (ExprArena arena, _, ExprId last) = Loaded(compact);
        ExprId good = Nth(3);
        foreach (uint number in new[] { last.Value + 1, last.Value + 2, good.Value + 1, (uint)arena.Count * TermNodes.Step, uint.MaxValue })
        {
            var bad = new ExprId(number);
            IsNoTerm(bad, () => arena.StructurallyEqual(bad, good));
            IsNoTerm(bad, () => arena.StructurallyEqualIgnoringBinderInfo(bad, good));
            IsNoTerm(bad, () => arena.StructurallyEqualIgnoringBinderInfo(good, bad));
            int before = arena.Count;
            IsNoTerm(bad, () => arena.App(bad, good));
            IsNoTerm(bad, () => arena.App(good, bad));
            IsNoTerm(bad, () => arena.Lam(NameId.Anonymous, bad, good));
            IsNoTerm(bad, () => arena.Forall(NameId.Anonymous, good, bad));
            IsNoTerm(bad, () => arena.Let(NameId.Anonymous, good, good, bad));
            IsNoTerm(bad, () => arena.Proj(new NameId(1), 0, bad));
            Assert.Equal(before, arena.Count);
        }
    }

    [Fact]
    public void A_load_takes_no_number_inside_of_a_term()
    {
        var arena = new ExprArena(new LevelArena(), blockShift: 8);
        arena.BeginBulkLoad();
        for (uint i = 0; i < 256; i++) arena.BVar(i % 13);
        ExprId good = Nth(3), bad = new(Nth(255).Value + 1);
        IsNoTerm(bad, () => arena.AppendAppBulk(bad, good));
        IsNoTerm(bad, () => arena.AppendAppBulk(good, bad));
        IsNoTerm(bad, () => arena.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, NameId.Anonymous, bad, good));
        IsNoTerm(bad, () => arena.AppendBinderBulk(ExprKind.ForallE, BinderInfo.Default, NameId.Anonymous, good, bad));
    }

    [Fact]
    public void The_checker_takes_only_terms()
    {
        (ExprArena arena, LevelArena levels, ExprId last) = Loaded(compact: true);
        ExprId good = arena.Sort(levels.Succ(LevelArena.Zero)), type = arena.Sort(levels.Succ(levels.Succ(LevelArena.Zero)));
        foreach (bool useValueChecker in new[] { true, false })
        {
            var checker = new TypeChecker(new Env(), arena) { UseValueChecker = useValueChecker };
            foreach (uint number in new[] { last.Value + 1, last.Value + 2, 1u, uint.MaxValue })
            {
                var bad = new ExprId(number);
                IsNoTerm(bad, () => checker.Infer(bad));
                IsNoTerm(bad, () => checker.Whnf(bad));
                IsNoTerm(bad, () => checker.ExplainWhnf(bad));
                IsNoTerm(bad, () => checker.IsDefEq(bad, good));
                IsNoTerm(bad, () => checker.IsDefEq(good, bad));
                IsNoTerm(bad, () => checker.AddDeclaration(ConstantKind.Definition, new NameId(1), [], bad, good));
                IsNoTerm(bad, () => checker.AddDeclaration(ConstantKind.Definition, new NameId(1), [], type, bad));
                IsNoTerm(bad, () => checker.Register(ConstantKind.Definition, new NameId(1), [], type, bad));
            }
            Assert.Equal(type, checker.Infer(good));
        }
    }

    private static List<NameId> Fill(NameTable names, int count)
    {
        var made = new List<NameId>();
        for (int i = 0; i < count; i++) made.Add(i % 2 == 0 ? names.Str(NameId.Anonymous, $"n{i}") : names.Num(NameId.Anonymous, i));
        return made;
    }

    // The most that an array of the runtime holds takes 60 GB, so the table is told of a smaller one.
    [Theory]
    [InlineData(128)]
    [InlineData(200)]
    [InlineData(256)]
    [InlineData(300)]
    public void A_full_table_of_names_refuses_the_next_name_and_keeps_those_it_has(int most)
    {
        var names = new NameTable(most);
        List<NameId> made = Fill(names, most - 1);
        Assert.Equal(most, names.Count);
        var refused = new Action[]
        {
            () => names.Num(NameId.Anonymous, 1_000_000),
            () => names.Str(NameId.Anonymous, "one more"),
            () => names.Str(NameId.Anonymous, new string('x', 1 << 21)),
            () => names.Str(NameId.Anonymous, "half of a pair \ud800"),
        };
        foreach (Action name in refused)
            for (int time = 0; time < 2; time++) Assert.Contains("table of names is full", Assert.Throws<ArenaCapacityException>(name).Message, StringComparison.Ordinal);
        Assert.Equal(most, names.Count);
        Assert.Equal(made, Fill(names, most - 1));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Only_the_variable_whose_successor_leaves_its_type_is_refused(bool bulk)
    {
        var arena = new ExprArena(new LevelArena());
        if (bulk) arena.BeginBulkLoad();
        Assert.Throws<ArgumentOutOfRangeException>(() => arena.BVar(uint.MaxValue));
        Assert.Throws<ArgumentOutOfRangeException>(() => arena.FVar(uint.MaxValue));
        Assert.Equal(0, arena.Count);
        foreach (uint number in new[] { (1u << 31) - 1, 1u << 31, 0xFFFF_FFC0u, uint.MaxValue - 1 })
        {
            ExprId variable = arena.BVar(number), free = arena.FVar(number);
            Assert.False(arena.IsClosed(variable));
            Assert.Equal((number, number + 1), (arena.BVarIndex(variable), arena.LooseBVars(variable)));
            Assert.Equal((number, number + 1), (arena.FVarId(free), arena.MaxFVarPlus1(free)));
        }
    }

    [Fact]
    public void A_variable_is_not_lifted_past_the_largest_number()
    {
        var arena = new ExprArena(new LevelArena());
        ExprId variable = arena.BVar(uint.MaxValue - 1);
        Assert.Throws<ArgumentOutOfRangeException>(() => Subst.Lift(arena, variable, 1));
        // The sum would be a small number and name a variable near by.
        foreach (int amount in new[] { 2, 3, 100, int.MaxValue }) Assert.Throws<OverflowException>(() => Subst.Lift(arena, variable, amount));
        Assert.Equal(arena.BVar(uint.MaxValue - 1), Subst.Lift(arena, arena.BVar(uint.MaxValue - 6), 5));
    }

    [Theory]
    [InlineData(1u, 1)]
    [InlineData(64u, 1)]
    [InlineData(65u, 2)]
    [InlineData(1u << 31, 1 << 25)]
    [InlineData((1u << 31) + 1, (1 << 25) + 1)]
    [InlineData(0xFFFF_FFC0u, (1 << 26) - 1)]
    [InlineData(0xFFFF_FFC1u, 1 << 26)]
    [InlineData(uint.MaxValue, 1 << 26)]
    public void The_words_of_a_set_are_counted_without_leaving_the_type(uint loose, int words) => Assert.Equal(words, Node.WordsFor(loose));

    // Every term below reads further than there can be values, also under its two binders.
    private static uint FirstRefused => (uint)ValueStore.DefaultMaxValues + 2;

    public static TheoryData<uint, bool, bool> FarVariables()
    {
        var data = new TheoryData<uint, bool, bool>();
        foreach (uint number in new[] { FirstRefused, 1u << 31, 0xFFFF_FFC0u, uint.MaxValue - 1 })
            foreach (bool loaded in new[] { false, true })
                foreach (bool useValueChecker in new[] { false, true }) data.Add(number, loaded, useValueChecker);
        return data;
    }

    // No environment closes such a term, and a set of its variables would take up to half a gigabyte.
    [Theory]
    [MemberData(nameof(FarVariables))]
    public void The_checker_refuses_a_term_that_reads_further_than_any_environment_goes(uint number, bool loaded, bool useValueChecker)
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels, blockShift: 8);
        if (loaded) arena.BeginBulkLoad();
        ExprId prop = arena.Sort(LevelArena.Zero), type = arena.Sort(levels.Succ(LevelArena.Zero)), near = arena.BVar(0), far = arena.BVar(number);
        ExprId identity = arena.Lam(default, prop, near);
        ExprId[] terms =
        [
            far, arena.App(far, near), arena.App(near, far), arena.App(identity, far), arena.App(arena.App(identity, arena.BVar(70)), far),
            arena.Lam(default, prop, far), arena.Lam(default, far, near), arena.Lam(default, prop, arena.App(near, far)),
            arena.Lam(default, prop, arena.Lam(default, prop, arena.App(arena.App(near, arena.BVar(100)), far))),
            arena.Forall(default, prop, far), arena.Forall(default, far, prop), arena.Forall(default, prop, arena.App(identity, far)),
            arena.Let(default, type, prop, far), arena.Let(default, type, far, near), arena.Proj(new NameId(1), 0, far),
        ];
        if (loaded)
        {
            for (uint i = 0; arena.Count < 1024; i++) arena.BVar(i);
            arena.EndBulkLoad();
            Assert.True(arena.CompactLoadedBlocks());
            // Without these instructions no term has a number.
            if (ShapeNumbers.IsSupported) WideWords.Give(arena);
        }
        var checker = new TypeChecker(new Env(), arena) { UseValueChecker = useValueChecker };
        Assert.True(arena.StructurallyEqual(type, checker.Infer(prop)));
        Assert.True(arena.StructurallyEqual(prop, checker.Whnf(prop)));
        Assert.False(checker.IsDefEq(prop, type));
        checker.AddDeclaration(ConstantKind.Definition, new NameId(2), [], type, prop);

        // The smallest of the sets takes 64 MB. The tables of the checker are there by now.
        void Small(Action ask)
        {
            long before = GC.GetAllocatedBytesForCurrentThread();
            ask();
            Assert.InRange(GC.GetAllocatedBytesForCurrentThread() - before, 0, 32L << 20);
        }
        foreach (ExprId term in terms)
        {
            Small(() => Assert.Throws<TypeCheckException>(() => checker.Infer(term)));
            Small(() => Assert.ThrowsAny<TypeCheckException>(() => checker.AddDeclaration(ConstantKind.Definition, new NameId(1), [], type, term)));
            Small(() => Assert.ThrowsAny<TypeCheckException>(() => checker.AddDeclaration(ConstantKind.Axiom, new NameId(1), [], term, null)));
            Small(() => Assert.True(checker.IsDefEq(term, term)));
            if (useValueChecker)
            {
                // Each loose variable would need a value of its own.
                Small(() => Assert.Throws<BudgetExceededException>(() => checker.Whnf(term)));
                Small(() => Assert.Throws<BudgetExceededException>(() => checker.IsDefEq(term, prop)));
                Small(() => Assert.Throws<BudgetExceededException>(() => checker.IsDefEq(prop, term)));
            }
            else
            {
                Small(() => Assert.False(arena.IsClosed(checker.Whnf(term))));
                Small(() => Assert.False(checker.IsDefEq(term, prop)));
                Small(() => Assert.False(checker.IsDefEq(prop, term)));
            }
        }
        Assert.True(arena.StructurallyEqual(type, checker.Infer(prop)));
        Assert.True(checker.IsDefEq(arena.App(identity, prop), prop));
    }
}
