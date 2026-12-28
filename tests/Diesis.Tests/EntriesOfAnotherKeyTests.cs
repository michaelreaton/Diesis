// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Numerics;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// An entry answers only for the key it was made for: not for another key with the same place or the
/// same hash, and not for one whose number was given away again.
/// </summary>
public sealed class EntriesOfAnotherKeyTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic;

    private static uint PolyPlace(ValueStore store, uint name, uint levels)
    {
        var hash = typeof(ValueStore).GetMethod("Hash2", Hidden)!.CreateDelegate<Func<uint, uint, uint>>();
        return (hash(name, levels) >> 1) & (uint)typeof(ValueStore).GetField("_polyMask", Hidden)!.GetValue(store)!;
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_constant_is_not_taken_for_the_same_name_with_other_levels_in_its_place(bool forTerm)
    {
        var store = new ValueStore(initialCapacity: 2_048);
        const uint Name = 9, Levels = 2;
        uint others = Levels + 1;
        while (PolyPlace(store, Name, others) != PolyPlace(store, Name, Levels)) others++;

        uint first = store.MkConst(new NameId((int)Name), Levels);
        Assert.Equal(first, store.ConstPolyAt(Name, Levels));
        Assert.Equal(0u, store.ConstPolyAt(Name, others));
        uint second = forTerm ? store.PutNewEvalConst(Nth(11), 0, Name, others) : store.MkConst(new NameId((int)Name), others);
        Assert.NotEqual(first, second);
        Assert.Equal((Name, others), (store.Nodes[second].A, store.Nodes[second].B));
        // Both are found again, the second behind the first.
        Assert.Equal(second, store.MkConst(new NameId((int)Name), others));
        Assert.Equal(first, store.MkConst(new NameId((int)Name), Levels));
        Assert.Equal(0u, store.ConstPolyAt(Name, others));
    }

    [Fact]
    public void Picked_levels_are_not_taken_for_another_list_with_the_same_hash()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint seed = (uint)typeof(ValueStore).GetField("ListSeed", Hidden)!.GetRawConstantValue()!;
        // The checksum of two words is that of the second alone, once the first is mixed into it. So for
        // every first word there is a second one that gives the same sum.
        const int A = 3, B = 4, C = 5;
        int d = (int)(B ^ BitOperations.Crc32C(seed, (uint)A) ^ BitOperations.Crc32C(seed, (uint)C));
        Assert.Equal(Sum(A, B), Sum(C, d));
        uint known = store.InternLevelList([new LevelId(A), new LevelId(B)]);
        uint from = store.InternLevelList([new LevelId(d), new LevelId(C)]);
        const ulong SecondThenFirst = 2 | (1 << 8);

        Assert.False(store.TryPickLevels(from, SecondThenFirst, out uint list), $"{list} is the list {known} of other levels");
        uint made = store.InternLevelList([new LevelId(C), new LevelId(d)]);
        Assert.NotEqual(known, made);
        Assert.True(store.TryPickLevels(from, SecondThenFirst, out list));
        Assert.Equal(made, list);

        uint Sum(int first, int second) => BitOperations.Crc32C(BitOperations.Crc32C(seed, (uint)first), (uint)second);
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    public void What_a_list_picked_is_forgotten_unless_the_levels_are_kept(bool compact, bool keepLevels)
    {
        var store = new ValueStore(initialCapacity: 2_048);
        NameId[] names = [new NameId(1), new NameId(2)];
        const uint ListInTerm = 7;
        uint before = Group();
        store.RememberPicks(before, ListInTerm, ValueStore.AllInOrder);
        Assert.True(store.TryGetPicks(before, ListInTerm, out ulong picks) && picks == ValueStore.AllInOrder);

        if (compact) store.ResetForCompaction();
        else store.ResetSession(keepLevels: keepLevels);
        uint after = Group();
        Assert.Equal(keepLevels, before == after);
        Assert.Equal(keepLevels, store.TryGetPicks(after, ListInTerm, out _));

        uint Group() => store.SubAt(store.InternSub(names, store.InternLevelList([new LevelId(3), new LevelId(4)]))).Group;
    }

    // Swap.{u, v} A B := Box.{v, u} A B gets the number that the levels of Same.{u, v} A B := Box.{u, v} A B had.
    [Fact]
    public void Levels_in_another_order_under_a_number_used_before_are_read_again()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var checker = new TypeChecker(env, arena) { UseValueChecker = true, ValueSessionBudget = 1 << 16 };
        NameId N(string s) => names.FromParts(s);
        NameId u = N("u"), v = N("v"), box = N("Box"), small = N("Small"), large = N("Large");
        LevelId lu = levels.Param(u), lv = levels.Param(v), one = levels.Literal(1), two = levels.Literal(2);
        ExprId Function(LevelId a, LevelId b, LevelId result)
            => arena.Forall(N("A"), arena.Sort(a), arena.Forall(N("B"), arena.Sort(b), arena.Sort(result)));
        ExprId Call(NameId head, LevelId a, LevelId b, ExprId x, ExprId y) => arena.App(arena.App(arena.Const(head, [a, b]), x), y);
        ExprId Body(LevelId a, LevelId b)
            => arena.Lam(N("A"), arena.Sort(a), arena.Lam(N("B"), arena.Sort(b), Call(box, a, b, arena.BVar(1), arena.BVar(0))));

        checker.AddDeclaration(ConstantKind.Axiom, box, [u, v], Function(lu, lv, lu), null);
        checker.AddDeclaration(ConstantKind.Axiom, small, [], arena.Sort(one), null);
        checker.AddDeclaration(ConstantKind.Axiom, large, [], arena.Sort(two), null);
        ExprId s = arena.Const(small, []), l = arena.Const(large, []);

        ExprArena.ArenaMark mark = arena.Mark();
        uint list = arena.ConstLevelsId(arena.Const(box, [lu, lv]));
        checker.AddDeclaration(ConstantKind.Definition, N("Same"), [u, v], Function(lu, lv, lu), Body(lu, lv));
        Assert.True(checker.IsDefEq(Call(N("Same"), one, two, s, l), Call(box, one, two, s, l)));
        env.Withdraw(N("Same"));
        arena.RollbackTo(mark);

        Assert.Equal(list, arena.ConstLevelsId(arena.Const(box, [lv, lu])));
        checker.AddDeclaration(ConstantKind.Definition, N("Swap"), [u, v], Function(lv, lu, lv), Body(lv, lu));
        ExprId swapped = Call(N("Swap"), one, two, l, s), right = Call(box, two, one, l, s), wrong = Call(box, one, two, s, l);
        Assert.True(checker.IsDefEq(swapped, right));
        Assert.False(checker.IsDefEq(swapped, wrong));
        checker.AddDeclaration(ConstantKind.Definition, N("good"), [], arena.Forall(N("x"), swapped, right), arena.Lam(N("x"), swapped, arena.BVar(0)));
        Assert.Throws<TypeCheckException>(() => checker.AddDeclaration(
            ConstantKind.Definition, N("bad"), [], arena.Forall(N("x"), swapped, wrong), arena.Lam(N("x"), swapped, arena.BVar(0))));
    }

    // C : (x : Type) -> (y : D) -> Type, where D reads a variable. Only #0, which is x, is one of this type.
    [Theory]
    [MemberData(nameof(DomainsThatReadAVariable))]
    public void A_domain_that_reads_no_earlier_binder_is_refused_if_a_constant_was_added_unchecked(string domain, bool useValueChecker, int variable)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var checker = new TypeChecker(env, arena) { UseValueChecker = useValueChecker };
        NameId N(string s) => names.FromParts(s);
        ExprId type = arena.Sort(levels.Literal(1));
        ExprId Arrow(ExprId from, ExprId to) => arena.Forall(N("_"), from, to);
        checker.AddDeclaration(ConstantKind.Axiom, N("T"), [], type, null);
        checker.AddDeclaration(ConstantKind.Axiom, N("Box"), [], Arrow(type, type), null);
        checker.AddDeclaration(ConstantKind.Axiom, N("Pair"), [], Arrow(type, Arrow(type, type)), null);
        ExprId t = arena.Const(N("T"), []), box = arena.Const(N("Box"), []), pair = arena.Const(N("Pair"), []);
        ExprId Domain(ExprId x, ExprId under) => domain switch
        {
            "variable" => x,
            "application" => arena.App(box, x),
            "nested application" => arena.App(arena.App(pair, arena.App(box, x)), t),
            "function to a constant" => Arrow(x, t),
            "function to the variable" => Arrow(t, under),
            "function from an application" => Arrow(arena.App(box, x), t),
            _ => throw new ArgumentOutOfRangeException(nameof(domain), domain, null),
        };
        void Unchecked(string name, uint index) => env.Add(new ConstantInfo(ConstantKind.Axiom, N(name), [],
            Arrow(type, Arrow(Domain(arena.BVar(index), arena.BVar(index + 1)), type)), null, ReducibilityKind.Regular, 0));
        checker.AddDeclaration(ConstantKind.Axiom, N("a"), [], Domain(t, t), null);
        ExprId a = arena.Const(N("a"), []);
        ExprId Call(string name) => arena.App(arena.App(arena.Const(N(name), []), t), a);

        Unchecked("Closed", 0);
        checker.AddDeclaration(ConstantKind.Axiom, N("good"), [], Call("Closed"), null);
        Unchecked("Open", (uint)variable);
        // Asked more than once: a domain can get its pattern only when it is met again.
        for (int time = 0; time < 5; time++)
            Assert.Throws<TypeCheckException>(() => checker.AddDeclaration(ConstantKind.Axiom, N("bad"), [], Call("Open"), null));
        // Nothing of it is left behind.
        checker.AddDeclaration(ConstantKind.Axiom, N("again"), [], Call("Closed"), null);
    }

    public static TheoryData<string, bool, int> DomainsThatReadAVariable()
    {
        var cases = new TheoryData<string, bool, int>();
        foreach (string domain in new[] { "variable", "application", "nested application", "function to a constant", "function to the variable", "function from an application" })
            foreach (int variable in new[] { 1, 2, 31, 32, 200, 1_000_000 })
                foreach (bool useValueChecker in new[] { false, true })
                    cases.Add(domain, useValueChecker, variable);
        return cases;
    }
}
#endif
