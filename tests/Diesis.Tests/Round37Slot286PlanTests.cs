// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A plan taken from the shared store is told by one word or two which of its operations name their
/// arguments by position. A plan found by its term in the memo of a checker is that term's own.
/// </summary>
public sealed class Round37Slot286PlanTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public;
    private const int MostOperations = 127;
    private static readonly NameTable Names = new();

    private static FieldInfo Field(string name)
        => typeof(ValueChecker).GetField(name, Hidden) ?? throw new MissingFieldException(name);
    private static MethodInfo Method(string name)
        => typeof(ValueChecker).GetMethod(name, Hidden) ?? throw new MissingMethodException(name);
    private static object Get(object of, string name)
        => (of.GetType().GetField(name, Hidden) ?? throw new MissingFieldException(name)).GetValue(of)!;

    private static NameId N(string s) { lock (Names) return Names.FromParts(s); }

    private static ExprArena Loaded(Func<ExprArena, List<ExprId>> terms, out List<ExprId> roots)
    {
        var a = new ExprArena(new LevelArena(), blockShift: 8);
        a.BeginBulkLoad();
        roots = terms(a);
        int last = a.Count;
        // Whole blocks are shared.
        for (uint i = 0; a.Count < last + 600; i++) a.NatLit(1000 + i);
        a.EndBulkLoad();
        a.CompactLoadedBlocks();
        Assert.True(roots.Max(r => r.Value) < (uint)a.LoadedNodes.Length);
        return a;
    }

    private static ValueChecker Checker(ExprArena arena)
        => new(new TypeChecker(new Env(), arena) { UseValueChecker = true }, new Env(), arena, arena.Levels);

    private static ExprId Apps(ExprArena a, ExprId head, IEnumerable<ExprId> arguments)
        => arguments.Aggregate(head, a.App);

    // Everything a run of the plan reads, with the arguments of wide operations in place.
    private static List<string> Text(ValueChecker checker, int id)
    {
        if (id < 0) return ["refused"];
        object plan = ((Array)Get(checker, "_telePlans")).GetValue(id)!;
        var ops = (Array)Get(checker, "_teleOps");
        var arguments = (byte[])Get(checker, "_teleArgOps");
        int start = (int)Get(plan, "OpStart"), count = (byte)Get(plan, "OpCount");
        var text = new List<string> { $"{Get(plan, "MinRegs")} {Get(plan, "ResultSlot")}" };
        for (int i = 0; i < count; i++)
        {
            object op = ops.GetValue(start + i)!;
            // The kind, and after it what the plan says about the levels of the head.
            object told = Get(op, "Kind");
            byte all = Convert.ToByte(told, null), without = Convert.ToByte(Enum.Parse(told.GetType(), "Without"), null);
            string kind = Enum.ToObject(told.GetType(), (byte)(all & without)).ToString()!;
            byte arity = (byte)Get(op, "ArityOrFlags");
            uint b = (uint)Get(op, "B");
            string last = kind is "AppConstN" or "AppValN" ? string.Join(",", arguments.AsSpan((int)b, arity & 0x3F).ToArray()) : $"at {b}";
            text.Add($"{kind}+{all & ~without} {Get(op, "Target")} {arity} {Get(op, "Arg0")} {Get(op, "A")} {last}");
        }
        return text;
    }

    private static bool Wide(string operation) => operation.StartsWith("AppConstN", StringComparison.Ordinal) || operation.StartsWith("AppValN", StringComparison.Ordinal);

    // Children in groups of twenty under one root, wide where the choice says so. No two are the same.
    private static ExprId Row(ExprArena a, int number, int children, Func<int, bool> wide)
    {
        IEnumerable<ExprId> Slots(int i) => Enumerable.Range(0, wide(i) ? 9 + i % 5 : 2)
            .Select(k => a.BVar((uint)((number + i * 7 + k * k + (i >> k & 1)) % 24)));
        var groups = Enumerable.Range(0, children).Chunk(20)
            .Select((g, k) => Apps(a, a.Const(N("group" + k), []), g.Select(i => Apps(a, a.Const(N("child" + i), []), Slots(i))).ToArray()));
        return Apps(a, a.Const(N("row" + number), []), groups.Concat(Enumerable.Range(0, 9).Select(k => a.BVar((uint)(k * k % 24)))).ToArray());
    }

    [Fact]
    public void Each_wide_operation_of_a_shared_plan_finds_its_arguments()
    {
        Func<int, bool>[] choices = [_ => true, _ => false, i => i % 2 == 0, i => i is 0 or 30 or 31 or 59, i => i >= 32, i => i < 32, i => i >= 64, i => i is 60 or 61 or 119];
        List<ExprId> Terms(ExprArena a)
        {
            var roots = new List<ExprId>();
            foreach (Func<int, bool> wide in choices)
                foreach (int children in (int[])[1, 5, 6, 28, 29, 30, 31, 59, 60, 61, 62, 90, 118, 119, 120, 121]) roots.Add(Row(a, roots.Count, children, wide));
            // The largest plan with one more operation around it.
            roots.Add(a.App(a.Const(N("around"), []), Row(a, roots.Count, 120, _ => false)));
            // And one that needs no word at all.
            roots.Add(a.App(a.Const(N("narrow"), []), a.App(a.Const(N("child"), []), a.BVar(3))));
            return roots;
        }

        MethodInfo compile = Method("CompileExprPlan");
        ExprArena alone = Loaded(Terms, out List<ExprId> roots), shared = Loaded(Terms, out List<ExprId> same);
        Assert.Equal(roots, same);
        ValueChecker plain = Checker(alone);
        Dictionary<ExprId, List<string>> expected = roots.ToDictionary(r => r, r => Text(plain, (int)compile.Invoke(plain, [r])!));
        shared.Mark();
        shared.Freeze();
        ExprArena one = shared.Fork(shared.Levels.Fork()), two = shared.Fork(shared.Levels.Fork());
        ValueChecker first = Checker(one), second = Checker(two);
        foreach (ExprId root in roots) Assert.Equal(expected[root], Text(first, (int)compile.Invoke(first, [root])!));
        // In the other order, so that nothing lies where it lay in the first checker.
        foreach (ExprId root in Enumerable.Reverse(roots)) Assert.Equal(expected[root], Text(second, (int)compile.Invoke(second, [root])!));
        Assert.Same(Field("_sharedCode").GetValue(first), Field("_sharedCode").GetValue(second));
        // Both ends of each word and both sides of its middle, in plans of the largest size as well.
        List<string>[] full = [.. expected.Values.Where(t => t.Count == 1 + MostOperations)];
        Assert.True(full.Length >= 4);
        foreach (int bit in (int[])[0, 31, 32, 63, 64, 95, 96, 126]) Assert.Contains(full, t => Wide(t[1 + bit]));
        foreach (int bit in (int[])[0, 31, 32, 63, 64, 95, 96]) Assert.Contains(full, t => !Wide(t[1 + bit]));
        Assert.Contains(expected.Values, t => t.Count > 1 && !t.Exists(Wide));
        // And the size at which one word no longer suffices.
        Assert.Contains(expected.Values, t => t.Count == 1 + 64 && t.Exists(Wide));
        Assert.Contains(expected.Values, t => t.Count == 1 + 66 && t.Exists(Wide));
        // One more than that is refused, and the store says so to the second checker.
        Assert.Equal(["refused"], expected[roots[^2]]);
        Assert.Equal(1 + MostOperations, Text(plain, (int)compile.Invoke(plain, [alone.AppArg(roots[^2])])!).Count);
        Assert.Contains(expected.Values, t => t[0] == "refused");
        Assert.DoesNotContain(expected.Values, t => t.Count > 1 + MostOperations);
    }

    // Four places for some hundred terms: nearly each asks for the place of another one.
    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    [InlineData(1 << 15)]
    [InlineData(1 << 19)]
    public void The_memo_gives_each_term_its_own_plan(int places)
    {
        List<ExprId> Terms(ExprArena a)
            => [.. Enumerable.Range(0, 300).Select(i => Apps(a, a.Const(N("f" + i % 37), []), Enumerable.Range(0, 1 + i % 9).Select(k => a.BVar((uint)((i + k) % 20)))))];

        MethodInfo compile = Method("CompileExprPlan"), find = Method("TryCompileExprPlan");
        ExprArena arena = Loaded(Terms, out List<ExprId> roots);
        ValueChecker plain = Checker(arena), checker = Checker(arena);
        FieldInfo memo = Field("_planMemo");
        memo.SetValue(checker, Array.CreateInstance(memo.FieldType.GetElementType()!, places));
        var random = new Random(places);
        for (int i = 0; i < 3000; i++)
        {
            ExprId root = roots[random.Next(roots.Count)];
            int plan = (int)find.Invoke(checker, [root])!;
            Assert.Equal(plan, (int)find.Invoke(checker, [root])!);
            Assert.Equal(Text(plain, (int)compile.Invoke(plain, [root])!), Text(checker, plan));
        }
        // What a rollback takes back is dropped, what stays is still found.
        uint limit = roots[150].Value;
        Dictionary<uint, int> before = Entries(memo, checker);
        Method("PruneCode").Invoke(checker, [limit]);
        Dictionary<uint, int> after = Entries(memo, checker);
        Assert.Equal(before.Where(e => e.Key < limit).OrderBy(e => e.Key), after.OrderBy(e => e.Key));
        if (places > 1) Assert.True(after.Count > 0 && after.Count < before.Count);
    }

    private static Dictionary<uint, int> Entries(FieldInfo memo, ValueChecker checker)
        => ((Array)memo.GetValue(checker)!).Cast<object>().Select(e => (Expr: (uint)Get(e, "Expr"), Plan: (int)Get(e, "Plan")))
            .Where(e => e.Plan != 0).ToDictionary(e => e.Expr, e => e.Plan);

    // The checker of a long round has the larger memo, and one without sessions of its own the small one.
    [Fact]
    public void A_checker_of_a_long_round_keeps_more_plans()
    {
        ExprArena arena = Loaded(a => [a.App(a.Const(N("f"), []), a.BVar(0))], out _);
        ValueChecker checker = Checker(arena);
        FieldInfo memo = Field("_planMemo");
        int small = ((Array)memo.GetValue(checker)!).Length;
        Method("MakeRoomForCode").Invoke(checker, null);
        int large = ((Array)memo.GetValue(checker)!).Length;
        Assert.True(large > small);
        // Both are indexed by the low bits of the term.
        Assert.True(int.IsPow2(small) && int.IsPow2(large));
    }
}
#endif
