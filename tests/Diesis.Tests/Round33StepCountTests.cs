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
/// An ordinary step counts once, and the traversal total is derived from it. Totals, ceilings,
/// budgets and abandoned comparisons must come out as if every step had counted in both.
/// </summary>
public sealed class Round33StepCountTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class Counting : IResourceBudget
    {
        public readonly List<long> Seen = [];
        public long FailAt = long.MaxValue;
        public void Check(string phase, long steps)
        {
            Seen.Add(steps);
            if (steps >= FailAt) throw new BudgetExceededException("budget");
        }
    }

    // The counters by themselves, with the bounds assigned as every entry into checking does.
    private sealed class Counter
    {
        private readonly ValueChecker _checker;
        private readonly Action _burn, _traverse;

        internal Counter(long fuel = TypeChecker.NoLimit, long ceiling = TypeChecker.NoLimit, IResourceBudget? budget = null,
            CheckCancellation? stop = null)
        {
            var levels = new LevelArena();
            var arena = new ExprArena(levels);
            var env = new Env();
            _checker = new ValueChecker(new TypeChecker(env, arena) { UseValueChecker = true }, env, arena, levels);
            var burn = typeof(ValueChecker).GetMethod("Burn", Hidden)!.CreateDelegate<Action<uint>>(_checker);
            _burn = () => burn(1);
            _traverse = typeof(ValueChecker).GetMethod("CountTraverse", Hidden)!.CreateDelegate<Action>(_checker);
            Set("_resourceBudget", budget);
            Set("_cancellation", stop);
            if (stop is not null) Set("_nextPoll", _checker.FuelBurned);
            Set("_maxTraverseSteps", ceiling);
            typeof(ValueChecker).GetProperty("_fuel", Hidden)!.SetValue(_checker, fuel);
        }

        private void Set(string name, object? value) => typeof(ValueChecker).GetField(name, Hidden)!.SetValue(_checker, value);
        internal void Deadline(long value) => typeof(ValueChecker).GetProperty("_earlyDeadline", Hidden)!.SetValue(_checker, value);
        internal long Fuel => _checker.FuelBurned;
        internal long Total => _checker.TraverseStepsThisDeclaration;
        internal void Burn(int times = 1) { for (int i = 0; i < times; i++) _burn(); }
        internal void Traverse(int times = 1) { for (int i = 0; i < times; i++) _traverse(); }
    }

    [Fact]
    public void Both_kinds_of_step_reach_the_total()
    {
        var c = new Counter();
        c.Burn(3); c.Traverse(2); c.Burn(); c.Traverse();
        Assert.Equal((4L, 7L), (c.Fuel, c.Total));
    }

    [Theory]
    [InlineData("b", 1)]
    [InlineData("t", 1)]
    [InlineData("bbbb", 4)]
    [InlineData("tbtb", 4)]
    [InlineData("bttbb", 5)]
    [InlineData("ttttb", 5)]
    public void The_ceiling_stops_the_first_step_past_it(string steps, int ceiling)
    {
        foreach (char next in "bt")
        {
            var c = new Counter(ceiling: ceiling);
            foreach (char s in steps) { if (s == 'b') c.Burn(); else c.Traverse(); }
            Assert.Equal(ceiling, c.Total);
            var ex = Assert.Throws<BudgetExceededException>(() => { if (next == 'b') c.Burn(); else c.Traverse(); });
            Assert.Contains("traversal ceiling", ex.Message, StringComparison.Ordinal);
            Assert.Equal(ceiling + 1, c.Total);
        }
    }

    [Fact]
    public void Fuel_runs_out_before_the_ceiling_is_looked_at()
    {
        var c = new Counter(fuel: 3, ceiling: 3);
        c.Burn(3);
        var ex = Assert.Throws<BudgetExceededException>(() => c.Burn());
        Assert.Contains("step ceiling", ex.Message, StringComparison.Ordinal);
        // The step that found no fuel was no traversal.
        Assert.Equal((4L, 3L), (c.Fuel, c.Total));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_abandoned_step_is_no_traversal_and_counting_goes_on(bool ceiling)
    {
        var c = new Counter(ceiling: ceiling ? 1_000 : TypeChecker.NoLimit);
        c.Burn(2);
        c.Deadline(4);
        c.Burn(2);
        Assert.ThrowsAny<Exception>(() => c.Burn());
        c.Deadline(long.MaxValue);
        Assert.Equal((5L, 4L), (c.Fuel, c.Total));
        c.Burn(5); c.Traverse(3);
        Assert.Equal((10L, 12L), (c.Fuel, c.Total));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_budget_sees_every_step_and_a_refused_one_is_no_traversal(bool ceiling)
    {
        var budget = new Counting { FailAt = 4 };
        var c = new Counter(ceiling: ceiling ? 1_000 : TypeChecker.NoLimit, budget: budget);
        c.Burn(3); c.Traverse(2);
        Assert.Throws<BudgetExceededException>(() => c.Burn());
        Assert.Equal([1L, 2L, 3L, 4L], budget.Seen);
        Assert.Equal((4L, 5L), (c.Fuel, c.Total));
    }

    // Another thread asks for the stop, so a step or two either way means nothing. A stop asked
    // for beforehand still ends the first step, and a later one is seen within a fixed number.
    [Theory]
    [InlineData(TypeChecker.NoLimit, 0, 1)]
    [InlineData(TypeChecker.NoLimit, 1, 32)]
    [InlineData(TypeChecker.NoLimit, 5, 32)]
    [InlineData(TypeChecker.NoLimit, 33, 32)]
    [InlineData(TypeChecker.NoLimit, 1_000, 32)]
    [InlineData(1_000_000, 0, 1)]
    [InlineData(1_000_000, 5, 1)]
    public void A_requested_stop_ends_the_check_soon(long ceiling, int before, int within)
    {
        var stop = new CheckCancellation();
        var c = new Counter(ceiling: ceiling, stop: stop);
        c.Burn(before);
        stop.Request();
        Assert.Throws<OperationCanceledException>(() => c.Burn(within));
        Assert.True(c.Fuel <= before + within);
    }

    // Moving a bound works out the limit again. That must not put off the next look.
    [Fact]
    public void Moving_the_deadline_at_every_step_does_not_hide_a_stop()
    {
        var stop = new CheckCancellation();
        var c = new Counter(stop: stop);
        c.Burn(3);
        stop.Request();
        Assert.Throws<OperationCanceledException>(() =>
        {
            for (int i = 0; i < 32; i++)
            {
                c.Deadline(1_000 + i);
                c.Burn();
                c.Deadline(long.MaxValue);
            }
        });
    }

    // Looking for a stop must leave every real bound exact.
    [Theory]
    [InlineData(1)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(64)]
    [InlineData(65)]
    public void The_allowance_is_exact_while_a_stop_may_come(int fuel)
    {
        var c = new Counter(fuel: fuel, stop: new CheckCancellation());
        c.Burn(fuel);
        Assert.Equal((fuel, fuel), (c.Fuel, c.Total));
        Assert.Throws<BudgetExceededException>(() => c.Burn());
        Assert.Equal((fuel + 1L, (long)fuel), (c.Fuel, c.Total));
    }

    // Declarations through every entry: each starts from zero, and removing a ceiling restores
    // the unlimited count exactly.
    [Fact]
    public void Each_declaration_starts_its_own_total()
    {
        // Each run has an environment of its own, so that none reuses a judgment. The
        // declaration after the first must not inherit the first one's total.
        static (long First, long Second) Run(long ceiling)
        {
            var names = new NameTable();
            var levels = new LevelArena();
            var arena = new ExprArena(levels);
            var tc = new TypeChecker(new Env(), arena) { UseValueChecker = true, MaxTraverseStepsPerDeclaration = ceiling };
            ExprId type = arena.Sort(levels.Literal(1));
            ExprId identityType = arena.Forall(names.FromParts("A"), type, arena.Forall(names.FromParts("x"), arena.BVar(0), arena.BVar(1)));
            ExprId identity = arena.Lam(names.FromParts("A"), type, arena.Lam(names.FromParts("x"), arena.BVar(0), arena.BVar(0)));
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("first"), [], identityType, identity);
            long first = tc.TraverseStepsThisDeclaration;
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("second"), [], identityType, identity);
            return (first, tc.TraverseStepsThisDeclaration);
        }
        (long First, long Second) free = Run(TypeChecker.NoLimit);
        Assert.True(free.First > 1);
        Assert.True(free.Second <= free.First);
        (long First, long Second) limited = Run(1_000_000);
        long exact = Math.Max(limited.First, limited.Second);
        // Were the total carried over, the second declaration would pass this ceiling.
        Assert.Equal(limited, Run(exact));
        Assert.Contains("traversal ceiling",
            Assert.Throws<BudgetExceededException>(() => Run(exact - 1)).Message, StringComparison.Ordinal);
    }

    // Many alike declarations in one session cost the same once the first has filled the
    // tables. A total that is not taken back at each entry would keep growing. Each is about a
    // constant of its own: a repeat of the very same terms is answered by the first check.
    [Theory]
    [InlineData(TypeChecker.NoLimit)]
    [InlineData(1_000_000)]
    public void Alike_declarations_report_alike_totals(long ceiling)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), arena) { UseValueChecker = true, MaxTraverseStepsPerDeclaration = ceiling };
        ExprId type = arena.Sort(levels.Literal(1));
        var totals = new List<long>();
        for (int i = 0; i < 12; i++)
        {
            NameId own = names.FromParts("T" + i);
            tc.AddDeclaration(ConstantKind.Axiom, own, [], type, null);
            ExprId domain = arena.Const(own, ReadOnlySpan<LevelId>.Empty);
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("d" + i), [],
                arena.Forall(names.FromParts("x"), domain, domain), arena.Lam(names.FromParts("x"), domain, arena.BVar(0)));
            totals.Add(tc.TraverseStepsThisDeclaration);
        }
        Assert.Equal(0, tc.RepeatedDeclarations);
        Assert.All(totals, t => Assert.InRange(t, 1, totals[0]));
        Assert.Single(totals.Skip(6).Distinct());
    }

    // The constructor types of a family enter by themselves, with the allowance of the family.
    // Each such check starts its own total too, whether or not it goes on with the session.
    [Theory]
    [InlineData(TypeChecker.NoLimit)]
    [InlineData(1_000_000)]
    public void Alike_constructor_types_report_alike_totals(long ceiling)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true, MaxTraverseStepsPerDeclaration = ceiling };
        var checker = new ValueChecker(tc, env, arena, levels);
        long fuel = 1_000_000;
        var totals = new List<long>();
        for (int i = 0; i < 12; i++)
        {
            NameId own = names.FromParts("T" + i);
            tc.AddDeclaration(ConstantKind.Axiom, own, [], arena.Sort(levels.Literal(1)), null);
            ExprId domain = arena.Const(own, ReadOnlySpan<LevelId>.Empty);
            long before = fuel;
            checker.CheckClosedTypes([arena.Forall(names.FromParts("x"), domain, domain)], null, [], order: 100 + i,
                builtinsMask: 0, checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous, ref fuel);
            totals.Add(checker.TraverseStepsThisDeclaration);
            Assert.InRange(before - fuel, 1, totals[^1]);
        }
        Assert.All(totals, t => Assert.InRange(t, 1, totals[0]));
        Assert.Single(totals.Skip(6).Distinct());
    }

    // The machine that reduces closed terms adds its steps to both numbers itself.
    // They must not count twice, with or without a ceiling.
    [Theory]
    [InlineData(TypeChecker.NoLimit)]
    [InlineData(1_000_000)]
    public void Steps_of_the_other_machine_count_once(long ceiling)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true, MaxTraverseStepsPerDeclaration = ceiling };
        NameId c = names.FromParts("c");
        tc.AddDeclaration(ConstantKind.Axiom, c, [], arena.Sort(levels.Literal(1)), null);
        var checker = new ValueChecker(tc, env, arena, levels);
        typeof(ValueChecker).GetField("_maxTraverseSteps", Hidden)!.SetValue(checker, ceiling);
        typeof(ValueChecker).GetProperty("_fuel", Hidden)!.SetValue(checker, TypeChecker.NoLimit);

        // What the machine itself reports for this term.
        ExprId term = arena.Const(c, ReadOnlySpan<LevelId>.Empty);
        long fuel = TypeChecker.NoLimit, burned = 0, traversed = 0, early = 0;
        Assert.True(tc.TryWhnfClosedIsConst(term, c, int.MaxValue, ref fuel, ref burned, ref traversed,
            long.MaxValue, ref early, false, out _, out _));
        Assert.True(burned > 0);

        MethodInfo call = typeof(ValueChecker).GetMethod("TryWhnfClosedIsConst", Hidden)!;
        uint value = checker.StoreForTesting.MkConstMono(c);
        for (int i = 1; i <= 3; i++)
        {
            long fuelBefore = checker.FuelBurned, totalBefore = checker.TraverseStepsThisDeclaration;
            object?[] args = [value, c, false];
            Assert.True((bool)call.Invoke(checker, args)!);
            Assert.True((bool)args[2]!);
            // Reading the value back into a term takes steps of this machine as well.
            long own = checker.FuelBurned - fuelBefore - burned;
            Assert.True(own > 0);
            Assert.Equal(own + traversed, checker.TraverseStepsThisDeclaration - totalBefore);
        }
    }

    // A type may only reduce to a sort. Every place that asks for one must still reduce it,
    // and must still refuse a term whose type reduces to anything else.
    [Theory]
    [InlineData("constant")]
    [InlineData("closed application")]
    [InlineData("open application")]
    [InlineData("open domain")]
    [InlineData("variable")]
    public void A_type_must_have_a_sort_after_reduction(string form)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), arena) { UseValueChecker = true };
        ExprId C(string name) => arena.Const(names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        ExprId Pi(ExprId domain, ExprId body) => arena.Forall(names.FromParts("x"), domain, body);
        void Axiom(string name, ExprId type) => tc.AddDeclaration(ConstantKind.Axiom, names.FromParts(name), [], type, null);
        ExprId prop = arena.Sort(LevelArena.Zero);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("T"), [], arena.Sort(levels.Literal(2)), arena.Sort(levels.Literal(1)));
        Axiom("A", C("T"));
        Axiom("a", C("A"));
        Axiom("P", prop);
        Axiom("F", Pi(prop, C("T")));
        Axiom("G", Pi(prop, C("A")));
        ExprId Type(bool good)
        {
            ExprId family = C(good ? "F" : "G"), open = arena.App(family, arena.BVar(0));
            return form switch
            {
                "constant" => C(good ? "A" : "a"),
                "closed application" => arena.App(family, C("P")),
                "open application" => Pi(prop, open),
                "open domain" => Pi(prop, Pi(open, C("P"))),
                _ => Pi(C(good ? "T" : "A"), arena.BVar(0)),
            };
        }
        Axiom("good", Type(good: true));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("same"), [], Type(good: true), C("good"));
        Assert.Contains("Expected a type", Assert.Throws<TypeCheckException>(
            () => Axiom("bad", Type(good: false))).Message, StringComparison.Ordinal);
        Assert.Contains("Expected a type", Assert.Throws<TypeCheckException>(
            () => tc.AddDeclaration(ConstantKind.Definition, names.FromParts("worse"), [], Type(good: false), C("a"))).Message,
            StringComparison.Ordinal);
    }
}
#endif
