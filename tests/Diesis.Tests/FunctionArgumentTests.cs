// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Functions given as arguments, and the code prepared for the types they are checked against.
/// A pattern is found by its term, a plan runs as soon as it is made, and a function that does
/// not fit is refused on every way it can be checked.
/// </summary>
public sealed class FunctionArgumentTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public;
    private delegate uint Evaluate(ExprId expr, uint env, uint sub);
    private delegate uint EvaluateOver(ExprId expr, ReadOnlySpan<uint> registers, uint sub, uint epoch);

    private static CheckerMember Field(string name)
        => new(name);
    private static object Get(object of, string name)
        => (of.GetType().GetField(name, Hidden) ?? throw new MissingFieldException(name)).GetValue(of)!;
    private static object? Run(ValueChecker checker, string method, params object?[] arguments)
    {
        try { return typeof(ValueChecker).GetMethod(method, Hidden)!.Invoke(checker, arguments); }
        catch (TargetInvocationException e) when (e.InnerException is not null) { throw e.InnerException; }
    }

    private static ValueChecker Checker(ExprArena arena)
        => new(new TypeChecker(new Env(), arena) { UseValueChecker = true }, new Env(), arena, arena.Levels);

    // ---- the memo of patterns ----------------------------------------------

    private static readonly NameTable Names = new();
    private static NameId N(string s) { lock (Names) return Names.FromParts(s); }

    // Domains of every form a pattern can hold or refuse. Another seed gives other terms.
    private static List<ExprId> Domains(ExprArena a, int seed, int count)
    {
        LevelId u = a.Levels.Param(N("u"));
        var random = new Random(seed);
        var pool = new List<ExprId>();
        for (uint i = 0; i < 8; i++) pool.Add(a.BVar(i));
        for (int i = 0; i < 8; i++) pool.Add(a.Const(N($"c{seed}_{i}"), i % 2 == 0 ? [u] : []));
        ExprId Any() => pool[random.Next(pool.Count)];
        var roots = new List<ExprId>();
        while (roots.Count < count)
        {
            ExprId e;
            int form = random.Next(12);
            if (form < 7)
            {
                e = pool[random.Next(16)];
                for (int i = 1 + random.Next(5); i > 0; i--) e = a.App(e, Any());
            }
            else if (form < 10) e = a.Forall(N("x"), Any(), Any());
            else if (form < 11) e = a.Lam(N("x"), Any(), Any());
            else e = a.Proj(N("S"), (uint)random.Next(3), Any());
            pool.Add(e);
            roots.Add(e);
        }
        return roots.Distinct().ToList();
    }

    private static int Pattern(ValueChecker checker, ExprId root) => (int)Run(checker, "PatternOf", root)!;

    // The tree of a pattern without the places its nodes have.
    private static string Text(ValueChecker checker, int at)
    {
        if (at < 0) return "refused";
        object node = ((Array)Get(checker, "_telePats")).GetValue(at)!;
        string kind = Get(node, "Kind").ToString()!;
        byte aux = (byte)Get(node, "Aux");
        uint a = (uint)Get(node, "A"), b = (uint)Get(node, "B"), c = (uint)Get(node, "C");
        string Children(uint first, int count) => "(" + string.Join(" ", Enumerable.Range((int)first, count).Select(i => Text(checker, i))) + ")";
        string own = $"{kind} {aux} {Get(node, "Extra")}";
        return kind switch
        {
            "AppConst" or "AppBVar" => $"{own} {a} {c} {Children(b, aux & 0x3F)}",
            "Arrow" => $"{own} {c} {Children(a, 1)} {Children(b, 1)}",
            "Proj" => $"{own} {a} {b} {Children(c, 1)}",
            _ => $"{own} {a} {b} {c}",
        };
    }

    // The pattern of a term from a checker that asks no memo.
    private static Func<ExprId, string> Fresh(ExprArena arena)
    {
        ValueChecker checker = Checker(arena);
        return root => Text(checker, (int)Run(checker, "TryCompilePatTree", root)!);
    }

    private static Dictionary<uint, int> Entries(ValueChecker checker)
        => ((Array)Field("_patternMemo").GetValue(checker)!).Cast<object>().Select(e => (Expr: (uint)Get(e, "Expr"), Plan: (int)Get(e, "Plan")))
            .Where(e => e.Plan != 0).ToDictionary(e => e.Expr, e => e.Plan);

    private static void Places(ValueChecker checker, int places)
    {
        FieldInfo memo = typeof(ValueChecker).GetField("_patternMemo", Hidden)!;
        memo.SetValue(checker, Array.CreateInstance(memo.FieldType.GetElementType()!, places));
    }

    // One place or four for some hundred terms: nearly each asks for the place of another one.
    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    [InlineData(1 << 13)]
    public void Each_term_finds_its_own_pattern(int places)
    {
        var arena = new ExprArena(new LevelArena());
        List<ExprId> roots = Domains(arena, 1, 200);
        arena.Mark();
        Dictionary<ExprId, string> expected = roots.ToDictionary(r => r, Fresh(arena));
        (int refused, int forms) = (expected.Values.Count(t => t == "refused"), expected.Values.Distinct().Count());
        Assert.True(refused > 5 && forms > 50, $"{refused}, {forms}");
        ValueChecker checker = Checker(arena);
        Places(checker, places);
        var random = new Random(places);
        for (int i = 0; i < 2000; i++)
        {
            ExprId root = roots[random.Next(roots.Count)];
            int pattern = Pattern(checker, root);
            Assert.Equal(expected[root], Text(checker, pattern));
            // Asked again, it is the same one and nothing is compiled, also where there is none.
            object nodes = Field("_telePatCount").GetValue(checker)!;
            Assert.True(Entries(checker).ContainsKey(root.Value));
            Assert.Equal(pattern, Pattern(checker, root));
            Assert.Equal(nodes, Field("_telePatCount").GetValue(checker));
            if (pattern < 0) Assert.Equal(-1, pattern);
        }
        // The first pattern has the number zero.
        ValueChecker first = Checker(arena);
        ExprId some = roots.First(r => expected[r] != "refused");
        Assert.Equal(0, Pattern(first, some));
        Assert.Equal(0, Pattern(first, some));
    }

    // Terms made after the open mark go at the next rollback, so nothing is kept for them.
    [Fact]
    public void A_term_of_the_scratch_space_leaves_nothing_in_the_memo()
    {
        var arena = new ExprArena(new LevelArena());
        List<ExprId> kept = Domains(arena, 1, 40);
        ExprArena.ArenaMark mark = arena.Mark();
        ValueChecker checker = Checker(arena);
        foreach (ExprId root in kept) Pattern(checker, root);
        Dictionary<uint, int> before = Entries(checker);
        Assert.True(before.Count > 30);
        for (int seed = 2; seed < 6; seed++)
        {
            List<ExprId> scratch = Domains(arena, seed, 40).Where(r => arena.IsScratch(r)).ToList();
            Assert.True(scratch.Count > 30);
            Func<ExprId, string> fresh = Fresh(arena);
            foreach (ExprId root in scratch.Concat(scratch)) Assert.Equal(fresh(root), Text(checker, Pattern(checker, root)));
            Assert.Equal(before.OrderBy(e => e.Key), Entries(checker).OrderBy(e => e.Key));
            arena.RollbackTo(mark);
        }
    }

    // A rollback behind the compiled terms: what it took is dropped, what stays is still found,
    // and a new term with an old number gets the pattern of its own.
    [Fact]
    public void A_rollback_takes_the_patterns_of_the_terms_it_takes()
    {
        var arena = new ExprArena(new LevelArena());
        List<ExprId> kept = Domains(arena, 1, 60);
        ExprArena.ArenaMark start = arena.Mark();
        List<ExprId> gone = Domains(arena, 2, 60);
        arena.Mark();
        ValueChecker checker = Checker(arena);
        Run(checker, "ResetPrograms");
        foreach (ExprId root in kept.Concat(gone)) Pattern(checker, root);
        Dictionary<uint, int> before = Entries(checker);
        HashSet<uint> old = [.. gone.Select(r => r.Value).Where(r => r >= Nth(start.Nodes).Value)];
        Assert.InRange(old.Count(before.ContainsKey), 20, 60);
        // The last patterns are the only code there is for their terms, and the reset must see that.
        Assert.True((uint)Field("_codeTop").GetValue(checker)! > before.Keys.Max());

        arena.RollbackTo(start);
        List<ExprId> now = Domains(arena, 3, 60);
        arena.Mark();
        Assert.InRange(now.Count(r => old.Contains(r.Value)), 10, 60);
        Run(checker, "ResetPrograms");
        Assert.Equal(before.Where(e => e.Key < Nth(start.Nodes).Value).OrderBy(e => e.Key), Entries(checker).OrderBy(e => e.Key));
        Func<ExprId, string> fresh = Fresh(arena);
        foreach (ExprId root in now.Concat(kept)) Assert.Equal(fresh(root), Text(checker, Pattern(checker, root)));

        // What stayed counts for the next rollback as well.
        uint top = Entries(checker).Keys.Max();
        Run(checker, "PruneCode", top);
        Assert.DoesNotContain(top, Entries(checker).Keys);
        Assert.Equal(Entries(checker).Keys.Max() + 1, (uint)Field("_codeTop").GetValue(checker)!);
    }

    // Between rounds a checker goes to another arena. The next session drops what it has for
    // the terms of another file, though they have the same numbers.
    [Fact]
    public void A_checker_that_goes_to_another_file_takes_no_pattern_along()
    {
        ExprArena one = new(new LevelArena()), two = new(new LevelArena());
        List<ExprId> old = Domains(one, 1, 80), now = Domains(two, 2, 80);
        one.Mark();
        two.Mark();
        ValueChecker checker = Checker(one);
        Run(checker, "ResetPrograms");
        foreach (ExprId root in old) Pattern(checker, root);
        checker.RebindForNextRound(new TypeChecker(new Env(), two) { UseValueChecker = true }, two, two.Levels);
        Run(checker, "ResetPrograms");
        Assert.Empty(Entries(checker));
        Func<ExprId, string> fresh = Fresh(two);
        foreach (ExprId root in now) Assert.Equal(fresh(root), Text(checker, Pattern(checker, root)));
    }

    [Fact]
    public void A_complete_reset_forgets_every_pattern()
    {
        var arena = new ExprArena(new LevelArena());
        List<ExprId> roots = Domains(arena, 1, 80);
        arena.Mark();
        ValueChecker checker = Checker(arena);
        foreach (ExprId root in roots) Pattern(checker, root);
        Field("_codeArena").SetValue(checker, null);
        Field("_telescopeCount").SetValue(checker, 1);
        Run(checker, "ResetPrograms");
        Assert.Equal(0, Field("_telePatCount").GetValue(checker));
        Assert.Empty(Entries(checker));
        Func<ExprId, string> fresh = Fresh(arena);
        foreach (ExprId root in Enumerable.Reverse(roots)) Assert.Equal(fresh(root), Text(checker, Pattern(checker, root)));
    }

    [Fact]
    public void The_checker_of_a_long_round_keeps_more_patterns()
    {
        ValueChecker checker = Checker(new ExprArena(new LevelArena()));
        int small = ((Array)Field("_patternMemo").GetValue(checker)!).Length;
        Run(checker, "MakeRoomForCode");
        int large = ((Array)Field("_patternMemo").GetValue(checker)!).Length;
        Assert.True(large > small && int.IsPow2(small) && int.IsPow2(large));
    }

    // ---- plans that run as soon as they are made -----------------------------

    // At each visit, before the plan, at the one that makes it and after it, the value is the
    // written application over the bindings, and it is kept for the same environment.
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void A_term_has_its_value_at_every_visit(bool substituted, bool limited)
    {
        var arena = new ExprArena(new LevelArena());
        LevelArena levels = arena.Levels;
        LevelId u = levels.Param(N("u")), one = levels.Literal(1);
        ExprId head = arena.Const(N("f"), substituted ? [u] : []);
        ExprId term = arena.App(arena.App(head, arena.BVar(1)), arena.App(arena.App(arena.Const(N("g"), []), arena.BVar(0)), arena.BVar(1)));
        arena.Mark();
        ValueChecker checker = Checker(arena);
        ValueStore store = checker.StoreForTesting;
        Field("_burnLimit").SetValue(checker, long.MaxValue);
        if (limited) Field("_maxTraverseSteps").SetValue(checker, 1L << 40);
        var eval = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])!.CreateDelegate<Evaluate>(checker);
        uint sub = substituted ? store.InternSub([N("u")], store.InternLevelList([one])) : ValueStore.EmptySub;
        uint f = eval(head, ValueStore.EmptyEnv, sub), g = store.MkConstMono(N("g"));
        if (substituted) Assert.NotEqual(eval(head, ValueStore.EmptyEnv, ValueStore.EmptySub), f);
        var plans = (Array)Field("_envPlans").GetValue(checker)!;
        int State() => (int)Get(plans.GetValue((int)(term.Value & (uint)(plans.Length - 1)))!, "State");
        int made = 0;
        for (uint visit = 1; visit <= 30; visit++)
        {
            uint x = store.MkNatSmall(visit), y = store.MkNatSmall(1000 + visit * visit);
            uint env = store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, x), y);
            uint expected = store.MkApp2(f, x, store.MkApp2(g, y, x));
            Assert.Equal(expected, eval(term, env, sub));
            if (made == 0 && State() > 0) made = (int)visit;
            for (int again = 0; again < 2; again++)
            {
                object steps = Field("_traverseSteps").GetValue(checker)!;
                Assert.Equal(expected, eval(term, env, sub));
                Assert.InRange((long)Field("_traverseSteps").GetValue(checker)! - (long)steps, 0, 2);
            }
        }
        Assert.InRange(made, 2, 29);
    }

    // A term with a function or a lambda-bound head has no plan. Its visits go on as before,
    // also when another term owns the first plan there is.
    [Fact]
    public void A_term_without_a_plan_has_its_value_at_every_visit()
    {
        var arena = new ExprArena(new LevelArena());
        ExprId C(string s) => arena.Const(N(s), []);
        ExprId other = arena.App(C("other"), arena.BVar(0)), headed = arena.App(arena.App(arena.BVar(1), arena.BVar(0)), C("k"));
        arena.Mark();
        ValueChecker checker = Checker(arena);
        ValueStore store = checker.StoreForTesting;
        Field("_burnLimit").SetValue(checker, long.MaxValue);
        var eval = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])!.CreateDelegate<Evaluate>(checker);
        uint Value(string s) => store.MkConstMono(N(s));
        for (uint visit = 1; visit <= 30; visit++)
        {
            uint x = store.MkNatSmall(visit), env = store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, Value("h")), x);
            Assert.Equal(store.MkApp1(Value("other"), x), eval(other, env, ValueStore.EmptySub));
        }
        Assert.NotEqual(0, Field("_telePlanCount").GetValue(checker));
        for (uint visit = 1; visit <= 30; visit++)
        {
            uint x = store.MkNatSmall(visit), env = store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, Value("h")), x);
            Assert.Equal(store.MkApp2(Value("h"), x, Value("k")), eval(headed, env, ValueStore.EmptySub));
        }
    }

    // The visit that makes the plan runs it: it takes as many steps as the later ones do.
    [Fact]
    public void The_visit_that_makes_a_plan_runs_it()
    {
        var arena = new ExprArena(new LevelArena());
        ExprId term = arena.App(arena.Const(N("f"), []), arena.App(arena.Const(N("g"), []), arena.App(arena.Const(N("h"), []), arena.BVar(0))));
        arena.Mark();
        ValueChecker checker = Checker(arena);
        ValueStore store = checker.StoreForTesting;
        Field("_burnLimit").SetValue(checker, long.MaxValue);
        var eval = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])!.CreateDelegate<Evaluate>(checker);
        var plans = (Array)Field("_envPlans").GetValue(checker)!;
        var steps = new List<(bool Made, long Steps)>();
        for (uint visit = 1; visit <= 30; visit++)
        {
            uint env = store.EnvPush(ValueStore.EmptyEnv, store.MkNatSmall(visit));
            long before = (long)Field("_traverseSteps").GetValue(checker)!;
            eval(term, env, ValueStore.EmptySub);
            steps.Add(((int)Get(plans.GetValue((int)(term.Value & (uint)(plans.Length - 1)))!, "State") > 0, (long)Field("_traverseSteps").GetValue(checker)! - before));
        }
        Assert.Single(steps.Where(s => s.Made).Select(s => s.Steps).Distinct());
        Assert.NotEqual(steps[1].Steps, steps[^1].Steps);
    }

    // The same for a term over registers.
    [Fact]
    public void A_term_over_registers_has_its_value_at_every_visit()
    {
        var arena = new ExprArena(new LevelArena());
        ExprId inner = arena.App(arena.App(arena.Const(N("g"), []), arena.BVar(0)), arena.BVar(2));
        ExprId term = arena.App(arena.App(arena.Const(N("f"), []), inner), arena.App(arena.Const(N("h"), []), inner));
        arena.Mark();
        ValueChecker checker = Checker(arena);
        ValueStore store = checker.StoreForTesting;
        Field("_burnLimit").SetValue(checker, long.MaxValue);
        var eval = typeof(ValueChecker).GetMethod("EvalRev", Hidden)!.CreateDelegate<EvaluateOver>(checker);
        MethodInfo epoch = typeof(ValueChecker).GetMethod("NextRevEpoch", Hidden)!;
        uint C(string s) => store.MkConstMono(N(s));
        for (uint visit = 1; visit <= 12; visit++)
        {
            uint[] registers = [store.MkNatSmall(visit), store.MkNatSmall(100 + visit), store.MkNatSmall(200 + visit)];
            uint part = store.MkApp2(C("g"), registers[2], registers[0]);
            Assert.Equal(store.MkApp2(C("f"), part, store.MkApp1(C("h"), part)), eval(term, registers, ValueStore.EmptySub, (uint)epoch.Invoke(checker, null)!));
        }
    }

    // A body that applies one function several times, to arguments that are equal once they are
    // reduced, and so on down. A run of a plan leaves nothing behind, so a call of such a body
    // must take the way that remembers its terms.
    [Theory]
    [InlineData(2, 1)]
    [InlineData(3, 1)]
    [InlineData(9, 1)]
    [InlineData(3, 2)]
    [InlineData(9, 2)]
    public void Equal_calls_in_a_body_are_evaluated_once(int copies, int arity)
    {
        long Steps(int depth, int before)
        {
            var arena = new ExprArena(new LevelArena());
            var tc = new TypeChecker(new Env(), arena) { UseValueChecker = true };
            ExprId prop = arena.Sort(LevelArena.Zero), joined = prop;
            for (int i = 0; i < copies; i++) joined = arena.Forall(N("x"), prop, joined);
            tc.AddDeclaration(ConstantKind.Axiom, N("B"), [], joined, null);
            tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], prop, null);
            foreach (string name in new[] { "R", "S" }) tc.AddDeclaration(ConstantKind.Axiom, N(name), [], prop, null);
            tc.AddDeclaration(ConstantKind.Axiom, N("Q"), [], arena.Forall(N("x"), prop, prop), null);
            ExprId p = arena.Const(N("P"), []), x = arena.BVar(0), id = arena.Lam(N("x"), prop, x), second = arena.Lam(N("y"), prop, id);
            ExprId Pad(ExprId body) { for (int i = 1; i < arity; i++) body = arena.Lam(N("x"), prop, body); return body; }
            ExprId Apply(ExprId head, ExprId last) { for (int i = 1; i < arity; i++) head = arena.App(head, p); return arena.App(head, last); }
            ExprId function = Pad(id);
            for (int i = 0; i < depth; i++)
            {
                ExprId body = arena.Const(N("B"), []), argument = x;
                for (int k = 0; k < copies; k++)
                {
                    body = arena.App(body, Apply(function, argument));
                    // Two arguments at once, so that only the calls of the function have one.
                    argument = arena.App(arena.App(second, p), argument);
                }
                function = Pad(arena.Lam(N("x"), prop, body));
            }
            ExprId Joined(ExprId part, ExprId last)
            {
                ExprId result = arena.Const(N("B"), []);
                for (int k = 0; k < copies; k++) result = arena.App(result, k == copies - 1 ? last : part);
                return result;
            }
            long steps = 0;
            void Compare(ExprId argument)
            {
                ExprId expected = argument, wrong = arena.Const(N("R"), []);
                for (int i = 0; i < depth; i++) (expected, wrong) = (Joined(expected, expected), Joined(expected, wrong));
                Assert.True(tc.IsDefEq(Apply(function, argument), expected));
                steps += tc.TraverseStepsThisDeclaration;
                Assert.False(tc.IsDefEq(Apply(function, argument), wrong));
                steps += tc.TraverseStepsThisDeclaration;
            }
            ExprId Nested(int n) => n == 0 ? arena.Const(N("S"), []) : arena.App(arena.Const(N("Q"), []), Nested(n - 1));
            // Calls with other arguments bring each body closer to a plan, or past it.
            for (int i = 0; i < before; i++) Compare(Nested(i));
            Compare(p);
            return steps;
        }
        foreach (int before in new[] { 0, 1, 2, 5 })
        {
            long four = Steps(4, before), twelve = Steps(12, before);
            Assert.True(twelve < 6 * four + 200, $"{before}: {four}, {twelve}");
        }
    }

    // ---- functions that fit and functions that do not ---------------------------

    private sealed class World
    {
        private readonly NameTable _names = new();
        private int _made;
        public ExprArena A { get; } = new(new LevelArena());
        public TypeChecker Tc { get; }
        public ExprId T { get; }
        public ExprId Type => A.Sort(A.Levels.Literal(1));

        public World()
        {
            Tc = new TypeChecker(new Env(), A) { UseValueChecker = true };
            T = Axiom("T", Type);
            Axiom("U", Type);
            Axiom("a", T);
            Axiom("c", C("U"));
            Axiom("P", Pi(T, Type));
            Axiom("f", Pi(T, Pi(T, T)));
            // One of each kind of domain: a variable, a definition that computes, an arrow of variables,
            // a written arrow, and a motive below two binders.
            Axiom("byName", Pi(Type, Pi(V(0), T)));
            Axiom("byFirst", Pi(Type, Pi(Type, Pi(V(1), T))));
            Define("Fn", Pi(T, Type), Lam(T, Pi(T, T)));
            Axiom("byCall", Pi(T, Pi(App(C("Fn"), V(0)), T)));
            Axiom("byArrow", Pi(Type, Pi(Type, Pi(Pi(V(1), V(1)), T))));
            Axiom("byPattern", Pi(T, Pi(Pi(T, App(C("P"), V(1))), T)));
            Axiom("byMotive", Pi(Pi(T, Type), Pi(Pi(T, Pi(T, App(V(2), App(C("f"), V(1), V(0))))), T)));
            Axiom("byMotives", Pi(Pi(T, Pi(T, Type)), Pi(Pi(T, Pi(T, App(V(2), V(1), V(0)))), T)));
            Axiom("p", Pi(T, App(C("P"), V(0))));
            Define("Later", Type, T);
            LevelId u = A.Levels.Param(N("u"));
            ExprId any = Pi(T, A.Sort(A.Levels.Succ(u)));
            Tc.AddDeclaration(ConstantKind.Axiom, N("byLevel"), [N("u")], Pi(any, Pi(Pi(T, Pi(T, App(V(2), V(0)))), T)), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("byKind"), [N("u")], Pi(Pi(A.Sort(A.Levels.Succ(u)), Type), Pi(Pi(T, Pi(T, App(V(2), A.Sort(u)))), T)), null);
            Axiom("kind", Pi(Type, Type));
            Axiom("prop", App(C("kind"), A.Sort(LevelArena.Zero)));
        }

        public NameId N(string s) => _names.FromParts(s);
        public ExprId C(string s) => A.Const(N(s), []);
        public ExprId V(int i) => A.BVar((uint)i);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }

        public ExprId Axiom(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        public void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        // The call below a variable of type T, which its parts may name.
        public void Check(ExprId call) => Define("t" + _made++, Pi(T, T), Lam(T, call));
    }

    private static readonly Dictionary<string, Func<World, (ExprId[] Good, ExprId[] Bad)>> Ways = new()
    {
        ["byName"] = w =>
        {
            ExprId Call(ExprId type, ExprId function) => w.App(w.C("byName"), type, function);
            ExprId arrow = w.Pi(w.T, w.T), body = w.App(w.C("f"), w.V(0), w.V(1));
            return ([Call(arrow, w.Lam(w.T, body)), Call(w.Pi(w.T, arrow), w.Lam(w.T, w.Lam(w.T, w.App(w.C("f"), w.V(2), w.V(0)))))],
                [Call(arrow, w.Lam(w.T, w.C("c"))), Call(arrow, w.Lam(w.C("U"), w.C("a"))), Call(w.Pi(w.T, w.C("U")), w.Lam(w.T, body)),
                 Call(arrow, w.Lam(w.T, w.App(w.C("f"), w.V(0), w.C("c")))), Call(arrow, w.Lam(w.T, w.Lam(w.T, body))), Call(w.T, w.Lam(w.T, body))]);
        },
        ["byFirst"] = w =>
        {
            ExprId t = w.Pi(w.T, w.T), u = w.Pi(w.T, w.C("U")), toT = w.Lam(w.T, w.V(0)), toU = w.Lam(w.T, w.C("c"));
            ExprId Call(ExprId first, ExprId second, ExprId function) => w.App(w.C("byFirst"), first, second, function);
            return ([Call(t, u, toT), Call(u, t, toU)], [Call(t, u, toU), Call(u, t, toT)]);
        },
        ["byCall"] = w =>
        {
            ExprId Call(ExprId function) => w.App(w.C("byCall"), w.V(0), function);
            return ([Call(w.Lam(w.T, w.App(w.C("f"), w.V(0), w.V(1)))), Call(w.Lam(w.T, w.V(1)))],
                [Call(w.Lam(w.T, w.C("c"))), Call(w.Lam(w.C("U"), w.V(1))), Call(w.Lam(w.T, w.App(w.C("f"), w.V(0)))),
                 Call(w.Lam(w.T, w.App(w.C("f"), w.V(0), w.C("U"))))]);
        },
        ["byArrow"] = w =>
        {
            ExprId Call(ExprId d, ExprId r, ExprId function) => w.App(w.C("byArrow"), d, r, function);
            ExprId u = w.C("U");
            return ([Call(w.T, w.T, w.Lam(w.T, w.App(w.C("f"), w.V(0), w.V(1)))), Call(u, w.T, w.Lam(u, w.V(1)))],
                [Call(w.T, u, w.Lam(w.T, w.V(1))), Call(u, w.T, w.Lam(w.T, w.V(1))), Call(u, w.T, w.Lam(u, w.V(0))),
                 Call(w.T, w.T, w.Lam(w.T, w.App(w.C("f"), w.V(0), w.C("c"))))]);
        },
        ["byPattern"] = w =>
        {
            ExprId Call(ExprId function) => w.App(w.C("byPattern"), w.V(0), function);
            return ([Call(w.Lam(w.T, w.App(w.C("p"), w.V(1))))],
                [Call(w.Lam(w.T, w.App(w.C("p"), w.V(0)))), Call(w.Lam(w.C("U"), w.App(w.C("p"), w.V(1)))), Call(w.Lam(w.T, w.V(1)))]);
        },
        ["byMotive"] = w =>
        {
            ExprId Call(ExprId motive, ExprId function) => w.App(w.C("byMotive"), motive, function);
            ExprId Two(ExprId body) => w.Lam(w.T, w.Lam(w.T, body));
            ExprId plain = w.Lam(w.T, w.App(w.C("P"), w.V(0))), constant = w.Lam(w.T, w.T), outer = w.Lam(w.T, w.App(w.C("P"), w.V(1)));
            ExprId right = w.App(w.C("p"), w.App(w.C("f"), w.V(1), w.V(0)));
            return ([Call(plain, Two(right)), Call(w.C("P"), Two(right)), Call(constant, Two(w.V(2))), Call(outer, Two(w.App(w.C("p"), w.V(2))))],
                [Call(plain, Two(w.App(w.C("p"), w.App(w.C("f"), w.V(0), w.V(1))))), Call(plain, Two(w.App(w.C("p"), w.V(0)))), Call(plain, Two(w.V(0))),
                 Call(w.C("P"), Two(w.App(w.C("p"), w.V(1)))), Call(constant, Two(right)), Call(constant, Two(w.C("c"))),
                 Call(outer, Two(right)), Call(outer, Two(w.App(w.C("p"), w.V(1)))), Call(plain, w.Lam(w.T, w.Lam(w.C("U"), right))),
                 Call(plain, Two(w.App(w.C("p"), w.App(w.C("f"), w.V(1), w.C("c")))))]);
        },
        // The type of the body is a definition away, or names the level of the constant.
        ["byLevel"] = w =>
        {
            ExprId Two(ExprId body) => w.Lam(w.T, w.Lam(w.T, body));
            ExprId Call(ExprId motive, ExprId function) => w.App(w.A.Const(w.N("byLevel"), [LevelArena.Zero]), motive, function);
            ExprId Kind(ExprId function) => w.App(w.A.Const(w.N("byKind"), [LevelArena.Zero]), w.Lam(w.Type, w.App(w.C("kind"), w.V(0))), function);
            return ([Call(w.Lam(w.T, w.C("Later")), Two(w.V(0))), Kind(Two(w.C("prop")))],
                [Call(w.Lam(w.T, w.C("Later")), Two(w.C("c"))), Kind(Two(w.V(0)))]);
        },
        ["byMotives"] = w =>
        {
            ExprId Call(ExprId motive, ExprId function) => w.App(w.C("byMotives"), motive, function);
            ExprId Two(ExprId body) => w.Lam(w.T, w.Lam(w.T, body));
            ExprId first = Two(w.App(w.C("P"), w.V(1))), second = Two(w.App(w.C("P"), w.V(0)));
            return ([Call(first, Two(w.App(w.C("p"), w.V(1)))), Call(second, Two(w.App(w.C("p"), w.V(0))))],
                [Call(first, Two(w.App(w.C("p"), w.V(0)))), Call(second, Two(w.App(w.C("p"), w.V(1)))), Call(first, Two(w.V(1)))]);
        },
    };

    public static TheoryData<string> WayNames => [.. Ways.Keys];

    // Each alone first, and then all through one checker, where the good ones have prepared
    // and remembered whatever the bad ones could find.
    [Theory]
    [MemberData(nameof(WayNames))]
    public void A_function_that_does_not_fit_is_refused(string way)
    {
        (int good, int bad) = Ways[way](new World()) is var (g, b) ? (g.Length, b.Length) : default;
        for (int i = 0; i < good; i++)
        {
            var w = new World();
            w.Check(Ways[way](w).Good[i]);
        }
        for (int i = 0; i < bad; i++)
        {
            var w = new World();
            ExprId call = Ways[way](w).Bad[i];
            Assert.Throws<TypeCheckException>(() => w.Check(call));
        }
        var one = new World();
        for (int turn = 0; turn < 12; turn++)
        {
            foreach (ExprId call in Ways[way](one).Good) one.Check(call);
            foreach (ExprId call in Ways[way](one).Bad) Assert.Throws<TypeCheckException>(() => one.Check(call));
        }
    }

    // A function whose body names one function twice, and so on down. The applications inside keep
    // their judgments, so the work grows with the terms and not with the paths through them.
    [Theory]
    [InlineData("byName")]
    [InlineData("byCall")]
    [InlineData("byArrow")]
    public void Functions_inside_functions_are_not_checked_once_for_every_path(string way)
    {
        long Steps(int depth)
        {
            var w = new World();
            ExprId Use(ExprId function) => way switch
            {
                "byName" => w.App(w.C("byName"), w.Pi(w.T, w.T), function),
                "byCall" => w.App(w.C("byCall"), w.C("a"), function),
                _ => w.App(w.C("byArrow"), w.T, w.T, function),
            };
            // Beside each other, and once below a binder more.
            ExprId term = w.V(0);
            for (int i = 0; i < depth; i++)
            {
                ExprId function = w.Lam(w.T, term), deeper = w.Lam(w.T, Use(function));
                term = w.App(w.C("f"), w.V(0), w.App(w.C("f"), Use(function), w.App(w.C("f"), Use(function), Use(deeper))));
            }
            w.Check(term);
            ValueChecker checker = w.Tc.ValueCheckerForTesting!;
            return (long)Field("_fuelBurned").GetValue(checker)! + (long)Field("_traverseSteps").GetValue(checker)!;
        }
        long eight = Steps(8), sixteen = Steps(16);
        Assert.True(eight > 100);
        Assert.True(sixteen < 10 * eight, $"{eight}, {sixteen}");
    }
}
