// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;
using World = Diesis.Tests.ApplicationFrameTests.World;

namespace Diesis.Tests;

/// <summary>
/// The type of an application is computed by a compiled plan. It finds the arguments where the check
/// left them and puts what it computes behind the last of them, if there is room and nothing there is
/// needed any more. Every answer here is compared with the reference checker.
/// </summary>
public sealed class PlansInFrameTests
{
    // A type or a term over the variables of a telescope. It is written out twice: under the
    // binders, and with the arguments in place of the variables.
    private sealed record Tree(string Kind, int Index, Tree[] Parts);

    private static Tree Node(string kind, params Tree[] parts) => new(kind, 0, parts);
    private static Tree Leaf(string kind, int index) => new(kind, index, []);

    private sealed class Writer(World w)
    {
        // The leaf with this number is written as another one.
        public int WrongAt { get; init; } = -1;
        private int _leaves;

        public ExprId Write(Tree t, int depth, Func<int, int, ExprId> variable)
        {
            ExprId a = w.C("A"), prop = w.Sort(LevelArena.Zero);
            ExprId W(Tree part, int under = 0) => Write(part, depth + under, variable);
            ExprId[] Parts() => [.. t.Parts.Select(p => W(p))];
            switch (t.Kind)
            {
                case "variable": return _leaves++ == WrongAt ? w.C("wrong") : variable(t.Index, depth);
                case "bound": return _leaves++ == WrongAt ? w.C("wrong") : w.V(depth - 1 - t.Index);
                case "apply": return w.App(variable(t.Index, depth), Parts());
                case "each": return w.Pi(a, W(t.Parts[0], 1));
                case "if": return w.Pi(W(t.Parts[0]), W(t.Parts[1], 1));
                case "some": return w.App(w.C("some"), w.Lam(a, W(t.Parts[0], 1)));
                case "map": return w.App(w.C("map"), w.Lam(a, W(t.Parts[0], 1)), W(t.Parts[1]));
                case "let": return w.Arena.Let(w.N("z"), a, W(t.Parts[0]), W(t.Parts[1], 1));
                // The body is the outer of two bound types, so not the last thing computed.
                case "first": return w.Arena.Let(w.N("z"), prop, W(t.Parts[0]), w.Arena.Let(w.N("z"), prop, W(t.Parts[1], 1), w.V(1)));
                case "k" or "R": return w.App(w.C(t.Kind, w.P(t.Index == 0 ? "u" : "v")), Parts());
                default: return w.App(w.C(t.Kind), Parts());
            }
        }
    }

    private static void Declare(World w)
    {
        ExprId a = w.C("A"), prop = w.Sort(LevelArena.Zero);
        ExprId Fun(int count, ExprId result) => count == 0 ? result : w.Pi(a, Fun(count - 1, result));
        w.Axiom("A", w.Sort(w.Levels.Literal(1)));
        foreach (string name in new[] { "a", "wrong" }) w.Axiom(name, a);
        w.Axiom("s", Fun(1, a));
        w.Axiom("add", Fun(2, a));
        w.Axiom("six", Fun(6, a));
        w.Axiom("k", Fun(1, a), "u");
        w.Axiom("map", w.Pi(Fun(1, a), Fun(1, a)));
        w.Axiom("P", Fun(1, prop));
        w.Axiom("Q", Fun(2, prop));
        w.Axiom("R", Fun(2, prop), "u");
        w.Axiom("P5", Fun(5, prop));
        w.Axiom("P7", Fun(7, prop));
        w.Axiom("P10", Fun(10, prop));
        w.Axiom("some", w.Pi(Fun(1, prop), prop));
    }

    // Telescopes with terms, functions and predicates as arguments, and results of every form a plan has.
    [Theory]
    [InlineData(false, 1)]
    [InlineData(false, 2)]
    [InlineData(true, 3)]
    [InlineData(true, 4)]
    [InlineData(true, 5)]
    [InlineData(true, 6)]
    public void Random_result_types_get_the_answer_of_the_reference(bool loaded, int seed)
    {
        var w = new World(loaded);
        var random = new Random(seed);
        ExprId a = w.C("A"), prop = w.Sort(LevelArena.Zero), unary = w.Pi(a, a), predicate = w.Pi(a, prop), relation = w.Pi(a, predicate);
        // Under (x y : A) (p : A -> Prop) (r : A -> A -> Prop) (g : A -> A).
        ExprId Argument(char kind, int depth, int form)
        {
            ExprId x = w.V(4 + depth), y = w.V(3 + depth);
            return (kind, form) switch
            {
                ('t', 0) => x, ('t', 1) => y, ('t', 2) => w.App(w.C("add"), x, y), ('t', _) => w.App(w.C("s"), w.C("a")),
                ('g', 0) => w.V(depth), ('g', 1) => w.C("s"), ('g', 2) => w.App(w.C("add"), y), ('g', _) => w.Lam(a, w.App(w.C("add"), w.V(0), w.V(5 + depth))),
                ('p', 0) => w.V(2 + depth), ('p', 1) => w.C("P"), ('p', 2) => w.App(w.C("Q"), x), ('p', _) => w.Lam(a, w.App(w.C("Q"), w.V(4 + depth), w.V(0))),
                (_, 0) => w.V(1 + depth), (_, 1) => w.C("Q"), (_, 2) => w.Lam(a, w.App(w.C("Q"), w.V(0))), _ => w.Lam(a, w.Lam(a, w.App(w.C("Q"), w.V(0), w.V(1)))),
            };
        }
        var cases = new List<(ExprId Type, ExprId Goal, ExprId Value)>();
        for (int n = 0; n < 160; n++)
        {
            string kinds = "t" + string.Concat(Enumerable.Range(0, random.Next(n % 4 == 0 ? 20 : 7)).Select(_ => "ttttgpr"[random.Next(7)]));
            int[] forms = [.. kinds.Select(_ => random.Next(4))];
            int Pick(char kind) => Enumerable.Range(0, kinds.Length).Where(i => kinds[i] == kind).OrderBy(_ => random.Next()).Cast<int?>().FirstOrDefault() ?? -1;
            Tree Term(int depth, int bound)
            {
                if (depth == 0 || random.Next(6) == 0)
                    return bound > 0 && random.Next(3) == 0 ? Leaf("bound", random.Next(bound)) : random.Next(8) == 0 ? Node("a") : Leaf("variable", Pick('t'));
                Tree T() => Term(random.Next(depth), bound);
                switch (random.Next(8))
                {
                    case 0: return Node("s", T());
                    case 1 or 2: return Node("add", T(), T());
                    case 3: return Node("six", T(), T(), T(), T(), T(), T());
                    case 4: return new("k", random.Next(2), [T()]);
                    case 5 when bound < 3: return Node("map", Term(random.Next(depth), bound + 1), T());
                    default: return Pick('g') is var g and >= 0 ? new("apply", g, [T()]) : Node("add", T(), T());
                }
            }
            Tree Type(int depth, int bound)
            {
                Tree T() => Term(depth, bound);
                switch (random.Next(depth == 0 ? 8 : 13))
                {
                    case 0: return Node("P", T());
                    case 1: return new("R", random.Next(2), [T(), T()]);
                    case 2: return Node("P5", T(), T(), T(), T(), T());
                    case 3: return Node("P7", T(), T(), T(), T(), T(), T(), T());
                    case 4: return Node("P10", T(), T(), T(), T(), T(), T(), T(), T(), T(), T());
                    case 5 when Pick('p') is var p and >= 0: return new("apply", p, [T()]);
                    case 6 when Pick('r') is var r and >= 0: return new("apply", r, [T(), T()]);
                    case 8 when bound < 3: return Node("each", Type(depth - 1, bound + 1));
                    case 9: return Node("if", Type(depth - 1, bound), Type(0, bound) is var t && bound == 0 ? Shift(t) : Node("P", Node("a")));
                    case 10 when bound < 3: return Node("some", Type(depth - 1, bound + 1));
                    case 11 when bound < 3: return Node("let", T(), Type(depth - 1, bound + 1));
                    case 12 when bound == 0: return Node("first", Type(depth - 1, 0), Shift(Type(depth - 1, 0)));
                    default: return Node("Q", T(), T());
                }
            }
            // One more binder outside of what was made without any.
            static Tree Shift(Tree t) => new(t.Kind, t.Kind == "bound" ? t.Index + 1 : t.Index, [.. t.Parts.Select(Shift)]);
            Tree result = Type(n % 4, 0);
            ExprId type = new Writer(w).Write(result, 0, (i, depth) => w.V(kinds.Length - 1 - i + depth));
            foreach (char kind in kinds.Reverse())
                type = w.Pi(kind switch { 't' => a, 'g' => unary, 'p' => predicate, _ => relation }, type);
            ExprId value = w.App(w.C("h" + n, w.P("u"), w.P("v")), [.. kinds.Select((kind, i) => Argument(kind, 0, forms[i]))]);
            ExprId Context(ExprId body, bool lambda)
            {
                foreach (ExprId t in new[] { unary, relation, predicate, a, a }) body = lambda ? w.Lam(t, body) : w.Pi(t, body);
                return body;
            }
            foreach (int wrong in new[] { -1, random.Next(3), random.Next(12) })
                cases.Add((type, Context(new Writer(w) { WrongAt = wrong }.Write(result, 0, (i, depth) => Argument(kinds[i], depth, forms[i])), false), Context(value, true)));
        }
        w.EndLoad([.. cases.SelectMany(c => new[] { c.Type, c.Goal, c.Value })]);
        Declare(w);
        for (int i = 0; i < cases.Count; i += 3) w.Axiom("h" + i / 3, cases[i].Type, "u", "v");
        int accepted = 0;
        foreach (var (_, goal, value) in cases)
            if (w.Accepts(goal, value, "u", "v")) accepted++;
        Assert.InRange(accepted, 160, 380);
    }

    // Arguments and temporaries share 32 registers. One more, and the plan has a buffer of its own.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Plans_that_just_fit_and_just_do_not(bool loaded)
    {
        var w = new World(loaded);
        ExprId a = w.C("A");
        var cases = new List<(string Name, ExprId Type, ExprId Goal, ExprId Value, bool Good)>();
        foreach (int arity in new[] { 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 16, 17, 31, 32 })
            foreach (int registers in new[] { 31, 32, 33, 34 })
            {
                // Q (add x1 (add x2 ... )) xn, with each variable in it.
                int operations = registers - arity;
                if (operations is < 1 or > 28) continue;
                ExprId Result(Func<int, ExprId> x)
                {
                    ExprId t = x(0);
                    for (int i = 1; i < operations; i++) t = w.App(w.C("add"), x(i % arity), t);
                    return w.App(w.C("Q"), t, x(arity - 1));
                }
                ExprId type = Result(i => w.V(arity - 1 - i));
                for (int i = 0; i < arity; i++) type = w.Pi(a, type);
                ExprId Argument(int i) => w.V(i % 3 == 0 ? 0 : i % 3);
                string name = $"h{arity}x{registers}";
                ExprId value = w.App(w.C(name), [.. Enumerable.Range(0, arity).Select(Argument)]);
                foreach (int wrong in new[] { -1, 0, arity - 1 })
                    cases.Add((name, type, w.Pi(a, w.Pi(a, w.Pi(a, Result(i => i == wrong ? w.C("wrong") : Argument(i))))), w.Lam(a, w.Lam(a, w.Lam(a, value))), wrong < 0));
            }
        w.EndLoad([.. cases.SelectMany(c => new[] { c.Type, c.Goal, c.Value })]);
        Declare(w);
        foreach (var c in cases.DistinctBy(c => c.Name)) w.Axiom(c.Name, c.Type);
        foreach (var (name, _, goal, value, good) in cases)
            Assert.True(good == w.Accepts(goal, value), name);
    }

    // The result is a function only after a definition is unfolded, so more arguments follow. They
    // lie where a plan would put its temporaries.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Arguments_after_the_telescope_are_still_there(bool loaded)
    {
        var w = new World(loaded);
        LevelId one = w.Levels.Literal(1);
        ExprId a = w.C("A"), b = w.C("B"), type = w.Sort(one);
        // F _ := A -> B -> B -> A -> A, h : (x y : A) -> F (add x (add y (add x y)))
        ExprId body = w.Lam(a, w.Pi(a, w.Pi(b, w.Pi(b, w.Pi(a, a)))));
        ExprId Add(ExprId l, ExprId r) => w.App(w.C("add"), l, r);
        ExprId hType = w.Pi(a, w.Pi(a, w.App(w.C("F"), Add(w.V(1), Add(w.V(0), Add(w.V(1), w.V(0)))))));
        ExprId goal = w.Pi(a, w.Pi(b, a)), short3 = w.Pi(a, w.Pi(b, w.Pi(a, a)));
        var cases = new List<(ExprId Goal, ExprId Value, bool Good)>();
        for (int form = 0; form < 32; form++)
        {
            // Bit i says that argument i has the type A.
            ExprId value = w.App(w.C("h"), w.V(1), w.V(1), form % 2 != 0 ? w.V(1) : w.V(0), (form & 2) != 0 ? w.V(1) : w.V(0),
                (form & 4) != 0 ? w.V(1) : w.V(0), (form & 8) != 0 ? w.V(1) : w.V(0));
            if ((form & 16) != 0) cases.Add((goal, w.Lam(a, w.Lam(b, value)), (form & 15) == 9));
            else cases.Add((goal, w.Lam(a, w.Lam(b, w.App(w.C("add"), value, w.V(1)))), (form & 15) == 9));
        }
        cases.Add((short3, w.Lam(a, w.Lam(b, w.App(w.C("h"), w.V(1), w.V(1), w.V(1), w.V(0), w.V(0)))), true));
        cases.Add((short3, w.Lam(a, w.Lam(b, w.App(w.C("h"), w.V(1), w.V(1), w.V(1), w.V(0), w.V(1)))), false));
        ExprId addType = w.Pi(a, w.Pi(a, a)), fType = w.Pi(a, type);
        w.EndLoad([.. cases.Select(c => c.Value)]);
        w.Axiom("A", type);
        w.Axiom("B", type);
        w.Axiom("add", addType);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("F"), [], fType, body);
        w.Axiom("h", hType);
        for (int round = 0; round < 3; round++)
            foreach (var (expected, value, good) in cases)
                Assert.Equal(good, w.Accepts(expected, value));
    }

    // The result is one of the arguments, or a sort whose level is given with the head.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_result_that_is_an_argument_or_a_sort(bool loaded)
    {
        var w = new World(loaded);
        LevelId one = w.Levels.Literal(1), two = w.Levels.Literal(2), u = w.P("u");
        ExprId a = w.C("A"), b = w.C("B"), type = w.Sort(one);
        // left : (s t : Type) -> s -> t -> s and right : (s t : Type) -> s -> t -> t
        ExprId leftType = w.Pi(type, w.Pi(type, w.Pi(w.V(1), w.Pi(w.V(1), w.V(3)))));
        ExprId rightType = w.Pi(type, w.Pi(type, w.Pi(w.V(1), w.Pi(w.V(1), w.V(2)))));
        // sort.{u} : A -> Sort (u+1), of.{u} : Sort u -> A
        ExprId sortType = w.Pi(a, w.Sort(w.Levels.Succ(u))), ofType = w.Pi(w.Sort(u), a);
        var cases = new List<(ExprId Goal, ExprId Value, bool Good)>();
        foreach (string name in new[] { "left", "right" })
            foreach (ExprId s in new[] { a, b })
                foreach (ExprId t in new[] { a, b })
                    foreach (ExprId goal in new[] { a, b })
                        cases.Add((w.Pi(a, w.Pi(b, goal)), w.Lam(a, w.Lam(b, w.App(w.C(name), s, t, s == a ? w.V(1) : w.V(0), t == a ? w.V(1) : w.V(0)))), goal == (name == "left" ? s : t)));
        LevelId[] levels = [LevelArena.Zero, one, u, w.P("v")];
        foreach (LevelId given in levels)
            foreach (LevelId needed in levels.Append(two))
            {
                cases.Add((w.Pi(a, a), w.Lam(a, w.App(w.C("of", w.Levels.Succ(needed)), w.App(w.C("sort", given), w.V(0)))), given == needed));
                cases.Add((w.Pi(a, w.Sort(w.Levels.Succ(needed))), w.Lam(a, w.App(w.C("sort", given), w.V(0))), given == needed));
            }
        w.EndLoad([.. cases.Select(c => c.Value)]);
        w.Axiom("A", type);
        w.Axiom("B", type);
        w.Axiom("left", leftType);
        w.Axiom("right", rightType);
        w.Axiom("sort", sortType, "u");
        w.Axiom("of", ofType, "u");
        for (int round = 0; round < 2; round++)
            foreach (var (goal, value, good) in cases)
                Assert.Equal(good, w.Accepts(goal, value, "u", "v"));
    }

    // The type is the very value that evaluation gives, for one to ten operands, and each operation
    // and each operand is one step of the count that a limit is compared with.
    [Fact]
    public void A_result_is_shared_and_its_steps_are_counted()
    {
        var w = new World(false);
        ExprId a = w.C("A"), prop = w.Sort(LevelArena.Zero), c = w.C("a");
        Declare(w);
        ExprId Fun(int count, ExprId result) => count == 0 ? result : w.Pi(a, Fun(count - 1, result));
        ExprId Many(string head, int count, ExprId x) => w.App(w.C(head), [.. Enumerable.Repeat(x, count)]);
        ExprId Chain(int count, ExprId x) => w.App(w.C("P"), Enumerable.Range(0, count).Aggregate(x, (t, _) => w.App(w.C("s"), t)));
        for (int i = 1; i <= 10; i++)
        {
            w.Axiom("flat" + i, Fun(i, prop));
            foreach (string twin in new[] { "", "again" })
            {
                w.Axiom("f" + i + twin, w.Pi(a, Many("flat" + i, i, w.V(0))));
                w.Axiom("n" + i + twin, w.Pi(a, Chain(i, w.V(0))));
            }
        }
        w.Infer(c, "");
        long Steps(string head, ExprId type)
        {
            // Of the same type, so everything is compiled and every head is known.
            w.Infer(w.App(w.C(head + "again"), c), "");
            ExprId term = w.App(w.C(head), c);
            long before = (long)w.Get("_traverseSteps")!;
            uint found = w.Infer(term, "");
            long steps = (long)w.Get("_traverseSteps")! - before;
            Assert.Equal(w.Call("Eval", [typeof(ExprId), typeof(uint), typeof(uint)], type, ValueStore.EmptyEnv, ValueStore.EmptySub), found);
            return steps;
        }
        long[] flat = [.. Enumerable.Range(1, 8).Select(i => Steps("f" + i, Many("flat" + i, i, c)))];
        long[] nested = [.. Enumerable.Range(1, 10).Select(i => Steps("n" + i, Chain(i, c)))];
        for (int i = 1; i < flat.Length; i++) Assert.Equal(flat[0] + i, flat[i]);
        for (int i = 1; i < nested.Length; i++) Assert.Equal(nested[0] + i, nested[i]);
        foreach (int i in new[] { 9, 10 }) Steps("f" + i, Many("flat" + i, i, c));
    }

    // f x := Q (x x) (x x) has no type, but its value can be asked for: every step applies a bound
    // function from within a plan. It ends with a refusal and not with the process.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_function_applied_within_plans_ends_at_the_limit_of_the_stack(bool loaded)
    {
        var w = new World(loaded);
        ExprId a = w.C("A"), self = w.App(w.V(0), w.V(0));
        ExprId function = w.Lam(a, w.App(w.C("Q"), self, w.C("a"))), good = w.Lam(a, w.App(w.C("Q"), w.V(0), w.C("a")));
        w.EndLoad(function, good);
        Declare(w);
        w.Infer(w.C("a"), "");
        Type[] one = [typeof(ExprId), typeof(uint), typeof(uint)], two = [typeof(uint), typeof(uint)];
        uint lambda = (uint)w.Call("Eval", one, function, ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        uint kept = (uint)w.Call("Eval", one, good, ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        uint argument = (uint)w.Call("Eval", one, w.C("a"), ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        object? before = w.Call("ExecPlanAppVal1", two, kept, argument);
        Exception? thrown = null;
        var thread = new System.Threading.Thread(() => thrown = Record.Exception(() =>
        {
            w.Set("_stackFloor", nuint.MaxValue);
            w.Call("ExecPlanAppVal1", two, lambda, lambda);
        }), maxStackSize: 1 << 20);
        thread.Start();
        thread.Join();
        Assert.NotNull(thrown);
        Assert.IsNotType<NullReferenceException>(thrown);
        w.Set("_stackFloor", nuint.MaxValue);
        Assert.Equal(before, w.Call("ExecPlanAppVal1", two, kept, argument));
    }

    // Steps are counted where a plan applies a bound function, so that a requested stop is seen.
    [Fact]
    public void A_function_applied_within_a_plan_is_a_step()
    {
        var w = new World(false);
        ExprId a = w.C("A"), function = w.Lam(a, w.App(w.C("Q"), w.V(0), w.C("a")));
        Declare(w);
        w.Infer(w.C("a"), "");
        Type[] one = [typeof(ExprId), typeof(uint), typeof(uint)], two = [typeof(uint), typeof(uint)];
        uint lambda = (uint)w.Call("Eval", one, function, ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        uint argument = (uint)w.Call("Eval", one, w.C("a"), ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        long burned = Convert.ToInt64(w.Get("_fuelBurned")), looked = Convert.ToInt64(w.Get("_burnsCounted"));
        object? value = w.Call("ExecPlanAppVal1", two, lambda, argument);
        Assert.Equal(burned + 1, Convert.ToInt64(w.Get("_fuelBurned")));
        w.Set("_burnLimit", burned);
        Assert.Equal(value, w.Call("ExecPlanAppVal1", two, lambda, argument));
        Assert.Equal(burned + 2, Convert.ToInt64(w.Get("_fuelBurned")));
        Assert.Equal(looked + 1, Convert.ToInt64(w.Get("_burnsCounted")));
    }

    // The slots of a kept value are looked through until a free one, and what is not there stays unknown.
    [Fact]
    public void Kept_values_of_closed_terms_that_meet_in_one_place()
    {
        var store = new ValueStore();
        int size = ((Array)typeof(ValueStore).GetField("_evalClosedSlots", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(store)!).Length;
        var known = new Dictionary<uint, uint>();
        for (uint i = 1; i <= Math.Min(size / 3, 20_000); i++)
        {
            store.PutEvalClosed(new ExprId(i * 7), ValueStore.EmptySub, i + 5);
            known[i * 7] = i + 5;
        }
        for (uint e = 1; e < 140_000; e++)
        {
            bool found = store.TryGetEvalClosed(new ExprId(e), ValueStore.EmptySub, out uint value);
            Assert.Equal(known.TryGetValue(e, out uint expected), found);
            Assert.Equal(expected, value);
        }
        // Few terms under many substitutions, scattered: next to one lies the same term under another.
        store = new ValueStore();
        var random = new Random(5);
        var kept = new Dictionary<(uint Term, uint Sub), uint>();
        while (kept.Count < size / 3)
        {
            var key = (Term: (uint)random.Next(1, 3), Sub: (uint)random.Next(1, 1 << 24));
            uint value = (uint)kept.Count + 5;
            if (kept.TryAdd(key, value)) store.PutEvalClosed(new ExprId(key.Term), key.Sub, value);
        }
        foreach (((uint term, uint sub), uint expected) in kept)
        {
            Assert.True(store.TryGetEvalClosed(new ExprId(term), sub, out uint value));
            Assert.Equal(expected, value);
            bool other = kept.TryGetValue((term, sub ^ 1), out uint neighbour);
            Assert.Equal(other, store.TryGetEvalClosed(new ExprId(term), sub ^ 1, out value));
            Assert.Equal(neighbour, value);
        }
    }
}
#endif
