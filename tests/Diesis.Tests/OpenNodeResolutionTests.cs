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
/// An open application is resolved to its node, and then evaluated or checked. Little is held over
/// the calls in between: the head is evaluated before the arguments are read from the spine, a node
/// is found again after its arguments were checked, and rare cases are calls of their own. Values,
/// step counts, judgments and refusals are the ones of the plain definition.
/// </summary>
public sealed class OpenNodeResolutionTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        private readonly bool _loaded;
        private int _next;
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ValueChecker Checker { get; private set; } = null!;
        public ValueStore Store => Checker.StoreForTesting;

        public World(bool loaded)
        {
            _loaded = loaded;
            Arena = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            if (loaded) Arena.BeginBulkLoad();
        }

        public NameId N(string s) => Names.FromParts(s);
        public LevelId P(string s) => Levels.Param(N(s));
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId V(int i) => Arena.BVar((uint)i);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = Arena.App(f, x);
            return f;
        }

        public void EndLoad(params ExprId[] roots)
        {
            if (!_loaded) return;
            while (!Arena.FillsBlocks()) Arena.BVar(0);
            Arena.EndBulkLoad();
            Assert.True(Arena.CompactLoadedBlocks());
            Assert.All(roots, r => Assert.True(r.Value < (uint)Arena.LoadedNodes.Length));
        }

        /// <summary>A checker of its own, for calls below a session.</summary>
        public void Alone()
        {
            Checker = new ValueChecker(Tc, Env, Arena, Levels);
            Limit(TypeChecker.NoLimit);
        }

        /// <summary>Sets the ceiling and, as every entry into checking does, the bounds that follow from it.</summary>
        public void Limit(long ceiling)
        {
            Set("_maxTraverseSteps", ceiling);
            typeof(ValueChecker).GetProperty("_fuel", Hidden)!.SetValue(Checker, TypeChecker.NoLimit);
        }

        public void Axiom(string name, ExprId type, params string[] parameters)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), Array.ConvertAll(parameters, N), type, null);

        public void Set(string field, object? value) => typeof(ValueChecker).GetField(field, Hidden)!.SetValue(Checker, value);
        public object? Get(string field) => typeof(ValueChecker).GetField(field, Hidden)!.GetValue(Checker);

        private object? Call(string method, Type[] types, params object?[] arguments)
        {
            try { return typeof(ValueChecker).GetMethod(method, Hidden, types)!.Invoke(Checker, arguments); }
            catch (TargetInvocationException e) when (e.InnerException is not null) { throw e.InnerException; }
        }

        public uint Eval(ExprId term, uint env, uint sub = ValueStore.EmptySub)
            => (uint)Call("Eval", [typeof(ExprId), typeof(uint), typeof(uint)], term, env, sub)!;

        /// <summary>The same with the comparison that a check makes before it reports success.</summary>
        public void EvalWithinLimit(ExprId term, uint env)
        {
            Eval(term, env);
            Call("CompareTraverseCeiling", []);
        }

        public int Node(ExprId term, uint env, bool create)
            => (int)Call("OpenClosure", [typeof(ExprId), typeof(uint), typeof(uint), typeof(bool)], term, env, ValueStore.EmptySub, create)!;

        /// <summary>The variables and the operations of the plan that a term runs as, or zeros when it has none.</summary>
        public (int Variables, int Operations) Plan(ExprId term)
        {
            static int Read(object from, string field)
                => Convert.ToInt32(from.GetType().GetField(field, Hidden | BindingFlags.Public)!.GetValue(from), System.Globalization.CultureInfo.InvariantCulture);
            int id = Read(((Array)Get("_envPlans")!).GetValue((int)(term.Value & 0xFFFF))!, "State");
            if (id <= 0) return (0, 0);
            object plan = ((Array)Get("_telePlans")!).GetValue(id)!;
            return (Read(plan, "MinRegs"), Read(plan, "OpCount"));
        }

        public uint Push(params uint[] outerFirst)
        {
            uint env = ValueStore.EmptyEnv;
            foreach (uint value in outerFirst) env = Store.EnvPush(env, value);
            return env;
        }

        /// <summary>The inner check alone, without the walk over all levels before it.</summary>
        public uint Infer(ExprId term)
        {
            Set("_checkDeclaredLevels", true);
#if DIESIS_PLACES
            Set("_subtreeMaxOrder", -1);
#endif
            Checker.SetVisibilityForTesting(int.MaxValue);
            return (uint)Call("Infer", [typeof(ExprId), typeof(uint), typeof(uint), typeof(bool)], term, ValueStore.EmptyEnv, ValueStore.EmptySub, true)!;
        }

        /// <summary>Whether a definition is accepted. The reference checker has to say the same.</summary>
        public bool Accepts(ExprId type, ExprId value, params string[] parameters)
        {
            NameId[] names = Array.ConvertAll(parameters, N);
            bool Try(bool values)
            {
                Tc.UseValueChecker = values;
                NameId name = N($"d{_next++}");
                Exception? thrown = Record.Exception(() => Tc.AddDeclaration(ConstantKind.Definition, name, names, type, value));
                Assert.True(thrown is null or TypeCheckException, thrown?.ToString());
                Assert.Equal(thrown is null, Env.Contains(name));
                return thrown is null;
            }
            bool answer = Try(true), again = Try(true), reference = Try(false);
            Tc.UseValueChecker = true;
            Assert.Equal(reference, answer);
            Assert.Equal(reference, again);
            return answer;
        }
    }

    // The arguments are read from the spine after the head. Each has a value of its own, so that an
    // exchange of two shows. The step count grows by one with each argument, and a limit holds at
    // exactly that count.
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void Every_arity_keeps_its_head_its_arguments_and_its_steps(bool loaded, bool levels)
    {
        var w = new World(loaded);
        const int Most = 40;
        ExprId head = levels ? w.C("c", w.Levels.Succ(w.P("u"))) : w.C("c");
        var terms = new ExprId[Most + 1];
        for (int n = 1; n <= Most; n++)
            terms[n] = w.App(head, [.. Enumerable.Range(0, n).Select(i => w.V((i * 7 + n) % Most))]);
        w.EndLoad(terms[1..]);
        // The levels are shared by all checkers. Have their work done before any step is counted.
        w.Alone();
        w.Eval(head, ValueStore.EmptyEnv);
        long first = 0;
        for (int n = 1; n <= Most; n++)
        {
            w.Alone();
            uint[] values = [.. Enumerable.Range(0, Most).Select(i => w.Store.MkNatSmall((ulong)i + 100))];
            uint env = w.Push([.. values.Reverse()]);
            long before = w.Checker.TraverseStepsThisDeclaration;
            uint value = w.Eval(terms[n], env);
            long steps = w.Checker.TraverseStepsThisDeclaration - before;
            uint function = w.Eval(head, ValueStore.EmptyEnv);
            Assert.Equal(w.Store.MkApp(function, [.. Enumerable.Range(0, n).Select(i => values[(i * 7 + n) % Most])]), value);
            Assert.Equal(value, w.Eval(terms[n], env));
            if (n == 1) first = steps;
            if (n > 32) continue;
            Assert.Equal(first + n - 1, steps);

            foreach (long room in new[] { steps, steps - 1 })
            {
                w.Alone();
                env = w.Push([.. values.Reverse()]);
                w.Limit(w.Checker.TraverseStepsThisDeclaration + room);
                if (room == steps) w.EvalWithinLimit(terms[n], env);
                else Assert.Throws<BudgetExceededException>(() => w.EvalWithinLimit(terms[n], env));
            }
        }
    }

    // Many terms are evaluated between two questions for the same one. A value stands on the node
    // of its own term, and the head takes its levels from the substitution, at every arity.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Each_term_keeps_its_own_value_under_each_substitution(bool loaded)
    {
        var w = new World(loaded);
        const int Terms = 60;
        LevelId u = w.P("u");
        ExprId Head(int i) => i % 3 == 0 ? w.C("c" + i) : w.C("c" + i % 5, i % 2 == 0 ? u : w.Levels.Succ(u));
        int[][] reads = [.. Enumerable.Range(0, Terms).Select(i => Enumerable.Range(0, 1 + i % 11).Select(k => (i + k * k) % 6).ToArray())];
        ExprId[] heads = [.. Enumerable.Range(0, Terms).Select(Head)];
        ExprId[] terms = [.. heads.Select((h, i) => w.App(h, [.. reads[i].Select(w.V)]))];
        w.EndLoad(terms);
        w.Alone();
        uint[] subs = [ValueStore.EmptySub, .. Enumerable.Range(1, 2).Select(n => w.Store.InternSub([w.N("u")], w.Store.InternLevelList([w.Levels.Literal(n)])))];
        uint[] values = [.. Enumerable.Range(0, 6).Select(i => w.Store.MkNatSmall((ulong)i + 70))];
        uint env = w.Push([.. values.Reverse()]);
        for (int round = 0; round < 3; round++)
            foreach (uint sub in subs)
                for (int i = 0; i < Terms; i++)
                {
                    uint function = w.Eval(heads[i], ValueStore.EmptyEnv, sub);
                    Assert.Equal(w.Store.MkApp(function, [.. reads[i].Select(k => values[k])]), w.Eval(terms[i], env, sub));
                }
        // The three substitutions give three heads where the head has a level.
        Assert.Equal(3, subs.Select(sub => w.Eval(terms[1], env, sub)).Distinct().Count());
        Assert.Single(subs.Select(sub => w.Eval(terms[0], env, sub)).Distinct());
    }

    // A term that returns in new environments runs as a plan. That replaces the evaluation and is
    // not done on top of it.
    [Fact]
    public void A_plan_takes_the_place_of_the_evaluation()
    {
        var w = new World(loaded: false);
        w.Alone();
        ExprId term = w.App(w.C("p"), w.App(w.C("g"), w.V(0)), w.V(1));
        long Steps(int i)
        {
            uint env = w.Push(w.Store.MkNatSmall((ulong)i), w.Store.MkNatSmall((ulong)i + 1_000));
            long before = w.Checker.TraverseStepsThisDeclaration;
            w.Eval(term, env);
            return w.Checker.TraverseStepsThisDeclaration - before;
        }
        Steps(0);
        long ordinary = Steps(1);
        for (int i = 2; i < 24; i++) Steps(i);
        Assert.True(w.Checker.CompiledPlanCountForTesting > 0);
        Assert.InRange(Steps(24), 1, ordinary);
    }

    // A node of one or two captured values is keyed by the values themselves, the one of the lower
    // variable first. Asked for without permission to make it, it is there or it is not.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_node_is_keyed_by_the_values_its_term_reads(bool loaded)
    {
        var w = new World(loaded);
        ExprId f = w.C("f");
        (ExprId Term, int[] Reads)[] cases =
        [
            (w.App(f, w.V(3)), [3]), (w.App(f, w.V(0), w.V(0)), [0]), (w.App(f, w.V(1), w.V(4)), [1, 4]),
            (w.App(f, w.V(4), w.V(1)), [1, 4]), (w.App(f, w.V(14)), [14]), (w.App(f, w.V(25), w.V(2)), [2, 25]), (w.App(f, w.V(40)), [40]), (w.App(f, w.V(2), w.V(45)), [2, 45]),
            (w.App(f, w.V(0), w.V(2), w.V(5)), [0, 2, 5]), (w.App(f, w.V(3), w.V(33), w.V(47)), [3, 33, 47]),
        ];
        w.EndLoad([.. cases.Select(c => c.Term)]);
        w.Alone();
        uint[] values = [.. Enumerable.Range(0, 50).Select(i => w.Store.MkNatSmall((ulong)i + 1_000))];
        uint env = w.Push([.. values.Reverse()]), shorter = w.Push([.. values.Reverse().SkipLast(1)]);
        var seen = new HashSet<int>();
        foreach (var (term, reads) in cases)
        {
            Assert.Equal(0, w.Node(term, env, create: false));
            int node = w.Node(term, env, create: true);
            Assert.True(node > 0);
            Assert.True(seen.Add(node));
            Assert.Equal(node, w.Node(term, env, create: false));
            Assert.Equal(node, w.Node(term, env, create: true));
            // Another binding that the term does not read changes nothing. One that it reads does.
            uint other = w.Store.EnvPush(shorter, w.Store.MkNatSmall(9_999));
            Assert.Equal(reads[0] != 0, node == w.Node(term, other, create: true));
            Assert.NotEqual(node, w.Node(term, w.Store.EnvPush(env, w.Store.MkNatSmall(8_888)), create: true));
            // A variable from the 32nd on, or a third one, leaves the pair to the general key.
            if (reads.Length > 2 || reads[^1] >= 31) continue;
            ref readonly ValueStore.Closure entry = ref w.Store.Graph[node];
            Assert.Equal(values[reads[0]] | ValueStore.CaptureTag, entry.Env);
            Assert.Equal(values[reads[^1]], entry.Sub);
        }
    }

    // A term that reads more than two variables, over environments that do not lie in blocks: a
    // plain frame, one with gaps, and pushes above them. A variable without a value is refused.
    [Fact]
    public void Three_captured_values_come_from_every_kind_of_environment()
    {
        var w = new World(loaded: false);
        w.Alone();
        ValueStore store = w.Store;
        uint[] v = [.. Enumerable.Range(0, 30).Select(i => store.MkNatSmall((ulong)i + 500))];
        uint frame = store.EnvFrame(v.AsSpan(0, 12)), gaps = store.EnvFrameSparse([1u, v[20], 4u, v[21], 9u, v[22]]);
        uint pushed = store.EnvPush(store.EnvPush(frame, v[25]), v[26]), above = store.EnvPush(gaps, v[27]);
        (uint Env, ulong Support, uint[]? Values)[] cases =
        [
            (frame, 0b1000_0010_0001, [v[0], v[5], v[11]]), (frame, 0b1_0000_0010_0001, null), (gaps, 0b10_0001_0010, [v[20], v[21], v[22]]),
            (gaps, 0b10_0001_0110, null), (pushed, 0b10_0000_0000_0111, [v[26], v[25], v[0], v[11]]), (pushed, 0b100_0000_0000_0011, null),
            (above, 0b100_0010_0101, [v[27], v[20], v[21], v[22]]), (above, 0b1011, null), (ValueStore.EmptyEnv, 0b111, null),
        ];
        FieldInfo captures = typeof(ValueStore).GetField("_captures", Hidden)!, used = typeof(ValueStore).GetField("_captureCount", Hidden)!;
        for (int round = 0; round < 3; round++)
            foreach (var (env, support, values) in cases)
            {
                int before = (int)used.GetValue(store)!, nodes = store.GraphCount;
                int absent = store.FindOrAddCaptured(7, env, support, create: false);
                Assert.Equal(before, used.GetValue(store));
                int node = store.FindOrAddCaptured(7, env, support, create: true);
                if (values is null)
                {
                    Assert.Equal(-1, absent);
                    Assert.Equal(-1, node);
                    Assert.Equal(nodes, store.GraphCount);
                    Assert.Equal(before, used.GetValue(store));
                    continue;
                }
                Assert.Equal(round == 0 ? 0 : node, absent);
                ref readonly ValueStore.Closure entry = ref store.Graph[node];
                Assert.Equal(values, ((uint[])captures.GetValue(store)!).AsSpan((int)(entry.Env & ~ValueStore.CaptureTag) + 1, values.Length).ToArray());
            }
    }

    // The graph is made longer several times while the arguments of the outer applications are
    // checked. Afterwards each open application has its judgment, and a wrong leaf anywhere is found.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Judgments_stand_on_their_nodes_after_the_graph_has_grown(bool loaded)
    {
        var w = new World(loaded);
        const int Depth = 11, Kinds = 1 << Depth;
        ExprId a = w.C("A"), b = w.C("B"), type = w.Arena.Sort(w.Levels.Literal(1));
        ExprId Tree(int depth, int place, int wrong)
            => depth == 0
                ? w.App(w.C("leaf" + place % 7), w.V(place == wrong ? 0 : 1 + (place >> 3) % 2))
                : w.App(w.C("n" + place % 5 + "_" + depth), Tree(depth - 1, 2 * place, wrong), Tree(depth - 1, 2 * place + 1, wrong), w.V(1));
        int[] wrong = [-1, 0, 1, Kinds / 2, Kinds - 1];
        ExprId[] values = [.. wrong.Select(x => w.Lam(a, w.Lam(a, w.Lam(b, Tree(Depth, 0, x)))))];
        ExprId goal = w.Pi(a, w.Pi(a, w.Pi(b, a))), leaf = w.Pi(a, a), node = w.Pi(a, w.Pi(a, w.Pi(a, a)));
        w.EndLoad(values);
        w.Axiom("A", type);
        w.Axiom("B", type);
        for (int i = 0; i < 7; i++) w.Axiom("leaf" + i, leaf);
        for (int i = 0; i < 5; i++)
            for (int d = 1; d <= Depth; d++) w.Axiom("n" + i + "_" + d, node);
        for (int i = 0; i < wrong.Length; i++) Assert.Equal(wrong[i] < 0, w.Accepts(goal, values[i]));
        for (int i = wrong.Length - 1; i >= 0; i--) Assert.Equal(wrong[i] < 0, w.Accepts(goal, values[i]));
    }

    // c (g x) stands under one more binder the second time, as a term of its own. These terms were
    // not loaded, so nothing but the search among checked applications says that both are the same.
    [Fact]
    public void A_shifted_copy_made_later_is_not_checked_again()
    {
        var w = new World(loaded: false);
        ExprId a = w.C("A"), type = w.Arena.Sort(w.Levels.Literal(1)), prop = w.Arena.Sort(LevelArena.Zero);
        ExprId P(ExprId t) => w.App(w.C("P"), t);
        ExprId inner = w.App(w.C("g"), w.V(1)), first = w.App(w.C("c"), w.App(w.C("g"), w.V(0))), copy = w.App(w.C("c"), inner);
        w.Axiom("A", type);
        w.Axiom("P", w.Pi(a, prop));
        w.Axiom("g", w.Pi(a, a));
        w.Axiom("c", w.Pi(a, a));
        w.Axiom("r", w.Pi(a, P(w.V(0))));
        w.Axiom("join", w.Pi(a, w.Pi(P(w.V(0)), w.Pi(w.Pi(a, P(w.V(2))), a))));
        w.Alone();
        w.Infer(w.Lam(a, w.App(w.C("join"), first, w.App(w.C("r"), first), w.Lam(a, w.App(w.C("r"), copy)))));
        ValueStore.Closure[] Of(ExprId term) => [.. Enumerable.Range(1, w.Store.GraphCount).Select(i => w.Store.Graph[i * Closures.Step]).Where(n => n.Expr == term.Value && n.CheckedType != 0)];
        ValueStore.Closure one = Assert.Single(Of(first)), two = Assert.Single(Of(copy));
        Assert.Equal((one.CheckedType, one.Value, one.MaxOrder), (two.CheckedType, two.Value, two.MaxOrder));
        Assert.Empty(Of(inner));
    }

    // The type of the outer application needs the value of the inner one. A first question checks
    // the inner one alone, a second one finds its judgment, with a value or without.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_dependent_argument_gives_its_value_however_it_is_found(bool loaded)
    {
        var w = new World(loaded);
        ExprId a = w.C("A"), type = w.Arena.Sort(w.Levels.Literal(1)), prop = w.Arena.Sort(LevelArena.Zero);
        ExprId P(ExprId t) => w.App(w.C("P"), t);
        ExprId F(int x, int y) => w.App(w.C("f"), w.V(x), w.V(y));
        ExprId fType = w.Pi(a, w.Pi(a, a)), rType = w.Pi(a, P(w.V(0)));
        // use : A -> P ... -> A, with the argument in the first place checked alone.
        ExprId useType = w.Pi(a, w.Pi(a, w.Pi(P(w.V(0)), a)));
        ExprId Ask(ExprId alone, ExprId wanted, ExprId given) => w.App(w.C("use"), alone, wanted, w.App(w.C("r"), given));
        (ExprId Value, bool Good)[] cases =
        [
            (Ask(F(1, 0), F(1, 0), F(1, 0)), true), (Ask(F(1, 0), F(1, 0), F(0, 1)), false), (Ask(F(0, 1), F(1, 0), F(1, 0)), true),
            (Ask(F(0, 1), F(0, 1), F(1, 0)), false), (Ask(F(1, 1), F(1, 1), F(1, 1)), true), (Ask(F(1, 1), F(0, 0), F(1, 1)), false),
            (Ask(w.V(0), w.App(w.C("f"), F(1, 0), F(0, 1)), w.App(w.C("f"), F(1, 0), F(0, 1))), true),
            (Ask(F(0, 1), w.App(w.C("f"), F(1, 0), F(0, 1)), w.App(w.C("f"), F(0, 1), F(1, 0))), false),
        ];
        cases = [.. cases.Select(c => (w.Lam(a, w.Lam(a, c.Value)), c.Good))];
        ExprId goal = w.Pi(a, w.Pi(a, a)), pType = w.Pi(a, prop);
        w.EndLoad([.. cases.Select(c => c.Value)]);
        w.Axiom("A", type);
        w.Axiom("P", pType);
        w.Axiom("f", fType);
        w.Axiom("r", rType);
        w.Axiom("use", useType);
        for (int round = 0; round < 3; round++)
            foreach (var (value, good) in round == 1 ? cases.Reverse() : cases)
                Assert.Equal(good, w.Accepts(goal, value));
    }

    // A plan runs in a narrow frame when its variables and results fit there, and else in a wide one.
    // One word more than the wide frame is no plan. The values are the same on both sides of each edge.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Plans_of_every_width_give_the_value_of_their_term(bool loaded)
    {
        var w = new World(loaded);
        var shapes = new List<(int Variables, int Inner)>();
        foreach (int variables in new[] { 2, 11, 24, 31, 33, 40 })
            foreach (int total in new[] { 31, 32, 33, 34, 63, 64, 65 })
                if (total - variables - 1 is > 0 and < 32) shapes.Add((variables, total - variables - 1));
        ExprId[] terms = [.. shapes.Select((s, k) => w.App(w.C("p" + k), [.. Enumerable.Range(0, s.Inner).Select(i => w.App(w.C("g" + i), w.V(i % s.Variables), w.V(0))), w.V(s.Variables - 1)]))];
        w.EndLoad(terms);
        w.Alone();
        ValueStore store = w.Store;
        uint[] g = [.. Enumerable.Range(0, 60).Select(i => w.Eval(w.C("g" + i), ValueStore.EmptyEnv))];
        var widths = new HashSet<int>();
        for (int k = 0; k < terms.Length; k++)
        {
            var (variables, inner) = shapes[k];
            uint function = w.Eval(w.C("p" + k), ValueStore.EmptyEnv);
            long steps = 0;
            for (int visit = 0; visit < 24; visit++)
            {
                uint[] v = [.. Enumerable.Range(0, variables + visit % 2).Select(i => store.MkNatSmall((ulong)(10_000 * k + 100 * visit + i)))];
                uint[] arguments = [.. Enumerable.Range(0, inner).Select(i => store.MkApp(g[i], [v[i % variables], v[0]])), v[variables - 1]];
                uint expected = store.MkApp(function, arguments), env = w.Push([.. v.Reverse()]);
                long before = w.Checker.TraverseStepsThisDeclaration;
                Assert.Equal(expected, w.Eval(terms[k], env));
                steps = w.Checker.TraverseStepsThisDeclaration - before;
            }
            // An environment with gaps, and one that ends too early, are not copied for a plan.
            uint[] other = [.. Enumerable.Range(0, variables).Select(i => store.MkNatSmall((ulong)(10_000 * k + 5_000 + i)))];
            uint sparse = store.EnvFrameSparse([.. other.SelectMany((x, i) => new[] { (uint)i, x })]);
            Assert.Equal(store.MkApp(function, [.. Enumerable.Range(0, inner).Select(i => store.MkApp(g[i], [other[i % variables], other[0]])), other[variables - 1]]), w.Eval(terms[k], sparse));
            uint shorter = w.Push([.. other.SkipLast(1).Reverse()]);
            Assert.NotNull(Record.Exception(() => w.Eval(terms[k], shorter)));
            var plan = w.Plan(terms[k]);
            widths.Add(plan.Variables + plan.Operations);
            // One step for the question and one for each operation.
            if (plan.Operations != 0) Assert.Equal(plan.Operations + 1, steps);
        }
        Assert.Equal([0, 31, 32, 33, 34, 63, 64], widths.Order());
    }

    // Lets before an application, a function type, a projection and a term of another kind. The body
    // is evaluated under the values of the lets, whether it reads them or not.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Lets_give_their_values_to_every_kind_of_body(bool loaded)
    {
        var w = new World(loaded);
        ExprId f = w.C("f"), g = w.C("g"), type = w.C("T");
        NameId s = w.N("S");
        ExprId Lets(int count, ExprId body)
        {
            // let x1 := g x0; let x2 := g x1; ...
            for (int i = 0; i < count; i++) body = w.Arena.Let(w.N("x"), type, w.App(g, w.V(0)), body);
            return body;
        }
        ExprId[] bodies = [w.App(f, w.V(0), w.V(1)), w.Pi(w.V(1), w.V(1)), w.Arena.Proj(s, 1, w.V(0)), w.V(1), f, w.Pi(w.C("D"), w.C("D")), w.Arena.Proj(s, 2, f)];
        ExprId[] terms = [.. from count in Enumerable.Range(1, 3) from body in bodies select Lets(count, body)];
        ExprId[] outer = [.. terms.Select(t => w.App(f, t))];
        ExprId dependent = w.Pi(w.V(0), w.App(f, w.V(0), w.V(2))), function = w.Lam(w.V(0), w.App(f, w.V(0), w.V(2)));
        ExprId[] binders = [dependent, function, Lets(2, dependent), Lets(2, function)];
        w.EndLoad([.. terms, .. outer, .. binders]);
        w.Alone();
        ValueStore store = w.Store;
        uint F = w.Eval(f, ValueStore.EmptyEnv), G = w.Eval(g, ValueStore.EmptyEnv), D = w.Eval(w.C("D"), ValueStore.EmptyEnv);
        for (int visit = 0; visit < 4; visit++)
        {
            uint a = store.MkNatSmall((ulong)visit + 300), b = store.MkNatSmall((ulong)visit + 400);
            uint env = w.Push(b, a);
            var x = new uint[4];
            x[0] = a;
            for (int i = 1; i < 4; i++) x[i] = store.MkApp(G, [x[i - 1]]);
            for (int count = 1; count <= 3; count++)
            {
                uint now = x[count], before = x[count - 1];
                uint[] expected = [store.MkApp(F, [now, before]), store.MkForallConst(before, now), store.MkProj(s, 1, now), before, F, store.MkForallConst(D, D), store.MkProj(s, 2, F)];
                for (int k = 0; k < expected.Length; k++)
                {
                    int place = (count - 1) * bodies.Length + k;
                    if (visit % 2 == 0) Assert.Equal(expected[k], w.Eval(terms[place], env));
                    Assert.Equal(store.MkApp(F, [expected[k]]), w.Eval(outer[place], env));
                    Assert.Equal(expected[k], w.Eval(terms[place], env));
                }
            }
            uint pushed = store.EnvPush(store.EnvPush(env, x[1]), x[2]);
            for (int k = 0; k < 2; k++)
            {
                Assert.Equal(w.Eval(binders[k], pushed), w.Eval(binders[k + 2], env));
                Assert.NotEqual(w.Eval(binders[k], env), w.Eval(binders[k + 2], env));
            }
        }
    }

    // A function type or projection without variables has one value in every environment, one for
    // each substitution of its levels. With variables it has one for each value that it reads.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Closed_and_open_compounds_keep_their_own_values(bool loaded)
    {
        var w = new World(loaded);
        LevelId u = w.P("u");
        NameId s = w.N("S");
        ExprId c = w.C("c", u), d = w.C("d"), f = w.C("f", w.Levels.Succ(u));
        ExprId[] terms =
        [
            w.Pi(c, d), w.Pi(d, d), w.Arena.Proj(s, 0, c), w.Arena.Proj(s, 0, d), w.Arena.Proj(s, 1, c),
            w.Pi(w.V(0), c), w.Pi(c, w.V(1)), w.Pi(w.App(f, w.V(0)), w.V(2)), w.Pi(w.V(1), w.V(2)), w.Arena.Proj(s, 0, w.V(0)), w.Arena.Proj(s, 1, w.App(f, w.V(1))),
        ];
        w.EndLoad([.. terms, c, d, f]);
        w.Alone();
        ValueStore store = w.Store;
        uint[] subs = [ValueStore.EmptySub, .. Enumerable.Range(1, 2).Select(n => store.InternSub([w.N("u")], store.InternLevelList([w.Levels.Literal(n)])))];
        for (int visit = 0; visit < 6; visit++)
            foreach (uint sub in subs)
            {
                uint a = store.MkNatSmall((ulong)visit / 2 + 700), b = store.MkNatSmall((ulong)visit % 2 + 800), env = w.Push(b, a);
                uint C = w.Eval(c, env, sub), D = w.Eval(d, env, sub), F = w.Eval(f, env, sub);
                uint[] expected =
                [
                    store.MkForallConst(C, D), store.MkForallConst(D, D), store.MkProj(s, 0, C), store.MkProj(s, 0, D), store.MkProj(s, 1, C),
                    store.MkForallConst(a, C), store.MkForallConst(C, a), store.MkForallConst(store.MkApp(F, [a]), b), store.MkForallConst(b, b), store.MkProj(s, 0, a), store.MkProj(s, 1, store.MkApp(F, [b])),
                ];
                for (int k = 0; k < terms.Length; k++) Assert.Equal(expected[k], w.Eval(terms[k], env, sub));
            }
        Assert.Equal(subs.Length, subs.Select(sub => w.Eval(terms[0], ValueStore.EmptyEnv, sub)).Distinct().Count());
    }

    // Each of these goes down one frame for each level, and there are more levels than the stack has
    // room for. That ends as a refusal, and the checker answers as before afterwards.
    [Theory]
    [InlineData("domain", false)]
    [InlineData("domain", true)]
    [InlineData("projection", false)]
    [InlineData("projection", true)]
    [InlineData("let", false)]
    [InlineData("let", true)]
    [InlineData("argument", true)]
    [InlineData("needed argument", true)]
    public void Deep_terms_end_at_the_limit_of_the_stack(string kind, bool open)
    {
        const int Levels = 40_000;
        var w = new World(loaded: false);
        ExprId a = w.C("A"), type = w.Arena.Sort(w.Levels.Literal(1)), prop = w.Arena.Sort(LevelArena.Zero), start = open ? w.V(0) : w.C("a");
        ExprId Next(ExprId t) => kind switch
        {
            "domain" => w.Pi(t, w.C("a")),
            "projection" => w.Arena.Proj(w.N("S"), 0, t),
            "let" => w.Arena.Let(w.N("x"), a, t, w.App(w.C("k"), w.V(0))),
            "argument" => w.App(w.C("k"), t),
            _ => w.App(w.C("n"), t, w.App(w.C("r"), t)),
        };
        ExprId deep = start, flat = Next(start);
        var all = new List<ExprId>();
        for (int i = 0; i < Levels; i++) all.Add(deep = Next(deep));
        bool check = kind.EndsWith("argument", StringComparison.Ordinal);
        if (check)
        {
            w.Axiom("A", type);
            w.Axiom("P", w.Pi(a, prop));
            w.Axiom("k", w.Pi(a, a));
            w.Axiom("r", w.Pi(a, w.App(w.C("P"), w.V(0))));
            w.Axiom("n", w.Pi(a, w.Pi(w.App(w.C("P"), w.V(0)), a)));
        }
        w.Alone();
        uint env = w.Push(w.Store.MkNatSmall(5));
        uint Run(ExprId term) => check ? w.Infer(w.Lam(a, term)) : w.Eval(term, env);
        uint before = Run(flat);
        // The second time every application counts as met before, and goes down by its node.
        var thrown = new Exception?[2];
        var thread = new System.Threading.Thread(() =>
        {
            for (int i = 0; i < thrown.Length; i++)
            {
                w.Set("_stackFloor", nuint.MaxValue);
                thrown[i] = Record.Exception(() => Run(deep));
                foreach (ExprId term in all) w.Store.MarkCheckedOpen(term);
            }
        }, maxStackSize: 1 << 20);
        thread.Start();
        thread.Join();
        w.Set("_stackFloor", nuint.MaxValue);
        Assert.All(thrown, x => Assert.IsType<BudgetExceededException>(x));
        Assert.Equal(before, Run(flat));
    }
}
