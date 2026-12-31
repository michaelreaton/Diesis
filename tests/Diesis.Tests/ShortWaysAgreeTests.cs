// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Methods that are called very often answer the common case before they save a register, and hand every
/// other case to the full method. The short way may only give the answer of the full one: it compares the
/// whole key, asks for the same visibility and the same declared names, and notes the latest constant read.
/// </summary>
public sealed class ShortWaysAgreeTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public;

    private sealed class World
    {
        private readonly NameTable _names = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId T { get; }

        public World()
        {
            A = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, A) { UseValueChecker = true };
            T = Axiom("T", A.Sort(Levels.Literal(1)));
        }

        public NameId N(string s) => _names.FromParts(s);
        public NameId[] Ns(string words) => [.. words.Split(' ', StringSplitOptions.RemoveEmptyEntries).Select(N)];
        public LevelId L(string s) => Levels.Param(N(s));
        public ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);

        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }

        public ExprId Axiom(string name, ExprId type, string parameters = "")
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), Ns(parameters), type, null);
            return parameters.Length == 0 ? C(name) : default;
        }

        public ValueChecker Another()
        {
            var checker = new ValueChecker(Tc, Env, A, Levels);
            checker.SetVisibilityForTesting(int.MaxValue);
            return checker;
        }

        /// <summary>Checks a definition that sees the constants below the given place only.</summary>
        public void Check(ValueChecker checker, ExprId type, ExprId term, int order, int visibleBelow, string parameters = "")
            => checker.CheckDeclaration(ConstantKind.Definition, N("entry" + order), Ns(parameters), type, term,
                order: order, visibleBelow: visibleBelow, builtinsMask: 0, checkState: null, readableState: 0, cancellation: null,
                resourceBudget: null, nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);
    }

    private static object? Run(object target, string method, params object[] arguments)
    {
        try { return target.GetType().GetMethod(method, Hidden, [.. arguments.Select(x => x.GetType())])!.Invoke(target, arguments); }
        catch (TargetInvocationException e) when (e.InnerException is not null) { throw e.InnerException; }
    }

    private static uint Sub(World w, ValueStore store, string names, params LevelId[] values)
        => store.InternSub(w.Ns(names), store.InternLevelList(values));

    [Fact]
    public void Names_told_by_their_bits_are_really_part_of_the_set()
    {
        var w = new World();
        ValueChecker checker = w.Another();
        var sets = new List<(HashSet<int> Names, uint Id)>();
        var random = new Random(340);
        // Seventy names, so some have no bit of their own.
        NameId[] all = [.. Enumerable.Range(0, 70).Select(i => w.N("p" + i))];
        void Add(NameId[] names) => sets.Add(([.. names.Select(n => n.Value)], (uint)Run(checker, "InternUParamSet", [names])!));
        Add([]);
        for (int i = 0; i < 60; i++) Add([.. all.Take(i % 2 == 0 ? 6 : 70).OrderBy(_ => random.Next()).Take(random.Next(1, 7))]);
        Add(all);
        Add(all[..69]);
        Add([all[69]]);
        Add([all[68]]);
        int yes = 0, short_ = 0;
        foreach ((HashSet<int> small, uint smallId) in sets)
            foreach ((HashSet<int> large, uint largeId) in sets)
            {
                bool expected = small.IsSubsetOf(large), told = (bool)Run(checker, "IsSubsetByMask", smallId, largeId)!;
                Assert.Equal(expected, Run(checker, "UParamSetIsSubset", smallId, largeId));
                Assert.True(expected || !told);
                if (expected) yes++;
                if (told) short_++;
            }
        Assert.True(short_ > 200 && yes > short_, $"{yes}, {short_}");
    }

    // A term that was checked where a constant is visible is refused where it is not, whether it stands alone, below
    // a binder of a term that was kept as well, or as the first arguments of a call that has open ones too.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    public void What_was_checked_with_a_later_constant_is_refused_before_it(int form)
    {
        var w = new World();
        w.Axiom("early", w.T);
        w.Axiom("two", w.Pi(w.T, w.Pi(w.T, w.T)));
        w.Axiom("over", w.Pi(w.Pi(w.T, w.T), w.T));
        w.Axiom("three", w.Pi(w.T, w.Pi(w.T, w.Pi(w.T, w.T))));
        int before = w.Env.Find(w.N("three"))!.Order + 1;
        w.Axiom("late", w.Pi(w.T, w.T));
        ExprId Closed(string f) => w.App(w.C(f), w.C("early"));
        ExprId late = w.App(w.C("late"), w.C("early"));
        ExprId alone = w.App(w.C("two"), late, late);
        ExprId type = form is 0 or 5 ? w.T : w.Pi(w.T, w.T);
        ExprId term = form switch
        {
            0 => alone,
            1 => w.Lam(w.T, w.App(w.C("two"), w.A.BVar(0), alone)),
            2 => w.Lam(w.T, w.App(w.C("three"), late, late, w.A.BVar(0))),
            3 => w.Lam(w.T, w.App(w.C("two"), late, w.A.BVar(0))),
            // Kept as a whole, and only the beginning of a call inside it reads the later constant.
            5 => w.App(w.C("over"), w.Lam(w.T, w.App(w.C("three"), late, late, w.App(w.C("two"), w.A.BVar(0), w.A.BVar(0))))),
            _ => w.Lam(w.T, w.App(w.C("two"), w.App(w.C("three"), late, late, w.A.BVar(0)), w.App(w.C("three"), late, late, w.A.BVar(0)))),
        };
        Assert.NotEqual(default, Closed("two"));
        ValueChecker checker = w.Another();
        int order = 100;
        // The parts first, so that the whole finds them checked.
        w.Check(checker, w.T, late, order++, int.MaxValue);
        w.Check(checker, w.T, alone, order++, int.MaxValue);
        w.Check(checker, w.Pi(w.T, w.T), w.Lam(w.T, w.App(w.C("three"), late, late, w.A.BVar(0))), order++, int.MaxValue);
        w.Check(checker, type, term, order++, int.MaxValue);
        w.Check(checker, type, term, order++, int.MaxValue);
        Assert.Throws<TypeCheckException>(() => w.Check(checker, type, term, order++, before));
        w.Check(checker, type, term, order++, int.MaxValue);
        Assert.Throws<TypeCheckException>(() => w.Check(checker, type, term, order++, before));
    }

    // A closed term with one level parameter, under more substitutions than its table has places at first.
    [Fact]
    public void The_value_of_a_closed_term_is_that_of_the_asked_substitution()
    {
        var w = new World();
        w.Axiom("k", w.Pi(w.T, w.T), "u");
        w.Axiom("m", w.Pi(w.T, w.T), "u");
        w.Axiom("a", w.T);
        ExprId[] terms = [w.App(w.C("k", w.L("u")), w.C("a")), w.App(w.C("m", w.L("u")), w.C("a")), w.App(w.C("k", w.L("v")), w.C("a"))];
        ValueChecker checker = w.Another();
        for (int session = 0; session < 3; session++)
        {
            ValueStore store = checker.StoreForTesting;
            LevelId level = w.Levels.Literal(session);
            var asked = new List<(uint Sub, uint U, uint V)>();
            for (int i = 0; i < 700; i++)
            {
                LevelId next = w.Levels.Succ(level);
                asked.Add((Sub(w, store, "u v", level, next), store.InternLevelList([level]), store.InternLevelList([next])));
                level = next;
            }
            for (int turn = 0; turn < 2; turn++)
                foreach ((uint sub, uint u, uint v) in asked)
                    for (int t = 0; t < terms.Length; t++)
                    {
                        ValNode app = store.Nodes[(uint)Run(checker, "Eval", terms[t], ValueStore.EmptyEnv, sub)!];
                        ValNode head = store.Nodes[app.A];
                        Assert.Equal((ValKind.NeuApp, 1u), (app.Kind, app.C));
                        Assert.Equal((ValKind.NeuConst, (uint)w.N(t == 1 ? "m" : "k").Value, t == 2 ? v : u), (head.Kind, head.A, head.B));
                    }
            Run(checker, "ResetSessionStore");
        }
    }

    private static Array Table(ValueStore store, string field) => (Array)typeof(ValueStore).GetField(field, Hidden)!.GetValue(store)!;

    // Two terms of different types that share one place in the table of checked terms.
    [Fact]
    public void A_closed_term_never_has_the_type_of_the_one_at_its_place()
    {
        var w = new World();
        ExprId s = w.Axiom("S", w.A.Sort(w.Levels.Literal(1)));
        w.Axiom("a", w.T);
        w.Axiom("toS", w.Pi(w.T, s));
        w.Axiom("toT", w.Pi(w.T, w.T));
        w.Axiom("needS", w.Pi(s, w.T));
        w.Axiom("needT", w.Pi(w.T, w.T));
        ValueChecker checker = w.Another();
        uint size = (uint)Table(checker.StoreForTesting, "_checkedExprSlots").Length;
        (ExprId toT, ExprId a) = (w.C("toT"), w.C("a"));
        ExprId x = w.App(w.C("toS"), a), filler = w.T;
        do filler = w.App(filler, w.T); while (((uint)filler.Value + TermNodes.Step) % size != (uint)x.Value % size);
        ExprId y = w.App(toT, a);
        Assert.Equal((uint)x.Value % size, (uint)y.Value % size);
        int order = 100;
        void Use(string need, ExprId term, bool right)
        {
            ExprId call = w.App(w.C(need), term);
            if (right) w.Check(checker, w.T, call, order++, int.MaxValue);
            else Assert.Throws<TypeCheckException>(() => w.Check(checker, w.T, call, order++, int.MaxValue));
        }
        for (int turn = 0; turn < 2; turn++)
        {
            Use("needT", y, true);
            Use("needT", x, false);
            Use("needT", y, true);
            Use("needS", x, true);
            Use("needS", y, false);
            Use("needS", x, true);
        }
    }

    // The first arguments of a call are checked once for all calls that share them, if they are closed. Here two
    // calls of functions with different types share one place in the table of those beginnings.
    [Fact]
    public void The_beginning_of_a_call_is_never_that_of_the_one_at_its_place()
    {
        var w = new World();
        ExprId s = w.Axiom("S", w.A.Sort(w.Levels.Literal(1))), a = w.Axiom("a", w.T);
        w.Axiom("f", w.Pi(w.T, w.Pi(w.T, w.Pi(s, w.T))));
        w.Axiom("g", w.Pi(w.T, w.Pi(w.T, w.Pi(w.T, w.T))));
        ValueChecker checker = w.Another();
        uint size = (uint)((Array)typeof(ValueChecker).GetField("_closedPrefixes", Hidden)!.GetValue(checker)!).Length;
        ExprId f = w.App(w.C("f"), a, a), g = w.App(w.C("g"), a), filler = w.T;
        do filler = w.App(filler, w.T); while (((uint)filler.Value + TermNodes.Step) % size != (uint)f.Value % size);
        g = w.App(g, a);
        Assert.Equal((uint)f.Value % size, (uint)g.Value % size);
        int order = 100;
        void Use(ExprId function, ExprId variable, bool right)
        {
            void Do() => w.Check(checker, w.Pi(variable, w.T), w.Lam(variable, w.App(function, w.A.BVar(0))), order++, int.MaxValue);
            if (right) Do();
            else Assert.Throws<TypeCheckException>(Do);
        }
        for (int turn = 0; turn < 2; turn++)
        {
            Use(f, s, true);
            Use(g, s, false);
            Use(f, s, true);
            Use(g, w.T, true);
            Use(f, w.T, false);
            Use(g, w.T, true);
        }
    }

    // The types of the later arguments name the first ones, each its own.
    [Fact]
    public void The_beginning_of_a_call_keeps_its_arguments_in_order()
    {
        var w = new World();
        ExprId a = w.Axiom("a", w.T), b = w.Axiom("b", w.T), c = w.Axiom("c", w.T);
        w.Axiom("P", w.Pi(w.T, w.A.Sort(w.Levels.Literal(1))));
        ExprId P(ExprId of) => w.App(w.C("P"), of);
        w.Axiom("g", w.Pi(w.T, w.Pi(w.T, w.Pi(w.T, w.Pi(P(w.A.BVar(2)), w.Pi(P(w.A.BVar(2)), w.Pi(P(w.A.BVar(2)), w.T)))))));
        foreach (string name in new[] { "same", "other" }) w.Axiom(name, w.Pi(w.T, w.Pi(P(w.A.BVar(0)), P(w.A.BVar(1)))));
        ExprId begin = w.App(w.C("g"), a, b, c), type = w.Pi(P(a), w.Pi(P(b), w.Pi(P(c), w.T)));
        ValueChecker checker = w.Another();
        int order = 100;
        void Use(params ExprId[] rest) => w.Check(checker, type, w.Lam(P(a), w.Lam(P(b), w.Lam(P(c), w.App(begin, rest)))), order++, int.MaxValue);
        (ExprId x, ExprId y, ExprId z) = (w.A.BVar(2), w.A.BVar(1), w.A.BVar(0));
        Use(x, y, z);
        foreach (string name in new[] { "same", "other" })
        {
            Use(w.App(w.C(name), a, x), y, z);
            Use(x, w.App(w.C(name), b, y), z);
            Use(x, y, w.App(w.C(name), c, z));
            Assert.Throws<TypeCheckException>(() => Use(z, w.App(w.C(name), b, y), x));
            Assert.Throws<TypeCheckException>(() => Use(w.App(w.C(name), b, y), x, z));
        }
    }

    // One level under two substitutions that share one place in the table of worked-out levels.
    [Fact]
    public void A_level_is_never_that_of_the_substitution_at_its_place()
    {
        var w = new World();
        ValueChecker checker = w.Another();
        ValueStore store = checker.StoreForTesting;
        LevelId one = w.Levels.Literal(1), written = w.Levels.Max(w.L("u"), one);
        AtOnePlace(Table(store, "_lvlSubstSlots"), i =>
        {
            LevelId value = w.L("p" + i);
            uint sub = Sub(w, store, "u", value);
            return (sub, (uint)written.Value, (Sub: sub, Value: value));
        }, x => Assert.Equal(w.Levels.Normalize(w.Levels.Max(x.Value, one)), Run(checker, "EvalLevelNormal", written, x.Sub)));
    }

    // A call whose value nobody asked for leaves its first arguments without values. The next one may need them.
    [Fact]
    public void The_beginning_of_a_call_has_values_when_they_are_needed()
    {
        var w = new World();
        ExprId a = w.Axiom("a", w.T), b = w.Axiom("b", w.T);
        w.Axiom("f", w.Pi(w.T, w.Pi(w.T, w.Pi(w.T, w.T))));
        w.Axiom("P", w.Pi(w.T, w.A.Sort(w.Levels.Literal(1))));
        // take : (t : T) -> P t -> T
        w.Axiom("take", w.Pi(w.T, w.Pi(w.App(w.C("P"), w.A.BVar(0)), w.T)));
        ValueChecker checker = w.Another();
        int order = 100;
        ExprId Call(ExprId first, uint variable) => w.App(w.C("f"), first, b, w.A.BVar(variable));
        for (int turn = 0; turn < 2; turn++)
        {
            foreach (ExprId first in new[] { a, b }) w.Check(checker, w.Pi(w.T, w.T), w.Lam(w.T, Call(first, 0)), order++, int.MaxValue);
            foreach (ExprId given in new[] { a, b })
                foreach (ExprId wanted in new[] { a, b })
                {
                    ExprId domain = w.App(w.C("P"), Call(wanted, 0));
                    void Do() => w.Check(checker, w.Pi(w.T, w.Pi(domain, w.T)),
                        w.Lam(w.T, w.Lam(domain, w.App(w.C("take"), Call(given, 1), w.A.BVar(0)))), order++, int.MaxValue);
                    if (given == wanted) Do();
                    else Assert.Throws<TypeCheckException>(Do);
                }
        }
    }

    private static readonly Func<uint, uint, uint> Hash =
        typeof(ValueStore).GetMethod("Hash2", Hidden, [typeof(uint), typeof(uint)])!.CreateDelegate<Func<uint, uint, uint>>();

    // Makes questions until twenty pairs have two keys at one place of a table, and asks each pair in turns.
    private static void AtOnePlace<T>(Array table, Func<int, (uint A, uint B, T Question)> make, Action<T> ask)
    {
        var places = new Dictionary<uint, T>();
        int pairs = 0;
        for (int i = 0; i < 1_000_000 && pairs < 20; i++)
        {
            (uint a, uint b, T question) = make(i);
            uint place = Hash(a, b) % (uint)table.Length;
            if (places.TryAdd(place, question)) continue;
            pairs++;
            foreach (T each in new[] { places[place], question, places[place], question }) ask(each);
        }
        Assert.Equal(20, pairs);
    }

    [Fact]
    public void A_closed_value_is_never_that_of_the_term_or_the_substitution_at_its_place()
    {
        var w = new World();
        ExprId a = w.C("a"), term = w.App(w.C("k", w.L("u")), a);
        ValueChecker checker = w.Another();
        ValueStore store = checker.StoreForTesting;
        uint Value(ExprId asked, uint sub) => (uint)Run(checker, "Eval", asked, ValueStore.EmptyEnv, sub)!;
        AtOnePlace(Table(store, "_evalClosedSlots"), i =>
        {
            LevelId level = w.L("p" + i);
            uint sub = Sub(w, store, "u", level);
            return ((uint)term.Value, sub, (Sub: sub, Level: level));
        }, x => Assert.Equal([x.Level], store.LevelListSpan(store.Nodes[store.Nodes[Value(term, x.Sub)].A].B).ToArray()));

        ExprId[] constants = [.. Enumerable.Range(0, 1000).Select(i => w.C("c" + i))];
        AtOnePlace(Table(store, "_evalClosedSlots"), i =>
        {
            ExprId f = constants[i % 1000], x = constants[i / 1000], app = w.App(f, x);
            return ((uint)app.Value, ValueStore.EmptySub, (App: app, Function: f, Argument: x));
        }, x =>
        {
            ValNode app = store.Nodes[Value(x.App, ValueStore.EmptySub)];
            Assert.Equal(Value(x.Function, ValueStore.EmptySub), app.A);
            Assert.Equal([Value(x.Argument, ValueStore.EmptySub)], store.SpinePool.AsSpan((int)app.B, (int)app.C).ToArray());
        });
    }

    // The head of a plan is looked up by its level list and then by its name and the levels found.
    [Fact]
    public void The_head_of_a_plan_is_never_that_of_the_one_at_its_place()
    {
        var w = new World();
        LevelId u = w.L("u"), value = w.L("value");
        ValueChecker checker = w.Another();
        ValueStore store = checker.StoreForTesting;
        uint one = Sub(w, store, "u", value), levels = store.InternLevelList([value]);
        void Ask(string name, LevelId[] written, uint sub, LevelId[] expected)
        {
            // The first normal form of a level takes steps, and a direct call has none.
            foreach (LevelId level in expected) w.Levels.Normalize(level);
            ValNode node = store.Nodes[(uint)Run(checker, "EvalPlanConstSlow", w.C(name, written), sub)!];
            Assert.Equal((ValKind.NeuConst, (uint)w.N(name).Value), (node.Kind, node.A));
            Assert.Equal(expected, store.LevelListSpan(node.B).ToArray());
        }
        // Two level lists under one substitution.
        AtOnePlace(Table(store, "_lvlListSubstSlots"), i =>
        {
            LevelId other = w.L("p" + i);
            return (one, w.A[w.C("c", u, other)].B, other);
        }, x => Ask("c", [u, x], one, [value, x]));
        // Two names at one list of levels.
        AtOnePlace(Table(store, "_constPolySlots"), i => ((uint)w.N("n" + i).Value, levels, i), i => Ask("n" + i, [u], one, [value]));
        // One name at two lists of levels. Another constant first, so that the lists are known.
        AtOnePlace(Table(store, "_constPolySlots"), i =>
        {
            LevelId level = w.L("p" + i);
            return ((uint)w.N("c").Value, store.InternLevelList([level]), (Sub: Sub(w, store, "u", level), Level: level));
        }, x =>
        {
            Ask("d", [u], x.Sub, [x.Level]);
            Ask("c", [u], x.Sub, [x.Level]);
        });
    }

    [Fact]
    public void The_head_of_a_plan_is_the_constant_at_the_levels_of_the_substitution()
    {
        var w = new World();
        LevelId u = w.L("u"), v = w.L("v");
        (string Name, LevelId[] Levels)[] written = [("c", [u]), ("c", [v]), ("d", [u]), ("d", [u, v]), ("c", [v, u]), ("e", [w.Levels.Max(u, v), u])];
        ValueChecker checker = w.Another();
        for (int session = 0; session < 3; session++)
        {
            ValueStore store = checker.StoreForTesting;
            // Every session numbers its values differently, so an answer from an earlier one shows.
            for (uint i = 0; i < 100 * session; i++) store.MkMVar(i);
            var known = new Dictionary<(int, uint), uint>();
            for (int turn = 0; turn < 2; turn++)
                for (int i = 0; i < 900; i++)
                {
                    LevelId first = w.Levels.Literal(session + i % 30), second = w.Levels.Literal(session + i / 30);
                    uint sub = Sub(w, store, "u v", first, second);
                    foreach ((string name, LevelId[] levels) in written)
                    {
                        // First, because a level that is brought into normal form for the first time takes steps, and a direct call has none.
                        LevelId[] expected = [.. levels.Select(l => w.Levels.Normalize(w.Levels.InstantiateParams(l, w.Ns("u v"), [first, second])))];
                        uint value = (uint)Run(checker, "EvalPlanConstSlow", w.C(name, levels), sub)!;
                        ValNode node = store.Nodes[value];
                        Assert.Equal((ValKind.NeuConst, (uint)w.N(name).Value), (node.Kind, node.A));
                        Assert.Equal(expected, store.LevelListSpan(node.B).ToArray());
                        // One constant at one list of levels is one value, whoever asks for it.
                        if (!known.TryAdd(((int)node.A, node.B), value)) Assert.Equal(known[((int)node.A, node.B)], value);
                        Assert.Equal(value, store.MkConst(w.N(name), node.B));
                    }
                }
            Run(checker, "ResetSessionStore");
        }
    }

    // The table of calls has 131,072 places.
    [Fact]
    public void A_call_is_found_by_its_function_and_its_number_of_arguments()
    {
        var w = new World();
        ExprId Function(int binders, ExprId body) { for (int i = 0; i < binders; i++) body = w.Lam(w.T, body); return body; }
        ValueChecker checker = w.Another();
        var slots = (Array)typeof(ValueChecker).GetField("_calls", Hidden)!.GetValue(checker)!;
        ExprId one = Function(3, w.A.BVar(1)), other;
        ExprId filler = w.T;
        uint place = (uint)one.Value % (uint)slots.Length;
        do { filler = w.App(filler, w.T); other = Function(1, w.App(filler, w.A.BVar(0))); }
        while ((uint)other.Value % (uint)slots.Length != place);
        (ExprId, int) Read(ExprId source, int arity)
        {
            object code = Run(checker, "Call", source, arity)!;
            return ((ExprId)code.GetType().GetField("Body", Hidden)!.GetValue(code)!, (int)code.GetType().GetField("Count", Hidden)!.GetValue(code)!);
        }
        for (int turn = 0; turn < 2; turn++)
            for (int arity = 1; arity <= 4; arity++)
                foreach (ExprId asked in new[] { one, other, one })
                {
                    ExprId body = asked;
                    int count = 0;
                    for (; count < arity && w.A.Kind(body) == ExprKind.Lam; count++) body = w.A.BindingBody(body);
                    Assert.Equal((body, count), Read(asked, arity));
                }
    }

    // A substitution holds its first three parameters in line. The others are looked up in its list.
    [Theory]
    [InlineData(1)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(6)]
    [InlineData(9)]
    public void A_level_takes_the_value_of_its_parameter_wherever_it_stands(int parameters)
    {
        var w = new World();
        string names = string.Join(' ', Enumerable.Range(0, parameters).Select(i => "u" + i));
        ValueChecker checker = w.Another();
        ValueStore store = checker.StoreForTesting;
        LevelId a = w.L("a"), b = w.L("b");
        LevelId[] pool = [LevelArena.Zero, w.Levels.Literal(2), a, w.Levels.Succ(b), w.Levels.Normalize(w.Levels.Max(a, b)), w.Levels.Normalize(w.Levels.Max(w.Levels.Succ(a), b)), b, w.Levels.Literal(1)];
        // One name more than there are parameters: that one stays as it is.
        var written = new List<LevelId>();
        for (int i = 0; i <= parameters; i++)
        {
            LevelId p = w.L("u" + i);
            written.AddRange([p, w.Levels.Succ(p), w.Levels.Succ(w.Levels.Succ(p)), w.Levels.Max(p, w.L("u0")), w.Levels.IMax(w.L("u0"), p)]);
        }
        for (int turn = 0; turn < 8; turn++)
        {
            LevelId[] values = [.. Enumerable.Range(0, parameters).Select(i => pool[(i * 3 + turn) % pool.Length])];
            uint sub = Sub(w, store, names, values);
            LevelId[] expected = [.. written.Select(l => w.Levels.Normalize(w.Levels.InstantiateParams(l, w.Ns(names), values)))];
            for (int i = 0; i < written.Count; i++)
            {
                Assert.Equal(expected[i], Run(checker, "EvalLevelNormal", written[i], sub));
                Assert.Equal(true, Run(checker, "MatchesSortLevel", (uint)expected[i].Value, written[i], sub));
                Assert.Equal(false, Run(checker, "MatchesSortLevel", (uint)w.Levels.Literal(7).Value, written[i], sub));
            }
            for (int length = 1; length <= 5; length++)
                for (int start = 0; start + length <= written.Count; start++)
                {
                    uint list = w.A[w.C("c", [.. written.Skip(start).Take(length)])].B;
                    Assert.Equal(expected[start..(start + length)], store.LevelListSpan((uint)Run(checker, "SubstituteList", list, sub)!).ToArray());
                }
        }
    }

    // A pattern with a constant among its parts takes that constant and no other.
    [Fact]
    public void A_domain_with_constants_among_its_arguments_is_matched_at_each_of_them()
    {
        var w = new World();
        ExprId type = w.A.Sort(w.Levels.Literal(1));
        w.Axiom("F", w.Pi(w.T, w.Pi(w.T, w.Pi(w.T, type))));
        foreach (string name in new[] { "a", "b", "c" }) w.Axiom(name, w.T);
        // The domain needs the first argument, so it is a pattern and no closed term.
        w.Axiom("take", w.Pi(w.T, w.Pi(w.App(w.C("F"), w.C("a"), w.A.BVar(0), w.C("b")), w.T)));
        int made = 0;
        foreach (string x in new[] { "a", "b", "c" })
            foreach (string y in new[] { "a", "b", "c" })
                foreach (string z in new[] { "a", "b", "c" }) w.Axiom("f" + x + y + z, w.App(w.C("F"), w.C(x), w.C(y), w.C(z)));
        w.Axiom("open", w.Pi(w.T, w.App(w.C("F"), w.A.BVar(0), w.C("a"), w.C("b"))));
        void Use(ExprId type, ExprId term) => w.Tc.AddDeclaration(ConstantKind.Definition, w.N("use" + made++), [], type, term);
        for (int turn = 0; turn < 4; turn++)
        {
            foreach (string x in new[] { "a", "b", "c" })
                foreach (string y in new[] { "a", "b", "c" })
                    foreach (string z in new[] { "a", "b", "c" })
                        foreach (string given in new[] { "a", "b", "c" })
                        {
                            ExprId call = w.App(w.C("take"), w.C(given), w.C("f" + x + y + z));
                            if (x == "a" && z == "b" && y == given) Use(w.T, call);
                            else Assert.Throws<TypeCheckException>(() => Use(w.T, call));
                        }
            // A variable in the place of the constant is refused as well.
            Use(w.T, w.App(w.C("take"), w.C("a"), w.App(w.C("open"), w.C("a"))));
            ExprId variable = w.Lam(w.T, w.App(w.C("take"), w.C("a"), w.App(w.C("open"), w.A.BVar(0))));
            Assert.Throws<TypeCheckException>(() => Use(w.Pi(w.T, w.T), variable));
        }
    }

    [Fact]
    public void Values_of_two_words_are_told_apart_by_kind_and_both_words()
    {
        var w = new World();
        ValueStore store = w.Another().StoreForTesting;
        uint[] some = [.. Enumerable.Range(0, 120).Select(i => store.MkConstMono(w.N("c" + i)))];
        var known = new Dictionary<uint, (ValKind, uint, uint)>();
        void Note(uint id, ValKind kind, uint a, uint b)
        {
            ValNode node = store.Nodes[id];
            Assert.Equal((kind, a, b), (node.Kind, node.A, node.B));
            if (!known.TryAdd(id, (kind, a, b))) Assert.Equal(known[id], (kind, a, b));
        }
        for (int turn = 0; turn < 2; turn++)
        {
            foreach (uint a in some)
                foreach (uint b in some) Note(store.MkForallConst(a, b), ValKind.ForallConst, a, b);
            for (uint i = 0; i < 3000; i++) Note(store.MkMVar(i), ValKind.NeuMVar, i, 0);
        }
        Assert.Equal(some.Length * some.Length + 3000, known.Count);
    }

    // A fork remembers the normal forms it found for the levels of its parent. They have to be those that an
    // arena finds which is no fork, at the first question and at every later one.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_fork_gives_every_level_of_its_parent_its_own_normal_form(bool reusable)
    {
        var names = new NameTable();
        LevelId[] Build(LevelArena arena)
        {
            var all = new List<LevelId> { LevelArena.Zero, arena.Literal(1), arena.Literal(2) };
            foreach (string name in new[] { "u", "v", "w" }) all.Add(arena.Param(names.FromParts(name)));
            for (int i = 0; i < 6; i++) all.Add(arena.Succ(all[i]));
            for (int i = 0; i < 12; i++)
                for (int j = 0; j < 12; j++) { all.Add(arena.Max(all[i], all[j])); all.Add(arena.IMax(all[j], all[i])); }
            for (int i = 20; i < 120; i++) all.Add(arena.Max(arena.Succ(all[i]), all[140 - i]));
            return [.. all];
        }
        var alone = new LevelArena();
        string[] expected = [.. Build(alone).Select(l => alone.Format(alone.Normalize(l), names))];
        Assert.True(expected.Distinct().Count() > 60);
        var parent = new LevelArena();
        LevelId[] levels = Build(parent);
        for (int round = 0; round < 2; round++)
        {
            parent.Freeze();
            LevelArena fork = reusable ? parent.ForkReusable() : parent.Fork();
            for (int turn = 0; turn < 3; turn++)
                Assert.Equal(expected, levels.Select(l => fork.Format(fork.Normalize(l), names)));
            LevelId own = fork.Max(fork.Param(names.FromParts("own")), levels[5]);
            Assert.Equal(fork.Normalize(own), fork.Normalize(fork.Max(own, own)));
            parent.Thaw();
        }
    }

    // What lies at the first place may have the same hash and still be another value, or the same words and be
    // of another kind. Neither can be waited for, so the wrong value is put there.
    [Fact]
    public void A_value_of_two_words_at_the_first_place_is_compared_in_full()
    {
        var w = new World();
        ValueStore store = w.Another().StoreForTesting;
        uint[] some = [.. Enumerable.Range(0, 40).Select(i => store.MkConstMono(w.N("c" + i)))];
        Array table = Table(store, "_valSlots");
        Type entry = table.GetType().GetElementType()!;
        System.Reflection.FieldInfo hashOf = entry.GetField("Hash")!, idOf = entry.GetField("Id")!;
        uint HashOf(ValKind kind, uint a, uint b) => (uint)typeof(ValueStore).GetMethod("KindHash", Hidden)!
            .Invoke(null, [kind, System.Numerics.BitOperations.Crc32C(ValueStore.StartHash((uint)kind, a), b)])!;
        void Check(uint impostor, uint a, uint b, bool sameHash)
        {
            uint hash = HashOf(ValKind.ForallConst, a, b);
            object slot = Activator.CreateInstance(entry)!;
            hashOf.SetValue(slot, sameHash ? hash : hash ^ (1u << 26));
            idOf.SetValue(slot, impostor);
            table.SetValue(slot, (int)(hash & (uint)(table.Length - 1)));
            for (int turn = 0; turn < 2; turn++)
            {
                uint found = store.MkForallConst(a, b);
                ValNode node = store.Nodes[found];
                Assert.NotEqual(impostor, found);
                Assert.Equal((ValKind.ForallConst, a, b), (node.Kind, node.A, node.B));
            }
        }
        for (int i = 0; i + 3 < some.Length; i += 4)
        {
            (uint a, uint b, uint c, uint d) = (some[i], some[i + 1], some[i + 2], some[i + 3]);
            Check(store.MkForallConst(a, b), a, c, true);
            Check(store.MkForallConst(b, d), c, d, true);
            // An unknown with the number of a value, followed by nothing.
            Check(store.MkMVar(d), d, 0, false);
        }
    }

    [Theory]
    [InlineData(0, 1024, false)]
    [InlineData(511, 1024, false)]
    [InlineData(512, 1024, true)]
    [InlineData(1024, 1024, true)]
    [InlineData(1 << 28, 1 << 30, false)]
    [InlineData((1 << 20) - 1, 1 << 21, false)]
    [InlineData(1 << 20, 1 << 21, true)]
    [InlineData(int.MaxValue, int.MaxValue, false)]
    public void A_table_grows_when_half_of_it_is_used_and_it_still_can(int count, int slots, bool grows)
        => Assert.Equal(grows, typeof(ValueStore).GetMethod("NeedsGrowth", Hidden)!.Invoke(null, [count, slots]));
}
