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
/// The check of an application keeps few values over the calls it makes and reads the rest again:
/// the node of the spine, the node of an argument, its share of the argument buffer and the
/// judgment of a term under another list of universe parameters. Terms of a loaded file and terms
/// made later take different forms of it. Every answer here is compared with the reference checker.
/// </summary>
public sealed class ApplicationFrameTests
{
    internal sealed class World
    {
        private readonly bool _loaded;
        private int _next;
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(bool loaded)
        {
            _loaded = loaded;
            Arena = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            if (loaded) Arena.BeginBulkLoad();
        }

        public ValueChecker Checker => Tc.ValueCheckerForTesting!;
        public NameId N(string s) => Names.FromParts(s);
        public LevelId P(string s) => Levels.Param(N(s));
        public ExprId Sort(LevelId level) => Arena.Sort(level);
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

        public void Axiom(string name, ExprId type, params string[] parameters)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), Array.ConvertAll(parameters, N), type, null);

        private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        public void Set(string field, object? value) => new CheckerMember(field).SetValue(Checker, value);
        public object? Get(string field) => new CheckerMember(field).GetValue(Checker);
        public int Place(string name) => Env.Find(N(name))!.Order;

        public object? Call(string method, Type[] types, params object?[] arguments)
        {
            try { return typeof(ValueChecker).GetMethod(method, Hidden, types)!.Invoke(Checker, arguments); }
            catch (TargetInvocationException e) when (e.InnerException is not null) { throw e.InnerException; }
        }

        /// <summary>The inner check alone, in the session as it stands, without the walk over all levels before it.</summary>
        public uint Infer(ExprId term, string parameters)
        {
            NameId[] names = [.. parameters.Select(c => N(c.ToString()))];
            Set("_currentLevelParams", names);
            Set("_currentUParamSetId", Call("InternUParamSet", [typeof(NameId[])], (object)names));
            Set("_depth", 0u);
#if DIESIS_PLACES
            Set("_absentRead", false);
#endif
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

    private static ExprId Repeat(int count, ExprId body, Func<ExprId, ExprId> wrap)
    {
        for (int i = 0; i < count; i++) body = wrap(body);
        return body;
    }

    // Applications of every kind the frame tells apart, by a fixed sequence of choices: open and
    // closed, with and without a closed prefix, partial, of a bound function, with lambdas as
    // arguments, over two types and three lists of parameters.
    [Theory]
    [InlineData(false, 1)]
    [InlineData(false, 2)]
    [InlineData(true, 3)]
    [InlineData(true, 4)]
    [InlineData(true, 5)]
    public void Random_applications_get_the_answer_of_the_reference(bool loaded, int seed)
    {
        var w = new World(loaded);
        var random = new Random(seed);
        LevelId one = w.Levels.Literal(1);
        ExprId a = w.C("A"), b = w.C("B"), type = w.Sort(one);
        ExprId arrow = w.Pi(a, a);
        LevelId[] levels = [LevelArena.Zero, w.P("u"), w.P("v"), w.Levels.Max(w.P("u"), w.P("v"))];
        ExprId Level(ExprId t, string name) => w.C(name, levels[random.Next(levels.Length)]);

        // Under (x y : A) (z : B) (g : A -> A).
        ExprId Leaf(int extra) => random.Next(9) switch
        {
            0 or 1 => w.V(3 + extra), 2 or 3 => w.V(2 + extra), 4 => w.V(random.Next(5) == 0 ? 1 + extra : 3 + extra),
            5 or 6 => w.C("a"), 7 => w.C(random.Next(5) == 0 ? "b" : "a"), _ => w.App(Level(a, "id"), a, w.C("a")),
        };
        ExprId Term(int depth, int extra)
        {
            if (depth == 0) return Leaf(extra);
            ExprId T() => Term(random.Next(depth), extra);
            ExprId L() => random.Next(3) == 0 ? w.V(extra) : w.Lam(random.Next(12) == 0 ? b : a, Term(random.Next(depth), extra + 1));
            return random.Next(8) switch
            {
                0 => w.App(Level(a, "id"), random.Next(12) == 0 ? b : a, T()),
                1 => w.App(Level(a, "six"), T(), T(), T(), T(), T(), T()),
                2 => w.App(w.C("map"), L(), T()),
                3 => w.App(w.V(extra), T()),
                4 => w.App(w.App(w.C("map"), w.App(w.C("add"), w.C("a"))), T()),
                5 => w.App(w.C("add"), T(), T()),
                6 => w.App(w.C("add"), T()) is var part && random.Next(6) == 0 ? part : w.App(w.C("map"), part, T()),
                _ => w.App(w.Lam(a, w.App(w.C("add"), w.V(0), w.V(3 + extra))), T()),
            };
        }
        ExprId[] bodies = [.. Enumerable.Range(0, 120).Select(i => Term(1 + i % 5, 0))];
        ExprId goal = w.Pi(a, w.Pi(a, w.Pi(b, w.Pi(arrow, a))));
        ExprId[] values = [.. bodies.Select(t => w.Lam(a, w.Lam(a, w.Lam(b, w.Lam(arrow, t)))))];
        ExprId idType = w.Pi(w.Sort(one), w.Pi(w.V(0), w.V(1)));
        ExprId addType = w.Pi(a, arrow), mapType = w.Pi(arrow, arrow), sixType = Repeat(6, a, t => w.Pi(a, t));
        w.EndLoad(values);

        w.Axiom("A", type);
        w.Axiom("B", type);
        w.Axiom("a", a);
        w.Axiom("b", b);
        w.Axiom("id", idType, "u");
        w.Axiom("add", addType);
        w.Axiom("map", mapType);
        w.Axiom("six", sixType, "u");
        int accepted = 0, refused = 0;
        foreach (ExprId value in values)
            foreach (string[] list in new string[][] { ["u", "v"], ["v"], ["v", "w", "u"], [] })
                if (w.Accepts(goal, value, list)) accepted++;
                else refused++;
        Assert.True(accepted > 60, $"{accepted} accepted");
        Assert.True(refused > 60, $"{refused} refused");
    }

    private static readonly int[] WrongPlaces = [0, 1, 21, 22, 45, 67, 88, 89];

    // The outer applications hold arguments while the inner ones make the buffer longer.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_arguments_of_outer_applications_survive_a_longer_buffer(bool loaded)
    {
        var w = new World(loaded);
        const int Depth = 90;
        ExprId a = w.C("A"), b = w.C("B"), type = w.Sort(w.Levels.Literal(1));
        // m : A -> B -> A -> A -> B -> A, each argument of a type of its own place.
        ExprId Nest(int depth, int wrongAt)
        {
            ExprId term = w.V(2);
            for (int i = 0; i < depth; i++)
                term = i == wrongAt ? w.App(w.C("m"), w.V(2), w.V(0), term, w.V(0), w.V(0)) : w.App(w.C("m"), w.V(2), w.V(0), term, w.V(1), w.V(0));
            return w.Lam(a, w.Lam(a, w.Lam(b, term)));
        }
        ExprId good = Nest(Depth, -1);
        ExprId[] bad = [.. WrongPlaces.Select(at => Nest(Depth, at))];
        ExprId goal = w.Pi(a, w.Pi(a, w.Pi(b, a)));
        ExprId mType = w.Pi(a, w.Pi(b, w.Pi(a, w.Pi(a, w.Pi(b, a)))));
        w.EndLoad([good, .. bad]);
        w.Axiom("A", type);
        w.Axiom("B", type);
        w.Axiom("m", mType);
        FieldInfo buffer = typeof(ValueChecker).GetField("_inferArgBuf", BindingFlags.Instance | BindingFlags.NonPublic)!;
        FieldInfo top = typeof(ValueChecker).GetField("_inferArgTop", BindingFlags.Instance | BindingFlags.NonPublic)!;
        for (int i = 0; i < bad.Length; i++)
        {
            // Start each round with the first buffer, so that each of them has to make it longer.
            buffer.SetValue(w.Checker, new ExprId[1024]);
            Assert.False(w.Accepts(goal, bad[i]));
            Assert.Equal(0, top.GetValue(w.Checker));
        }
        buffer.SetValue(w.Checker, new ExprId[1024]);
        w.Checker.InvalidateSession();
        Assert.True(w.Accepts(goal, good));
        Assert.True(((Array)buffer.GetValue(w.Checker)!).Length > 1024);
        Assert.Equal(0, top.GetValue(w.Checker));
    }

    // 32 arguments fit in one frame. The spine is walked from the last argument, with a closed
    // prefix at any place of it, known or not, that serves or does not.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Long_spines_and_their_closed_prefixes(bool loaded)
    {
        var w = new World(loaded);
        ExprId a = w.C("A"), b = w.C("B"), type = w.Sort(w.Levels.Literal(1));
        var cases = new List<(ExprId Goal, ExprId Value, bool Good)>();
        var types = new Dictionary<int, ExprId>();
        foreach (int arity in new[] { 2, 6, 31, 32, 33, 40 })
        {
            // w_n : A^(n-1) -> B -> A
            types[arity] = Repeat(arity - 1, w.Pi(b, a), t => w.Pi(a, t));
            foreach (int closed in new[] { 0, 1, arity / 2, arity - 1 })
                foreach (int wrong in new[] { -1, 0, closed, arity - 1 })
                {
                    ExprId term = w.C("w" + arity);
                    for (int i = 0; i < arity; i++)
                    {
                        bool last = (i == arity - 1) != (i == wrong);
                        term = w.App(term, i < closed ? w.C(last ? "b" : "a") : w.V(last ? 0 : 1));
                    }
                    cases.Add((w.Pi(a, w.Pi(b, a)), w.Lam(a, w.Lam(b, term)), wrong < 0));
                    // The same with a closed root.
                    ExprId whole = w.C("w" + arity);
                    for (int i = 0; i < arity; i++) whole = w.App(whole, w.C((i == arity - 1) != (i == wrong) ? "b" : "a"));
                    cases.Add((a, whole, wrong < 0));
                }
        }
        w.EndLoad([.. cases.Select(c => c.Value)]);
        w.Axiom("A", type);
        w.Axiom("B", type);
        w.Axiom("a", a);
        w.Axiom("b", b);
        foreach (var (arity, t) in types) w.Axiom("w" + arity, t);
        for (int round = 0; round < 2; round++)
            foreach (var (goal, value, good) in cases)
                Assert.Equal(good, w.Accepts(goal, value));
    }

    // The head of a closed prefix has levels, and the types of the arguments after the prefix
    // depend on them. A prefix whose head has no telescope gives its type alone.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_levels_and_the_type_of_a_closed_prefix_are_kept(bool loaded)
    {
        var w = new World(loaded);
        LevelId one = w.Levels.Literal(1), two = w.Levels.Literal(2), three = w.Levels.Literal(3);
        ExprId a = w.C("A"), b = w.C("B"), type = w.Sort(one);
        // s.{u} : A -> Sort (u+1) -> A -> A
        ExprId sType = w.Pi(a, w.Pi(w.Sort(w.Levels.Succ(w.P("u"))), w.Pi(a, a)));
        // f : F, F := A -> A -> A, where the type of f shows no binder
        ExprId fBody = w.Pi(a, w.Pi(a, a));
        ExprId S(LevelId level, ExprId t, int last) => w.App(w.App(w.C("s", level), w.C("a")), t, w.V(last));
        (ExprId Value, bool Good)[] cases =
        [
            (S(one, type, 1), true), (S(LevelArena.Zero, type, 1), false), (S(two, w.Sort(two), 1), true), (S(two, type, 1), false),
            (S(one, w.Sort(two), 1), false), (S(one, type, 0), false), (S(LevelArena.Zero, a, 1), true), (S(one, a, 1), false),
            (w.App(w.App(w.C("f"), w.C("a")), w.V(1)), true), (w.App(w.App(w.C("f"), w.C("a")), w.V(0)), false),
            (w.App(w.App(w.C("f"), w.C("b")), w.V(1)), false), (w.App(w.App(w.C("f"), w.C("a")), w.V(1), w.V(1)), false),
            (w.App(w.App(w.C("g"), w.C("b")), w.V(0)), true), (w.App(w.App(w.C("g"), w.C("b")), w.V(1)), false),
        ];
        ExprId goal = w.Pi(a, w.Pi(b, a));
        cases = [.. cases.Select(c => (w.Lam(a, w.Lam(b, c.Value)), c.Good))];
        ExprId gBody = w.Pi(b, w.Pi(b, a)), fName = w.C("F"), gName = w.C("G");
        w.EndLoad([.. cases.Select(c => c.Value)]);
        w.Axiom("A", type);
        w.Axiom("B", type);
        w.Axiom("a", a);
        w.Axiom("b", b);
        w.Axiom("s", sType, "u");
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("F"), [], type, fBody);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("G"), [], type, gBody);
        w.Axiom("f", fName);
        w.Axiom("g", gName);
        for (int round = 0; round < 3; round++)
            foreach (var (value, good) in cases)
                Assert.Equal(good, w.Accepts(goal, value));
        foreach (var (value, good) in cases.Reverse())
            Assert.Equal(good, w.Accepts(goal, value));
    }

    // The domain Sort (u+1) is compared with the sort of the argument at the level given for u.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_successor_domain_takes_the_successor_alone(bool loaded)
    {
        var w = new World(loaded);
        ExprId a = w.C("A"), type = w.Sort(w.Levels.Literal(1));
        LevelId u = w.P("u"), v = w.P("v");
        LevelId[] levels = [LevelArena.Zero, w.Levels.Literal(1), w.Levels.Literal(2), u, v, w.Levels.Succ(u), w.Levels.Max(u, v),
            w.Levels.Max(w.Levels.Succ(u), v), w.Levels.Succ(w.Levels.Max(u, v)), w.Levels.Max(w.Levels.Succ(u), w.Levels.Succ(v)), w.Levels.IMax(u, v)];
        // t.{u} : Sort (u+1) -> A -> A, under (x : A). The argument is Sort l, of type Sort (l+1).
        ExprId tType = w.Pi(w.Sort(w.Levels.Succ(u)), w.Pi(a, a));
        var cases = new List<(LevelId Given, LevelId Written, ExprId Value)>();
        foreach (LevelId given in levels)
            foreach (LevelId written in levels)
                cases.Add((given, written, w.Lam(a, w.App(w.C("t", given), w.Sort(written), w.V(0)))));
        ExprId goal = w.Pi(a, a);
        w.EndLoad([.. cases.Select(c => c.Value)]);
        w.Axiom("A", type);
        w.Axiom("t", tType, "u");
        int good = 0;
        for (int round = 0; round < 2; round++)
            foreach (var (given, written, value) in cases)
                if (w.Accepts(goal, value, "u", "v")) good++;
        Assert.InRange(good, 2 * 8, 2 * 30);
    }

    // One judgment of an open term, made under one list and asked for under others, with and
    // without its value. It holds where every name of the term is declared.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_open_judgment_under_other_lists(bool loaded)
    {
        var w = new World(loaded);
        ExprId a = w.C("A"), type = w.Sort(w.Levels.Literal(1));
        // P : A -> Prop, r : (x : A) -> P x : its first argument is needed as a value.
        ExprId pType = w.Pi(a, w.Sort(LevelArena.Zero)), rType = w.Pi(a, w.App(w.C("P"), w.V(0)));
        ExprId kType = w.Pi(a, a), pairType = w.Pi(a, w.Pi(a, a));
        ExprId open = w.App(w.C("k", w.P("u")), w.V(0)), other = w.App(w.C("k", w.P("v")), w.V(0));
        ExprId twice = w.App(w.C("pair"), open, open);
        (ExprId Goal, ExprId Value, string Needs)[] cases =
        [
            (w.Pi(a, a), w.Lam(a, twice), "u"),
            (w.Pi(a, a), w.Lam(a, w.App(w.C("pair"), other, other)), "v"),
            (w.Pi(a, w.App(w.C("P"), open)), w.Lam(a, w.App(w.C("r"), open)), "u"),
            (w.Pi(a, w.App(w.C("P"), other)), w.Lam(a, w.App(w.C("r"), other)), "v"),
            (w.Pi(a, a), w.Lam(a, w.App(w.C("pair"), open, other)), "uv"),
        ];
        w.EndLoad([.. cases.Select(c => c.Value)]);
        w.Axiom("A", type);
        w.Axiom("P", pType);
        w.Axiom("r", rType);
        w.Axiom("k", kType, "a");
        w.Axiom("pair", pairType);
        foreach (string list in new[] { "uv", "u", "v", "", "wu", "wv", "w", "vwu", "u", "", "v", "uv" })
            foreach (var (goal, value, needs) in cases)
                Assert.Equal(needs.All(list.Contains), w.Accepts(goal, value, [.. list.Select(c => c.ToString())]));
    }

    // The judgment of k.{u} x is in the graph from the first question on. Every question has a head
    // of its own, so nothing but that judgment is known, and it is made under another list each time.
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void A_judgment_of_the_graph_needs_its_names_and_passes_on_its_order(bool loaded, bool value)
    {
        var w = new World(loaded);
        string[] lists = ["uv", "uvw", "v", "uw", "", "wuv", "vw", "u", "w", "vu", "xuv", "x"];
        ExprId a = w.C("A"), type = w.Sort(w.Levels.Literal(1));
        ExprId pType = w.Pi(a, w.Sort(LevelArena.Zero)), rType = w.Pi(a, w.App(w.C("P"), w.V(0))), sType = w.Pi(a, w.Pi(a, a)), kType = w.Pi(a, a);
        ExprId open = w.App(w.C("k", w.P("u")), w.V(0));
        ExprId first = w.Lam(a, w.App(w.C("r"), open));
        ExprId[] asks = [.. lists.Select((_, i) => w.Lam(a, value ? w.App(w.C("r" + i), open) : w.App(w.C("s" + i), open, w.V(0))))];
        w.EndLoad([first, .. asks]);
        w.Axiom("A", type);
        w.Axiom("P", pType);
        w.Axiom("r", rType);
        for (int i = 0; i < lists.Length; i++)
        {
            w.Axiom("r" + i, rType);
            w.Axiom("s" + i, sType);
        }
        w.Axiom("k", kType, "a");       // Its order is above that of all heads.
        w.Infer(first, "uv");
#if DIESIS_PLACES
        Assert.Equal(w.Place("k"), w.Get("_subtreeMaxOrder"));
#endif
        for (int i = 0; i < lists.Length; i++)
        {
            if (!lists[i].Contains('u'))
            {
                Assert.Throws<TypeCheckException>(() => w.Infer(asks[i], lists[i]));
                continue;
            }
            Assert.NotEqual(ValueStore.DummyVal, w.Infer(asks[i], lists[i]));
#if DIESIS_PLACES
            Assert.Equal(w.Place("k"), w.Get("_subtreeMaxOrder"));
#endif
        }
    }

    // f.{u} c is checked under two names. Under one of them its judgment does not serve, and the
    // walk goes on from the same node.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_closed_prefix_that_does_not_serve_is_walked_on(bool loaded)
    {
        var w = new World(loaded);
        ExprId a = w.C("A"), b = w.C("B"), type = w.Sort(w.Levels.Literal(1));
        ExprId prefix = w.App(w.C("f", w.P("u")), w.C("a")), fType = w.Pi(a, w.Pi(b, a));
        ExprId open = w.Lam(b, w.App(prefix, w.V(0))), good = w.App(prefix, w.C("b")), bad = w.App(prefix, w.C("a"));
        w.EndLoad(open, good, bad);
        w.Axiom("A", type);
        w.Axiom("B", type);
        w.Axiom("a", a);
        w.Axiom("b", b);
        w.Axiom("f", fType, "u");
        w.Infer(open, "ux");
        uint expected = w.Infer(w.C("a"), "ux");
        Assert.Equal(expected, w.Infer(good, "u"));
        Assert.Throws<TypeCheckException>(() => w.Infer(bad, "u"));
        Assert.Throws<TypeCheckException>(() => w.Infer(good, "x"));
    }

    // A head whose telescope is known is still a read of its declaration.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_known_head_that_must_not_be_read_ends_the_check(bool loaded)
    {
        var w = new World(loaded);
        ExprId a = w.C("A"), type = w.Sort(w.Levels.Literal(1)), sType = w.Pi(a, w.Pi(a, a)), kType = w.Pi(a, a);
        ExprId[] terms = [.. Enumerable.Range(0, 3).Select(i => w.Lam(a, w.App(w.C("k"), w.App(w.C("s" + i), w.V(0), w.V(0)))))];
        w.EndLoad(terms);
        w.Axiom("A", type);
        for (int i = 0; i < terms.Length; i++) w.Axiom("s" + i, sType);
        w.Axiom("k", kType);
        uint known = w.Infer(terms[0], "");
        var state = new byte[w.Place("k") + 1];
        state[w.Place("k")] = 2;
        w.Set("_checkState", state);
        w.Set("_readableState", (byte)0);
        Assert.Throws<InvalidOperationException>(() => w.Infer(terms[1], ""));
        state[w.Place("k")] = 0;
        Assert.Equal(known, w.Infer(terms[1], ""));
        w.Set("_checkState", null);
        Assert.Equal(known, w.Infer(terms[2], ""));
    }

    // Open applications inside each other, all of a loaded file, on a thread with little stack:
    // the check ends with its own refusal and not with the process.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Deep_open_arguments_end_at_the_limit_of_the_stack(bool loaded)
    {
        var w = new World(loaded);
        ExprId a = w.C("A"), type = w.Sort(w.Levels.Literal(1));
        ExprId deep = Repeat(60_000, w.V(0), t => w.App(w.C("k"), t));
        ExprId flat = w.Lam(a, w.App(w.C("k"), w.V(0)));
        ExprId value = w.Lam(a, deep), goal = w.Pi(a, a), kType = w.Pi(a, a);
        w.EndLoad(value);
        w.Axiom("A", type);
        w.Axiom("k", kType);
        Exception? thrown = null;
        var thread = new System.Threading.Thread(() => thrown = Record.Exception(
            () => w.Tc.AddDeclaration(ConstantKind.Definition, w.N("deep"), [], goal, value)), maxStackSize: 1 << 20);
        thread.Start();
        thread.Join();
        Assert.NotNull(thrown);
        Assert.False(w.Env.Contains(w.N("deep")));
        Assert.True(w.Accepts(goal, flat));
    }
}
