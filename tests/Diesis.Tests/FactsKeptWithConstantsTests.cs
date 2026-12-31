// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What is found out about a constant is kept with the constant, a substitution is found by the
/// names of the parameters, and the walk for undeclared levels takes short ways. Each answer is
/// put beside the long form it stands for, and asked more than once and by more than one checker.
/// </summary>
public sealed class FactsKeptWithConstantsTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        private readonly NameTable _names = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId T { get; }
        public ExprId P { get; }

        public World()
        {
            A = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, A) { UseValueChecker = true };
            T = Axiom("T", Type(0));
            P = Axiom("P", Prop);
            Axiom("a", T);
            Axiom("b", T);
        }

        public ExprId Prop => A.Sort(LevelArena.Zero);
        public ExprId Type(int n) => A.Sort(Levels.Literal(n + 1));
        public NameId N(string s) => _names.FromParts(s);
        public NameId[] Ns(string words) => [.. words.Split(' ', StringSplitOptions.RemoveEmptyEntries).Select(N)];
        public LevelId L(string s) => Levels.Param(N(s));
        public ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        public ExprId V(int i) => A.BVar((uint)i);
        public ConstantInfo Info(string s) => Env.Find(N(s))!;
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

        public void Define(string name, ExprId type, ExprId value, string parameters = "")
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), Ns(parameters), type, value);

        /// <summary>A checker of its own over the same constants.</summary>
        public ValueChecker Another()
        {
            var checker = new ValueChecker(Tc, Env, A, Levels);
            checker.SetVisibilityForTesting(int.MaxValue);
            return checker;
        }
    }

    private static object? Run(object target, string method, params object?[] arguments)
    {
        try { return target.GetType().GetMethod(method, Hidden | BindingFlags.Public, [.. arguments.Select(x => x!.GetType())])!.Invoke(target, arguments); }
        catch (TargetInvocationException e) when (e.InnerException is not null) { throw e.InnerException; }
    }

    // ---- which arguments are proofs ----------------------------------------

    [Fact]
    public void The_arguments_that_are_proofs_are_the_same_at_every_question()
    {
        var w = new World();
        w.Axiom("Q", w.Pi(w.T, w.Prop));
        ExprId wide = w.T;
        for (int i = 69; i >= 0; i--) wide = w.Pi(i % 3 == 0 ? w.P : w.T, wide);
        var expected = new Dictionary<string, ulong>
        {
            ["none"] = 0, ["first"] = 0b1, ["second"] = 0b10, ["both"] = 0b101, ["about"] = 0b10,
            ["wide"] = Enumerable.Range(0, 64).Where(i => i % 3 == 0).Aggregate(0UL, (mask, i) => mask | (1UL << i)),
        };
        w.Axiom("none", w.Pi(w.T, w.Pi(w.T, w.T)));
        w.Axiom("first", w.Pi(w.P, w.Pi(w.T, w.T)));
        w.Axiom("second", w.Pi(w.T, w.Pi(w.P, w.T)));
        w.Axiom("both", w.Pi(w.P, w.Pi(w.T, w.Pi(w.P, w.T))));
        w.Axiom("about", w.Pi(w.T, w.Pi(w.App(w.C("Q"), w.V(0)), w.T)));
        w.Axiom("wide", wide);
        ValueChecker[] checkers = [w.Another(), w.Another()];
        for (int turn = 0; turn < 3; turn++)
            foreach ((string name, ulong mask) in expected)
            {
                Assert.Equal(mask, w.Tc.ProofArgumentMask(w.Info(name).Type));
                foreach (ValueChecker checker in checkers) Assert.Equal(mask, Run(checker, "VisibleProofMask", w.Info(name)));
            }
    }

    [Fact]
    public void Proofs_are_left_out_and_data_is_compared_the_first_time_and_later()
    {
        var w = new World();
        w.Axiom("p", w.P);
        w.Axiom("q", w.P);
        ExprId f = w.Axiom("f", w.Pi(w.T, w.Pi(w.P, w.T)));
        ExprId Call(string x, string h) => w.App(f, w.C(x), w.C(h));
        for (int turn = 0; turn < 3; turn++)
        {
            Assert.True(w.Tc.IsDefEq(Call("a", "p"), Call("a", "q")));
            Assert.False(w.Tc.IsDefEq(Call("a", "p"), Call("b", "p")));
            Assert.False(w.Tc.IsDefEq(Call("b", "q"), Call("a", "p")));
        }
    }

    // ---- which applications are no proofs ----------------------------------

    /// <summary>The question in full: nothing is kept, and the type is read from its start.</summary>
    private static bool NotProof(World w, ExprId type, int arguments, bool givenIsProp)
    {
        int binders = 0;
        for (; w.A.Kind(type) == ExprKind.ForallE; binders++) type = w.A.BindingBody(type);
        if (arguments > binders) return false;
        if (w.A.Kind(type) == ExprKind.Sort) return true;
        if (w.A.Kind(type) == ExprKind.BVar) return arguments > 0 && !givenIsProp;
        ExprId head = w.A.AppHead(type);
        return w.A.Kind(w.Env.Find(w.A.ConstName(head))!.Type) != ExprKind.ForallE
            ? w.A.SortLevel(w.Env.Find(w.A.ConstName(head))!.Type) != LevelArena.Zero
            : w.A.SortLevel(w.A.BindingBody(w.Env.Find(w.A.ConstName(head))!.Type)) != LevelArena.Zero;
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Whether_an_application_is_no_proof_is_told_by_the_type_alone(bool valuesFirst)
    {
        var w = new World();
        w.Axiom("Fam", w.Pi(w.T, w.Type(0)));
        w.Axiom("Pred", w.Pi(w.T, w.Prop));
        w.Axiom("data", w.Pi(w.T, w.Pi(w.T, w.T)));
        w.Axiom("proof", w.Pi(w.T, w.Pi(w.T, w.P)));
        w.Axiom("inFam", w.Pi(w.T, w.App(w.C("Fam"), w.V(0))));
        w.Axiom("inPred", w.Pi(w.T, w.App(w.C("Pred"), w.V(0))));
        // The type of the result is an argument: data for some, a proof for others.
        w.Axiom("any", w.Pi(w.A.Sort(w.L("u")), w.Pi(w.T, w.V(1))), "u");
        string[] names = ["T", "P", "a", "Fam", "Pred", "data", "proof", "inFam", "inPred", "any"];
        int yes = 0, no = 0;
        ValueChecker[] checkers = [w.Another(), w.Another()];
        foreach (ValueChecker checker in checkers)
        {
            ValueStore store = checker.StoreForTesting;
            uint t = store.MkConstMono(w.N("T")), p = store.MkConstMono(w.N("P"));
            for (int turn = 0; turn < 2; turn++)
                foreach (string name in names)
                    foreach (int count in new[] { 1, 0, 2, 3, 4 })
                    {
                        ConstantInfo info = w.Info(name);
                        void Values()
                        {
                            foreach (uint given in new[] { t, p })
                            {
                                if (count == 0) continue;
                                uint app = store.MkApp(store.MkConst(info.Name, ValueStore.EmptyLevelList), [.. Enumerable.Repeat(given, count)]);
                                bool expected = NotProof(w, info.Type, count, givenIsProp: given == p);
                                object? answer = typeof(ValueChecker).GetMethod("ConstAppStaticallyNotProofWithInfo", Hidden)!.Invoke(checker, [info, store.Nodes[app]]);
                                Assert.True(expected.Equals(answer), $"{name} of {count}: {answer}");
                                if (expected) yes++; else no++;
                            }
                        }

                        if (valuesFirst) Values();
                        // Without the arguments a type that is one of them tells nothing.
                        bool plain = name != "any" && NotProof(w, info.Type, count, false);
                        Assert.True(plain.Equals(Run(checker, "VisibleNotProof", info, count)), $"{name} of {count}, by the constant");
                        if (!valuesFirst) Values();
                    }
        }
        Assert.True(yes > 40 && no > 40, $"{yes}, {no}");
    }

    [Fact]
    public void Two_proofs_are_equal_and_two_data_are_not_through_one_constant()
    {
        var w = new World();
        w.Axiom("p", w.P);
        w.Axiom("q", w.P);
        w.Axiom("any", w.Pi(w.A.Sort(w.L("u")), w.Pi(w.V(0), w.V(1))), "u");
        ExprId Data(string x) => w.App(w.C("any", w.Levels.Literal(1)), w.T, w.C(x));
        ExprId Proof(string x) => w.App(w.C("any", LevelArena.Zero), w.P, w.C(x));
        for (int turn = 0; turn < 3; turn++)
        {
            Assert.False(w.Tc.IsDefEq(Data("a"), Data("b")));
            Assert.True(w.Tc.IsDefEq(Proof("p"), Proof("q")));
        }
    }

    // ---- substitutions by the names of the parameters ----------------------

    [Fact]
    public void A_substitution_is_found_by_parameters_and_levels_and_by_nothing_else()
    {
        var w = new World();
        ValueStore store = w.Another().StoreForTesting;
        LevelId one = w.Levels.Literal(1), two = w.Levels.Literal(2), three = w.Levels.Literal(3);
        // The constants are named like parameters, so a number that is taken for the wrong thing is found.
        NameId[] constants = [.. w.Ns("u v w x"), w.N("T"), w.N("a")];
        var cases = new List<(NameId[] Names, uint List)>();
        foreach (string names in new[] { "u", "v", "u v", "v u", "u w", "w u", "u v w", "u v x", "w v u", "v u w", "u v w x", "x w v u" })
            foreach (LevelId[] values in new LevelId[][] { [one, two, three, one], [two, one, one, two], [three, three, one, two] })
                cases.Add((w.Ns(names), store.InternLevelList(values.AsSpan(0, w.Ns(names).Length))));
        var known = new Dictionary<string, uint>();
        for (int turn = 0; turn < 3; turn++)
            foreach ((NameId[] names, uint list) in cases)
                foreach (NameId constant in constants)
                {
                    // One constant has one list of parameters. With three or more, that is what it is found by.
                    NameId named = names.Length <= 2 ? constant : w.N("of" + string.Join(' ', names.Select(n => n.Value)) + "for" + constant.Value);
                    uint sub = store.InternSubForConst(named, names, list);
                    LevelSubNode found = store.Subs[sub];
                    Assert.Equal(names, store.ParamsOf(in found));
                    Assert.Equal(list, found.LevelListId);
                    string key = string.Join(' ', names.Select(n => n.Value)) + " / " + list;
                    if (!known.TryAdd(key, sub)) Assert.Equal(known[key], sub);
                }
        Assert.Equal(cases.Count, known.Values.Distinct().Count());
        Assert.Equal(ValueStore.EmptySub, store.InternSubForConst(w.N("T"), [], ValueStore.EmptyLevelList));
    }

    // The table has one place for a key and shows the last one stored there. Two keys with one
    // place must still get a substitution of their own.
    [Fact]
    public void Two_substitutions_with_one_place_in_the_table_are_told_apart()
    {
        var w = new World();
        ValueStore store = w.Another().StoreForTesting;
        var slots = (Array)typeof(ValueStore).GetField("_subFastSlots", Hidden)!.GetValue(store)!;
        FieldInfo namesOf = slots.GetType().GetElementType()!.GetField("Names", Hidden)!, listOf = slots.GetType().GetElementType()!.GetField("List", Hidden)!;
        uint Place(uint list, int name) => System.Numerics.BitOperations.Crc32C(unchecked(list * 0x9E3779B1u), (ulong)(uint)name) & (uint)(slots.Length - 1);
        (int, uint) Shown(uint place) => ((int)(ulong)namesOf.GetValue(slots.GetValue(place))!, (uint)listOf.GetValue(slots.GetValue(place))!);
        void Differ((int Name, uint List) one, (int Name, uint List) two)
        {
            uint place = Place(one.List, one.Name);
            for (int turn = 0; turn < 2; turn++)
                foreach ((int name, uint list) in new[] { one, two })
                {
                    LevelSubNode found = store.Subs[store.InternSubForConst(w.N("T"), [new NameId(name)], list)];
                    Assert.Equal([new NameId(name)], store.ParamsOf(in found));
                    Assert.Equal(list, found.LevelListId);
                    Assert.Equal((name, list), Shown(place));
                }
        }

        // One list under two names.
        LevelId level = LevelArena.Zero;
        uint first = store.InternLevelList([level]);
        int other = Enumerable.Range(2, 1 << 22).First(name => Place(first, name) == Place(first, 1));
        Differ((1, first), (other, first));
        // One name with two lists.
        var places = new Dictionary<uint, uint>();
        int pairs = 0;
        for (int i = 0; i < 20000 && pairs < 3; i++)
        {
            level = w.Levels.Succ(level);
            uint list = store.InternLevelList([level]);
            if (places.TryAdd(Place(list, 1), list)) continue;
            Differ((1, places[Place(list, 1)]), (1, list));
            pairs++;
        }
        Assert.Equal(3, pairs);
    }

    [Fact]
    public void Two_constants_with_their_parameters_in_another_order_take_the_levels_in_that_order()
    {
        var w = new World();
        ExprId type = w.Pi(w.A.Sort(w.L("u")), w.A.Sort(w.L("v")));
        w.Axiom("f", type, "u v");
        w.Axiom("g", type, "v u");
        w.Axiom("h", type, "u v");
        LevelId one = w.Levels.Literal(1), two = w.Levels.Literal(2);
        ExprId up = w.Pi(w.Type(0), w.Type(1)), down = w.Pi(w.Type(1), w.Type(0));
        int made = 0;
        void Good(ExprId t, ExprId v) => w.Define($"good{made++}", t, v);
        void Bad(ExprId t, ExprId v) => Assert.Throws<TypeCheckException>(() => w.Define($"bad{made++}", t, v));
        for (int turn = 0; turn < 2; turn++)
        {
            foreach (string name in new[] { "f", "h" })
            {
                Good(up, w.C(name, one, two));
                Bad(up, w.C(name, two, one));
                Good(w.Type(1), w.App(w.C(name, one, two), w.T));
                Bad(w.Type(0), w.App(w.C(name, one, two), w.T));
            }
            Good(down, w.C("g", one, two));
            Bad(up, w.C("g", one, two));
            Good(w.Type(1), w.App(w.C("g", two, one), w.T));
            Bad(w.Type(0), w.App(w.C("g", two, one), w.T));
        }
    }

    // ---- are the levels of a term declared? --------------------------------

    // Checks a declaration with this term, and leaves its names declared for a question asked directly.
    private static void Enter(World w, ValueChecker checker, string declared, ExprId term, int order)
    {
        NameId[] names = w.Ns(declared);
        checker.CheckDeclaration(ConstantKind.Definition, w.N("entry" + order), names, w.Type(0), term,
            order: order, visibleBelow: int.MaxValue, builtinsMask: 0, checkState: null, readableState: 0, cancellation: null,
            resourceBudget: null, nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);
        typeof(ValueChecker).GetField("_currentLevelParams", Hidden)!.SetValue(checker, names);
        typeof(ValueChecker).GetField("_currentUParamSetId", Hidden)!.SetValue(checker, Run(checker, "InternUParamSet", names));
    }

    private static IEnumerable<int> NamesIn(World w, ExprId term)
    {
        IEnumerable<int> InLevel(LevelId level) => w.Levels.Inspect(level, out _, out int a, out int b) switch
        {
            LevelKind.Param => [a],
            LevelKind.Succ => InLevel(new LevelId(a)),
            LevelKind.Max or LevelKind.IMax => InLevel(new LevelId(a)).Concat(InLevel(new LevelId(b))),
            _ => [],
        };
        Node node = w.A[term];
        return node.Tag switch
        {
            ExprKind.App or ExprKind.Lam or ExprKind.ForallE => NamesIn(w, new ExprId(node.A)).Concat(NamesIn(w, new ExprId(node.B))),
            ExprKind.LetE => NamesIn(w, new ExprId(node.A)).Concat(NamesIn(w, new ExprId(node.B))).Concat(NamesIn(w, new ExprId(node.C))),
            ExprKind.Sort => InLevel(new LevelId((int)node.A)),
            ExprKind.Const => w.A.ConstLevels(term).ToArray().SelectMany(InLevel),
            _ => [],
        };
    }

    [Fact]
    public void Levels_are_declared_if_every_name_in_the_term_is()
    {
        var w = new World();
        ExprId type = w.Type(0);
        foreach (string name in new[] { "k", "m" }) w.Axiom(name, type, "u");
        w.Axiom("n", type, "u v");
        LevelId u = w.L("u"), v = w.L("v"), x = w.L("w");
        // Lists that are checked by declarations below, and one that never is.
        ExprId[] leaves =
        [
            w.T, w.C("k", u), w.C("k", v), w.C("m", w.Levels.Succ(u)), w.C("n", u, v), w.C("n", v, x), w.C("n", x, x),
            w.A.Sort(u), w.A.Sort(w.Levels.Max(u, v)), w.A.Sort(w.Levels.Succ(x)), w.C("k", w.Levels.Max(v, x)),
        ];
        var terms = new List<ExprId>(leaves);
        foreach (ExprId left in leaves)
            foreach (ExprId right in leaves)
            {
                terms.Add(w.A.App(left, right));
                terms.Add(w.A.App(w.A.App(w.T, left), right));
                terms.Add(w.A.App(w.T, w.A.App(right, left)));
                terms.Add(w.Lam(left, right));
                terms.Add(w.Pi(left, w.A.App(right, w.V(0))));
                terms.Add(w.A.Let(w.N("x"), left, w.T, right));
            }
        ValueChecker checker = w.Another();
        string[] sets = ["u v w", "u v", "v u", "v w", "w u", "u", "v", "w", ""];
        int order = 100, yes = 0, no = 0;
        for (int turn = 0; turn < 3; turn++)
            foreach (string declared in sets)
            {
                var names = w.Ns(declared).Select(n => n.Value).ToHashSet();
                // The level lists that may be written here are checked, so the walk meets lists known
                // under this set, lists known under others, and lists it has never seen.
                Enter(w, checker, declared, w.T, order++);
                foreach (ExprId leaf in leaves)
                    if (w.A.Kind(leaf) == ExprKind.Const && NamesIn(w, leaf).All(names.Contains) && turn != 0) Enter(w, checker, declared, leaf, order++);
                foreach (ExprId term in terms)
                {
                    bool expected = NamesIn(w, term).All(names.Contains);
                    object? answer = Run(checker, "LevelsDeclared", term);
                    Assert.True(expected.Equals(answer), $"turn {turn}, declared '{declared}', names {string.Join(' ', NamesIn(w, term))}: {answer}");
                    if (expected) yes++; else no++;
                }
            }
        Assert.True(yes > 3000 && no > 3000, $"{yes}, {no}");
    }

    /// <summary>The list that is kept as checked in the place of the levels of this constant.</summary>
    private static uint KnownList(ValueChecker checker, uint list, out int length)
    {
        var slots = (Array)typeof(ValueChecker).GetField("_checkedLists", Hidden)!.GetValue(checker)!;
        length = slots.Length;
        object slot = slots.GetValue(list & (uint)(slots.Length - 1))!;
        return (uint)slot.GetType().GetField("List", Hidden)!.GetValue(slot)!;
    }

    // The table of checked lists has one place for many lists, and only says something of the last.
    [Fact]
    public void Another_list_in_the_same_place_does_not_speak_for_this_one()
    {
        var w = new World();
        w.Axiom("k", w.Type(0), "u");
        ExprId declared = w.C("k", w.L("u"));
        uint list = w.A[declared].B;
        ValueChecker checker = w.Another();
        Enter(w, checker, "u", w.App(w.Lam(w.Type(0), w.V(0)), declared), 100);
        Assert.Equal(list, KnownList(checker, list, out int length));
        Assert.Equal(true, Run(checker, "LevelsDeclared", declared));
        LevelId level = w.L("v");
        ExprId undeclared = w.C("k", level);
        for (int i = 0; w.A[undeclared].B % (uint)length != list % (uint)length; i++)
        {
            Assert.True(i < 4 * length);
            undeclared = w.C("k", level = w.Levels.Succ(level));
        }
        Assert.NotEqual(list, w.A[undeclared].B);
        Assert.Equal(false, Run(checker, "LevelsDeclared", undeclared));
    }

    // The 64th name of a session has no bit of its own, so a mask cannot speak for it.
    [Fact]
    public void A_name_without_a_bit_is_never_taken_as_declared()
    {
        var w = new World();
        w.Axiom("k", w.Type(0), "u");
        string many = string.Join(' ', Enumerable.Range(0, 70).Select(i => $"p{i}"));
        ExprId late = w.C("k", w.L("p69")), early = w.C("k", w.L("p3"));
        ValueChecker checker = w.Another();
        Enter(w, checker, many, late, 100);
        Enter(w, checker, many, early, 101);
        Assert.Equal(w.A[late].B, KnownList(checker, w.A[late].B, out _));
        Assert.Equal(true, Run(checker, "LevelsDeclared", w.A.App(late, early)));
        int order = 102;
        foreach (string declared in new[] { "p68", "p3", "p3 p68", string.Join(' ', Enumerable.Range(0, 69).Select(i => $"p{i}")) })
        {
            // An order that comes back would start a new session, which knows nothing.
            Enter(w, checker, declared, w.T, order++);
            Assert.Equal(false, Run(checker, "LevelsDeclared", late));
            Assert.Equal(false, Run(checker, "LevelsDeclared", w.A.App(w.T, late)));
            Assert.Equal(declared.StartsWith("p3", StringComparison.Ordinal) || declared.StartsWith("p0", StringComparison.Ordinal), Run(checker, "LevelsDeclared", early));
        }
        Enter(w, checker, "p69", w.T, order);
        Assert.Equal(true, Run(checker, "LevelsDeclared", late));
    }

    // A term that was judged under more names is judged again where one of them is missing.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_open_term_known_under_other_names_is_refused_where_a_name_is_missing(bool asArgument)
    {
        var w = new World();
        w.Axiom("make", w.Pi(w.Type(0), w.Pi(w.T, w.T)), "u");
        w.Axiom("two", w.Pi(w.T, w.Pi(w.T, w.T)));
        ExprId inner = w.App(w.C("make", w.L("v")), w.T, w.V(0));
        ExprId value = asArgument ? w.App(w.C("two"), w.V(0), inner) : inner;
        ExprId type = w.Pi(w.T, w.T), body = w.Lam(w.T, value);
        for (int turn = 0; turn < 2; turn++)
        {
            w.Define($"wide{turn}", type, body, "u v");
            w.Define($"alone{turn}", type, body, "v");
            Assert.Throws<TypeCheckException>(() => w.Define($"missing{turn}", type, body, "u"));
            Assert.Throws<TypeCheckException>(() => w.Define($"none{turn}", type, body));
            w.Define($"other{turn}", type, body, "v w");
        }
    }
}
