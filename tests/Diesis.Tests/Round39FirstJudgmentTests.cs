// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 39: the first judgment of any open application is kept in a flat slot, also of one with
/// one or two captures. Each case first leaves such a judgment there and then meets the same term,
/// or one that falls into the same slot, where that judgment must not be used.
/// </summary>
public sealed class Round39FirstJudgmentTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private const int Slots = 8192;

    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ValueChecker Checker { get; }
        public ExprId D { get; }
        public ExprId E { get; }
        private int _order = 100;
        private uint _pads;

        // D E : Type, one : D -> D, two : D -> D -> D, wrap : D -> D, join : D -> D -> D.
        public World()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            ExprId type = Arena.Sort(Levels.Literal(1));
            D = Ax("D", type);
            E = Ax("E", type);
            Ax("one", Pi(D, D));
            Ax("two", Pi(D, Pi(D, D)));
            Ax("wrap", Pi(D, D));
            Ax("join", Pi(D, Pi(D, D)));
            Checker = new ValueChecker(Tc, Env, Arena, Levels);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public ExprId Ax(string name, ExprId type, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), lparams, type, null);
            return lparams.Length == 0 ? C(name) : C(name, Array.ConvertAll(lparams, Levels.Param));
        }

        // The term with one or two captures, #0 or #1 #0.
        public ExprId Term(int captures) => captures == 1 ? App(C("one"), V(0)) : App(C("two"), V(1), V(0));

        // The next new node gets an id that falls into this slot.
        public void PadTo(uint slot)
        {
            ExprId pad = Arena.App(D, Arena.NatLit(1_000_000UL + _pads++));
            while ((uint)Arena.End % Slots != slot) pad = Arena.App(pad, D);
        }

        public bool Holds(ExprId outer, ExprId inner, ExprId result, ExprId body, int below = int.MaxValue, params NameId[] lparams)
        {
            ExprId type = Pi(outer, Pi(inner, result)), value = Lam(outer, Lam(inner, body));
            Exception? thrown = Record.Exception(() => Checker.CheckDeclaration(ConstantKind.Definition, N("case"), lparams, type,
                value, _order++, below, builtinsMask: 0, checkState: null, readableState: 0, cancellation: null,
                resourceBudget: null, nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous));
            Assert.True(thrown is null or TypeCheckException, thrown?.ToString());
            return thrown is null;
        }

        private static T Get<T>(object from, string field) => (T)(from.GetType().GetField(field, Hidden) ?? typeof(ValueStore).GetField(field, Hidden))!.GetValue(from)!;
        public void Set(string field, object value) => typeof(ValueChecker).GetField(field, Hidden)!.SetValue(Checker, value);
        public int Closures => Get<int>(Checker.StoreForTesting, "_lastClosure");

        public (uint Expr, uint Type, int Order) Slot(ExprId term)
        {
            object entry = Get<Array>(Checker, "_checkOnly").GetValue((int)(term.Value % Slots))!;
            object Field(string name) => entry.GetType().GetField(name, Hidden)!.GetValue(entry)!;
            return Field("Epoch").Equals(Get<uint>(Checker, "_generation"))
                ? ((uint)Field("Expr"), (uint)Field("Type"), (int)Field("Order")) : default;
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void The_first_judgment_goes_to_the_slot_and_a_repeat_reads_it(int captures)
    {
        var w = new World();
        ExprId term = w.Term(captures), once = w.App(w.C("wrap"), term);
        Assert.True(w.Holds(w.D, w.D, w.D, once));
        Assert.Equal(term.Value, w.Slot(term).Expr);
        int closures = w.Closures;
        Assert.True(w.Holds(w.D, w.D, w.D, w.App(w.C("join"), term, term)));
        Assert.Equal(closures, w.Closures);
    }

    // Each captured binding in turn has another type, before and after a success.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_judgment_does_not_hold_under_other_bindings(int captures)
    {
        var w = new World();
        ExprId once = w.App(w.C("wrap"), w.Term(captures));
        for (int round = 0; round < 3; round++)
        {
            Assert.False(w.Holds(w.D, w.E, w.D, once));
            Assert.Equal(captures == 1, w.Holds(w.E, w.D, w.D, once));
            Assert.True(w.Holds(w.D, w.D, w.D, once));
            Assert.True(w.Holds(w.D, w.D, w.D, once));
        }
    }

    // The same change of a binding inside one declaration.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_judgment_does_not_hold_under_another_binder_of_one_declaration(int captures)
    {
        var w = new World();
        w.Ax("both", w.Pi(w.Pi(w.D, w.D), w.Pi(w.Pi(w.E, w.D), w.D)));
        w.Ax("same", w.Pi(w.Pi(w.D, w.D), w.Pi(w.Pi(w.D, w.D), w.D)));
        ExprId once = w.App(w.C("wrap"), w.Term(captures));
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds(w.D, w.D, w.D, w.App(w.C("same"), w.Lam(w.D, once), w.Lam(w.D, once))));
            Assert.False(w.Holds(w.D, w.D, w.D, w.App(w.C("both"), w.Lam(w.D, once), w.Lam(w.E, once))));
        }
    }

    // A dependent type is read from the slot with the binding it was made under.
    [Fact]
    public void The_type_in_the_slot_names_its_own_binding()
    {
        var w = new World();
        w.Ax("F", w.Pi(w.D, w.Arena.Sort(w.Levels.Literal(1))));
        w.Ax("make", w.Pi(w.D, w.App(w.C("F"), w.V(0))));
        ExprId make = w.App(w.C("make"), w.V(0));
        // use : ((y : D) -> F y) -> D is met with the term under two binders of one type.
        w.Ax("use", w.Pi(w.Pi(w.D, w.App(w.C("F"), w.V(0))), w.D));
        w.Ax("fixed", w.Pi(w.D, w.Pi(w.Pi(w.D, w.App(w.C("F"), w.V(1))), w.D)));
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds(w.D, w.D, w.App(w.C("F"), w.V(0)), make));
            Assert.True(w.Holds(w.D, w.D, w.D, w.App(w.C("use"), w.Lam(w.D, make))));
            Assert.False(w.Holds(w.D, w.D, w.App(w.C("F"), w.V(1)), make));
            Assert.False(w.Holds(w.D, w.D, w.D, w.App(w.C("fixed"), w.V(0), w.Lam(w.D, make))));
        }
    }

    // A constant that is not yet visible, directly and through a judgment that was read from the slot.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_judgment_does_not_hold_before_a_constant_it_reads(int captures)
    {
        var w = new World();
        w.Ax("late", captures == 1 ? w.Pi(w.D, w.D) : w.Pi(w.D, w.Pi(w.D, w.D)));
        int hidden = w.Env.Find(w.N("late"))!.Order;
        ExprId term = captures == 1 ? w.App(w.C("late"), w.V(0)) : w.App(w.C("late"), w.V(1), w.V(0));
        ExprId once = w.App(w.C("wrap"), term), twice = w.App(w.C("wrap"), once);
        Assert.True(w.Holds(w.D, w.D, w.D, once));
        Assert.False(w.Holds(w.D, w.D, w.D, once, hidden));
        Assert.False(w.Holds(w.D, w.D, w.D, term, hidden));
        // The outer term takes the judgment of the inner one from the slot, and with it its place.
        Assert.True(w.Holds(w.D, w.D, w.D, once));
        Assert.True(w.Holds(w.D, w.D, w.D, twice));
#if DIESIS_PLACES
        Assert.True(w.Slot(once).Order >= hidden);
#endif
        Assert.False(w.Holds(w.D, w.D, w.D, twice, hidden));
        Assert.False(w.Holds(w.D, w.D, w.D, once, hidden));
        Assert.True(w.Holds(w.D, w.D, w.D, twice, hidden + 1));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_judgment_does_not_hold_without_its_universe_parameters(int captures)
    {
        var w = new World();
        NameId u = w.N("u"), v = w.N("v");
        w.Ax("poly", captures == 1 ? w.Pi(w.D, w.D) : w.Pi(w.D, w.Pi(w.D, w.D)), u);
        ExprId head = w.C("poly", w.Levels.Param(u));
        ExprId term = captures == 1 ? w.App(head, w.V(0)) : w.App(head, w.V(1), w.V(0));
        ExprId once = w.App(w.C("wrap"), term);
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds(w.D, w.D, w.D, once, int.MaxValue, u));
            Assert.False(w.Holds(w.D, w.D, w.D, once));
            Assert.False(w.Holds(w.D, w.D, w.D, once, int.MaxValue, v));
            Assert.True(w.Holds(w.D, w.D, w.D, once, int.MaxValue, v, u));
        }
    }

    // Another term in the same slot, itself marked as met before, so that the slot is asked.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_term_in_the_same_slot_gets_no_judgment(int captures)
    {
        var w = new World();
        w.Ax("oneE", w.Pi(w.E, w.D));
        w.Ax("twoE", w.Pi(w.E, w.Pi(w.D, w.D)));
        ExprId head = captures == 1 ? w.C("oneE") : w.App(w.C("twoE"), w.V(1));
        ExprId term = w.Term(captures);
        w.V(0);
        w.PadTo(term.Value % Slots);
        ExprId other = w.App(head, w.V(0));
        Assert.Equal(term.Value % Slots, other.Value % Slots);
        Assert.NotEqual(term, other);
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Holds(w.D, w.D, w.D, term));
            Assert.Equal(term.Value, w.Slot(term).Expr);
            w.Checker.StoreForTesting.MarkCheckedOpen(other);
            Assert.False(w.Holds(w.D, w.D, w.D, other));
            Assert.True(w.Holds(w.D, w.D, w.D, term));
            Assert.True(captures == 1 ? w.Holds(w.D, w.E, w.D, other) : w.Holds(w.E, w.D, w.D, other));
            Assert.False(captures == 1 ? w.Holds(w.D, w.E, w.D, term) : w.Holds(w.E, w.D, w.D, term));
        }
    }

    // After a rollback the same id is another term. A new session forgets the slot, whatever the hint says.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_new_session_forgets_the_slot(int captures)
    {
        var w = new World();
        ExprId good = w.Ax("good", captures == 1 ? w.Pi(w.D, w.D) : w.Pi(w.D, w.Pi(w.D, w.D)));
        ExprId bad = w.Ax("bad", captures == 1 ? w.Pi(w.E, w.D) : w.Pi(w.D, w.Pi(w.E, w.D)));
        ExprId x = w.V(1), y = w.V(0);
        ExprArena.ArenaMark mark = w.Arena.Mark();
        ExprId call = captures == 1 ? w.App(good, y) : w.App(good, x, y);
        Assert.True(w.Holds(w.D, w.D, w.D, call));
        Assert.Equal(call.Value, w.Slot(call).Expr);
        w.Arena.RollbackTo(mark);
        ExprId replacement = captures == 1 ? w.App(bad, y) : w.App(bad, x, y);
        Assert.Equal(call, replacement);
        Assert.True(w.Holds(w.D, w.D, w.D, y));
        w.Checker.StoreForTesting.MarkCheckedOpen(replacement);
        Assert.False(w.Holds(w.D, w.D, w.D, replacement));
        Assert.True(w.Holds(w.D, w.E, w.D, replacement));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_failed_check_leaves_no_judgment(int captures)
    {
        var w = new World();
        ExprId bad = captures == 1 ? w.App(w.C("one"), w.App(w.C("one"), w.D)) : w.App(w.C("two"), w.V(1), w.V(0), w.V(0));
        ExprId open = captures == 1 ? w.App(w.C("two"), w.V(0), bad) : bad;
        for (int round = 0; round < 3; round++)
        {
            Assert.False(w.Holds(w.D, w.D, w.D, w.App(w.C("wrap"), open)));
            Assert.NotEqual(open.Value, w.Slot(open).Expr);
            Assert.False(w.Holds(w.D, w.D, w.D, open));
        }
        Assert.True(w.Holds(w.D, w.D, w.D, w.Term(captures)));
    }

#if DIESIS_PLACES
    // While a constant was missing, a result may rest on that and is not kept.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void Nothing_is_kept_once_a_constant_was_missing(int captures)
    {
        foreach (bool absent in (bool[])[true, false])
        {
            var w = new World();
            Assert.True(w.Holds(w.D, w.D, w.D, w.V(0)));
            ExprId term = w.Term(captures);
            var infer = typeof(ValueChecker).GetMethod("Infer", Hidden, [typeof(ExprId), typeof(uint), typeof(uint), typeof(bool)])!;
            var eval = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])!;
            w.Ax("a", w.D);
            w.Ax("b", w.D);
            uint d = (uint)eval.Invoke(w.Checker, [w.D, ValueStore.EmptyEnv, ValueStore.EmptySub])!;
            uint Value(string name) => (uint)eval.Invoke(w.Checker, [w.C(name), ValueStore.EmptyEnv, ValueStore.EmptySub])!;
            ValueStore store = w.Checker.StoreForTesting;
            uint env = store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, Value("a")), Value("b"));
            w.Set("_absentRead", absent);
            Assert.Equal(d, (uint)infer.Invoke(w.Checker, [term, env, ValueStore.EmptySub, true])!);
            Assert.Equal(!absent, w.Slot(term).Expr == term.Value);
            w.Set("_absentRead", false);
        }
    }
#endif

    // Every level of this term falls into one slot and is met twice. With the slot alone each level
    // would be checked again for each of its two uses, 2^48 times at the bottom.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void Terms_that_share_one_slot_are_checked_a_bounded_number_of_times(int captures)
    {
        var w = new World();
        ExprId term = w.Term(captures);
        ExprId join = w.C("join");
        for (int i = 0; i < 48; i++)
        {
            ExprId left = w.App(join, term);
            w.PadTo(5);
            term = w.App(left, term);
            Assert.Equal(5u, term.Value % Slots);
        }
        Assert.True(w.Holds(w.D, w.D, w.D, term));
        Assert.True(w.Holds(w.D, w.D, w.D, term));
        Assert.False(w.Holds(w.D, w.E, w.D, term));
    }

    // Random simply typed terms over two locals, from a small pool, so that the same terms come back
    // under other bindings all the time. What each one must give is computed here, without the kernel.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Random_terms_hold_exactly_where_their_types_fit(int seed)
    {
        var random = new Random(seed);
        var w = new World();
        (string Name, bool[] Arguments, bool Result)[] heads =
        [
            ("dd", [false], false), ("de", [false], true), ("ed", [true], false), ("ee", [true], true),
            ("ded", [false, true], false), ("eed", [true, true], false), ("dde", [false, false], true),
        ];
        ExprId Type(bool e) => e ? w.E : w.D;
        foreach (var (name, arguments, result) in heads)
            w.Ax(name, arguments.Length == 1 ? w.Pi(Type(arguments[0]), Type(result))
                : w.Pi(Type(arguments[0]), w.Pi(Type(arguments[1]), Type(result))));
        var pool = new List<(ExprId Term, Func<bool, bool, bool?> Type)>
        {
            (w.V(0), (_, inner) => inner),
            (w.V(1), (outer, _) => outer),
        };
        int held = 0, refused = 0;
        for (int i = 0; i < 6_000; i++)
        {
            if (pool.Count < 400 && random.Next(3) == 0)
            {
                var (name, arguments, result) = heads[random.Next(heads.Length)];
                var parts = Array.ConvertAll(arguments, _ => pool[random.Next(pool.Count)]);
                bool? Given(bool outer, bool inner)
                {
                    for (int k = 0; k < parts.Length; k++) if (parts[k].Type(outer, inner) != arguments[k]) return null;
                    return result;
                }
                // Keep a term that fits under some bindings of the two locals.
                if (Given(false, false) is not null || Given(false, true) is not null
                    || Given(true, false) is not null || Given(true, true) is not null)
                    pool.Add((w.App(w.C(name), Array.ConvertAll(parts, p => p.Term)), Given));
            }
            var (term, type) = pool[random.Next(4) == 0 ? random.Next(pool.Count) : random.Next(Math.Min(pool.Count, 40))];
            bool o = random.Next(2) == 0, n = random.Next(2) == 0, wanted = random.Next(2) == 0;
            bool good = type(o, n) == wanted;
            Assert.Equal(good, w.Holds(Type(o), Type(n), Type(wanted), term));
            if (good) held++; else refused++;
        }
        Assert.True(held > 500 && refused > 500, $"{held} held, {refused} refused");
    }
}
