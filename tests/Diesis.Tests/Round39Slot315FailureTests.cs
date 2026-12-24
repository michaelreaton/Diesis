// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A comparison that failed answers in later declarations of its session (V5 only), and
/// what followed from it can be stored there without it. The comparison is not complete, so neither
/// may be the reason for a refusal: then the declaration is checked again from an empty session.
/// </summary>
public sealed class Round39Slot315FailureTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal ExprArena A { get; } = new(new LevelArena());
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }

        internal World()
        {
            Tc = new TypeChecker(Env, A) { MotiveUniverse = N("motive"), UseValueChecker = true, ValueSessionBudget = 1 << 20 };
            ExprId type = A.Sort(A.Levels.Literal(1));
            Axiom("T", type);
            Axiom("P", Pi(C("T"), A.Sort(LevelArena.Zero)));
            foreach (string name in new[] { "a", "b" }) Axiom(name, C("T"));
            // K : T -> Prop with the one proof mk : K a. Its recursor reduces on any proof of K a.
            Tc.AddInductive(new InductiveDecl(N("K"), [], Pi(C("T"), A.Sort(LevelArena.Zero)), 0, 1,
                [new ConstructorDecl(N("mk"), A.App(C("K"), C("a")))]), N("recK"));
            Define("a2", C("T"), C("a"));
            Define("a3", C("T"), C("a2"));
            Axiom("k2", A.App(C("K"), C("a2")));
            Axiom("pa", P("a"));
            Axiom("pb", P("b"));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        internal ExprId P(string s) => A.App(C("P"), C(s));
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal void Axiom(string name, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
        internal void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
        // Proves P of a term by a proof about another one, under so many binders that no two of these are the same.
        internal void Prove(string name, string of, string by, int binders)
        {
            ExprId type = P(of), value = C(by);
            for (int i = 0; i < binders; i++)
            {
                type = Pi(C("T"), type);
                value = A.Lam(N("x"), C("T"), value);
            }
            Tc.AddDeclaration(ConstantKind.Theorem, N(name), [], type, value);
        }

        // The element b, taken by the recursor from a proof of K a2, which is K a.
        internal ExprId Taken()
        {
            ExprId motive = A.Lam(N("i"), C("T"), A.Lam(N("h"), A.App(C("K"), A.BVar(0)), C("T")));
            ExprId rec = A.Const(N("recK"), [A.Levels.Literal(1)]);
            return A.App(A.App(A.App(A.App(rec, motive), C("b")), C("a2")), C("k2"));
        }

        // Makes the term stay stuck, as it does when the comparison of K a2 with K a fails, and
        // stores that. The failure is one of this declaration, or of the one before.
        internal static void Stick(ValueChecker checker, World w, bool earlier, ExprId? term = null)
        {
            typeof(ValueChecker).GetMethod("ResetSessionStore", Hidden)!.Invoke(checker, null);
            ValueStore store = StoreOf(checker);
            var eval = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])!
                .CreateDelegate<Func<ExprId, uint, uint, uint>>(checker);
            var whnf = typeof(ValueChecker).GetMethod("Whnf", Hidden, [typeof(uint)])!.CreateDelegate<Func<uint, uint>>(checker);
            foreach (string of in new[] { "a", "a2" })
                eval(w.A.App(w.C("K"), w.C(of)), ValueStore.EmptyEnv, ValueStore.EmptySub);
            Spoil(checker);
            if (earlier) typeof(ValueStore).GetMethod("NextDeclaration")!.Invoke(store, [true]);
            uint taken = eval(term ?? w.Taken(), ValueStore.EmptyEnv, ValueStore.EmptySub), stuck = whnf(taken);
            Assert.Equal(ValKind.NeuApp, store.Nodes[stuck].Kind);
            Assert.Equal(stuck, whnf(taken));
        }

        internal ValueChecker Checker => Tc.ValueCheckerForTesting!;
        internal ValueStore Store => StoreOf(Checker);
        // The checker that answers questions from outside a declaration.
#if DIESIS_V5
        internal ValueChecker Asked => (ValueChecker)typeof(TypeChecker).GetField("_directChecker", Hidden)!.GetValue(Tc)!;
#else
        internal ValueChecker Asked => Checker;
#endif
        internal static ValueStore StoreOf(ValueChecker checker)
            => (ValueStore)typeof(ValueChecker).GetField("_store", Hidden)!.GetValue(checker)!;

        // Says of every pair of values that it was compared in vain, also of the equal ones. The
        // checker writes a failure only where it notes that there was one.
        internal static void Spoil(ValueChecker checker)
        {
            ValueStore store = StoreOf(checker);
            typeof(ValueChecker).GetField("_comparisonFailed", Hidden)?.SetValue(checker, true);
            for (uint i = 1; i < store.ValueCount; i++)
                for (uint j = i + 1; j < store.ValueCount; j++)
                    store.PutDefEqNeg(i, j);
        }
    }

#if DIESIS_V5
    [Fact]
    public void A_wrong_failure_of_an_earlier_declaration_refuses_nothing()
    {
        var w = new World();
        w.Prove("first", "a2", "pa", 0);
        w.Prove("other", "a3", "pa", 0);
        for (int i = 1; i < 7; i++)
        {
            // Only a value that is there can be spoiled, and a second check starts without any.
            w.Prove("fill" + i, i % 2 == 0 ? "a2" : "a3", "pa", 10 + i);
            long runs = w.Checker.RunsOfDeclarations;
            World.Spoil(w.Checker);
            w.Prove("next" + i, i % 2 == 0 ? "a2" : "a3", "pa", i);
            // The second check had a session of its own, and the next declaration goes on in that one.
            Assert.Equal(runs + 1, w.Checker.RunsOfDeclarations);
            w.Prove("clean" + i, "a", "pa", 20 + i);
            Assert.Equal(runs + 1, w.Checker.RunsOfDeclarations);
        }
    }
#endif

#if DIESIS_V5
    // Neither a declaration in between nor an accepted one takes the mark away, and an empty session has none.
    [Fact]
    public void The_mark_of_a_failure_lasts_as_long_as_what_followed_from_it()
    {
        var w = new World();
        w.Prove("first", "a2", "pa", 0);
        World.Stick(w.Checker, w, earlier: true);
        long runs = w.Checker.RunsOfDeclarations;
        w.Define("between", w.C("T"), w.C("b"));
        w.Define("another", w.Pi(w.C("T"), w.C("T")), w.A.Lam(w.N("x"), w.C("T"), w.C("a")));
        Assert.Equal(runs, w.Checker.RunsOfDeclarations);
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("taken"), [], w.A.App(w.C("P"), w.Taken()), w.C("pb"));
        Assert.Equal(runs + 1, w.Checker.RunsOfDeclarations);
        // Its second check began a session without failures. So this refusal is the first one there.
        Assert.Throws<TypeCheckException>(() => w.Prove("wrong", "a2", "pb", 1));
        Assert.Equal(runs + 1, w.Checker.RunsOfDeclarations);
    }
#endif

#if DIESIS_V5
    // The failure itself is not met again: only the recursor that stayed stuck is.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void What_followed_from_a_failure_refuses_nothing(bool earlier)
    {
        var w = new World();
        w.Prove("first", "a2", "pa", 0);
        World.Stick(w.Checker, w, earlier);
        long runs = w.Checker.RunsOfDeclarations;
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("taken"), [], w.A.App(w.C("P"), w.Taken()), w.C("pb"));
        // It was refused first, in the session that holds the stuck term.
        Assert.Equal(runs + 1, w.Checker.RunsOfDeclarations);

        World.Stick(w.Checker, w, earlier);
        Assert.Throws<TypeCheckException>(() => w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("wrong"), [], w.A.App(w.C("P"), w.Taken()), w.C("pa")));
    }
#endif

    [Fact]
    public void What_followed_from_a_failure_answers_no_later_question()
    {
        var w = new World();
        Assert.True(w.Tc.IsDefEq(w.P("a2"), w.P("a")));
        var direct = w.Asked;
        for (int i = 0; i < 3; i++)
        {
            World.Stick(direct, w, earlier: false);
            Assert.True(w.Tc.IsDefEq(w.A.App(w.C("P"), w.Taken()), w.P("b")));
            World.Stick(direct, w, earlier: false);
            Assert.False(w.Tc.IsDefEq(w.A.App(w.C("P"), w.Taken()), w.P("a")));
        }
    }

    // F is T -> T, taken by the recursor from a proof of K a2. While F stays stuck it shows no binder,
    // and no comparison is asked that could find another way.
    private static ExprId StuckFunctionType(World w)
    {
        ExprId motive = w.A.Lam(w.N("i"), w.C("T"), w.A.Lam(w.N("h"), w.A.App(w.C("K"), w.A.BVar(0)), w.A.Sort(w.A.Levels.Literal(1))));
        ExprId rec = w.A.Const(w.N("recK"), [w.A.Levels.Literal(2)]);
        return w.A.App(w.A.App(w.A.App(w.A.App(rec, motive), w.Pi(w.C("T"), w.C("T"))), w.C("a2")), w.C("k2"));
    }

    [Fact]
    public void A_function_type_that_stayed_stuck_refuses_no_application()
    {
        var w = new World();
        ExprId stuck = StuckFunctionType(w);
        w.Axiom("f", stuck);
        w.Prove("first", "a2", "pa", 0);
        World.Stick(w.Checker, w, earlier: false, stuck);
        long runs = w.Checker.RunsOfDeclarations;
        w.Define("applied", w.C("T"), w.A.App(w.C("f"), w.C("a")));
        // It was refused first, in the session that holds the stuck type.
        Assert.Equal(runs + 1, w.Checker.RunsOfDeclarations);
        World.Stick(w.Checker, w, earlier: false, stuck);
        Assert.Throws<TypeCheckException>(() => w.Define("wrong", w.C("T"), w.A.App(w.C("f"), w.C("pa"))));
        Assert.Null(w.Env.Find(w.N("wrong")));
    }

    [Fact]
    public void A_function_type_that_stayed_stuck_answers_no_later_question()
    {
        var w = new World();
        ExprId stuck = StuckFunctionType(w);
        w.Axiom("f", stuck);
        Assert.True(w.Tc.IsDefEq(w.P("a2"), w.P("a")));
        World.Stick(w.Asked, w, earlier: false, stuck);
        Assert.Equal(w.C("T"), w.Tc.Infer(w.A.App(w.C("f"), w.C("a"))));
        World.Stick(w.Asked, w, earlier: false, stuck);
        Assert.Throws<TypeCheckException>(() => w.Tc.Infer(w.A.App(w.C("f"), w.C("pa"))));
    }

    [Fact]
    public void What_is_false_is_refused_with_and_without_earlier_failures()
    {
        var w = new World();
        w.Prove("first", "a2", "pa", 0);
        Assert.Throws<TypeCheckException>(() => w.Prove("wrong", "a2", "pb", 1));
        w.Prove("second", "a2", "pa", 2);
        w.Prove("both", "b", "pb", 3);
        World.Spoil(w.Checker);
        long runs = w.Checker.RunsOfDeclarations;
        Assert.Throws<TypeCheckException>(() => w.Prove("wrong", "a2", "pb", 1));
        Assert.Equal(runs + 1, w.Checker.RunsOfDeclarations);
        w.Prove("third", "a3", "pa", 1);
        Assert.Throws<TypeCheckException>(() => w.Prove("wrong", "a3", "pb", 1));
        Assert.Null(w.Env.Find(w.N("wrong")));
    }

    [Fact]
    public void A_failure_of_the_same_declaration_asks_for_no_second_check()
    {
        var w = new World();
        w.Prove("first", "a2", "pa", 0);
        long runs = w.Checker.RunsOfDeclarations;
        Assert.Throws<TypeCheckException>(() => w.Prove("wrong", "a2", "pb", 1));
        Assert.Equal(runs, w.Checker.RunsOfDeclarations);
    }

    // The comparison itself: each failure is noted, found or remembered, and one of a trial
    // answers no comparison in earnest.
    [Fact]
    public void A_comparison_notes_that_it_failed()
    {
        var w = new World();
        w.Prove("first", "a2", "pa", 0);
        ValueStore store = w.Store;
        uint a = store.MkConstMono(w.N("a")), b = store.MkConstMono(w.N("b"));
        uint pa = store.MkApp(store.MkConstMono(w.N("P")), [a]), pb = store.MkApp(store.MkConstMono(w.N("P")), [b]);
        uint pa2 = store.MkApp(store.MkConstMono(w.N("P")), [store.MkConstMono(w.N("a2"))]);
        var compare = typeof(ValueChecker).GetMethod("IsDefEq", Hidden, [typeof(uint), typeof(uint)])!
            .CreateDelegate<Func<uint, uint, bool>>(w.Checker);
        FieldInfo failed = typeof(ValueChecker).GetField("_comparisonFailed", Hidden)!;
        void Expect(bool equal, uint x, uint y)
        {
            failed.SetValue(w.Checker, false);
            Assert.Equal(equal, compare(x, y));
            Assert.Equal(!equal, failed.GetValue(w.Checker));
        }
        Expect(false, pa, pb);
        Assert.True(store.HasDefEqNeg(pa, pb));
        Expect(false, pa, pb);
        store.PutDefEqNeg(pa2, pa, speculative: true);
        store.NextDeclaration(keepFailures: true);
        Expect(true, pa2, pa);
        Expect(true, pa2, pa);
        Expect(false, pb, pa);
    }

#if DIESIS_V5
    [Fact]
    public void Every_declaration_and_question_may_make_new_entries()
    {
        var w = new World();
        w.Prove("first", "a2", "pa", 0);
        void Empty(ValueChecker checker) => typeof(ValueChecker).GetField("_lastRevAppMark", Hidden)!
            .SetValue(checker, typeof(ValueChecker).GetField("_revAppMark", Hidden)!.GetValue(checker));
        uint Left(ValueChecker checker) => (uint)typeof(ValueChecker).GetField("_lastRevAppMark", Hidden)!.GetValue(checker)!
            - (uint)typeof(ValueChecker).GetField("_revAppMark", Hidden)!.GetValue(checker)!;
        Empty(w.Checker);
        w.Prove("second", "a2", "pa", 1);
        Assert.InRange(Left(w.Checker), 1u << 23, 1u << 24);
        w.Tc.IsDefEq(w.P("a2"), w.P("a"));
        var direct = w.Asked;
        Empty(direct);
        w.Tc.IsDefEq(w.P("a2"), w.P("b"));
        Assert.InRange(Left(direct), 1u << 23, 1u << 24);
    }
#endif

    // A question from outside a declaration is answered once, so nothing may come from the one before.
    [Fact]
    public void A_failure_answers_no_later_question()
    {
        var w = new World();
        Assert.True(w.Tc.IsDefEq(w.P("a2"), w.P("a")));
        var direct = w.Asked;
        var store = (ValueStore)typeof(ValueChecker).GetField("_store", Hidden)!.GetValue(direct)!;
        for (int i = 0; i < 3; i++)
        {
            Assert.NotEqual(1, store.ValueCount);
            World.Spoil(direct);
            Assert.True(w.Tc.IsDefEq(w.P("a3"), w.P(i % 2 == 0 ? "a" : "a2")));
            Assert.False(w.Tc.IsDefEq(w.P("a3"), w.P("b")));
        }
    }

#if DIESIS_V5
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_failure_lasts_as_long_as_its_session(bool speculative)
    {
        var store = new ValueStore();
        const uint a = 3, b = 9;
        void Kept()
        {
            Assert.True(store.HasDefEqNeg(b, a, speculative: true));
            Assert.Equal(!speculative, store.HasDefEqNeg(a, b));
            Assert.False(store.HasDefEqPos(a, b));
        }
        void Gone()
        {
            Assert.False(store.HasDefEqNeg(a, b, speculative: true));
            Assert.False(store.HasDefEqNeg(a, b));
        }
        foreach (Action end in (Action[])[() => store.NextDeclaration(), () => store.ResetSession(), () => store.ResetForCompaction()])
        {
            store.PutDefEqNeg(a, b, speculative);
            Kept();
            store.NextDeclaration(keepFailures: true);
            Kept();
            store.NextDeclaration(keepFailures: true);
            Kept();
            store.PutDefEqNeg(a, b, speculative);
            Kept();
            end();
            Gone();
            store.NextDeclaration(keepFailures: true);
            Gone();
        }
    }
#endif

#if DIESIS_V5
    // The place found by the lookup takes the answer with the same stamps.
    [Fact]
    public void An_answer_put_at_its_place_lasts_as_long()
    {
        var store = new ValueStore();
        ulong failed = ValueStore.ConversionKey(3, 9), equal = ValueStore.ConversionKey(4, 11);
        void Put(ulong pair, ValueStore.Conversion result)
        {
            store.LookupConversion(pair, out int slot);
            store.RememberConversionAt(slot, pair, result);
        }
        Put(failed, ValueStore.Conversion.Failed);
        Put(equal, ValueStore.Conversion.Equal);
        store.NextDeclaration(keepFailures: true);
        Assert.Equal(ValueStore.Conversion.Failed, store.LookupConversion(failed, out _));
        Assert.Equal(ValueStore.Conversion.Equal, store.LookupConversion(equal, out _));
        store.NextDeclaration();
        Assert.Equal(ValueStore.Conversion.Unknown, store.LookupConversion(failed, out _));
        Assert.Equal(ValueStore.Conversion.Equal, store.LookupConversion(equal, out _));
        store.ResetSession();
        Assert.Equal(ValueStore.Conversion.Unknown, store.LookupConversion(equal, out _));
    }
#endif

#if DIESIS_V5
    // Both counters start over below the bit that tells failures from equalities.
    [Fact]
    public void Stamps_start_over_without_an_old_answer()
    {
        var store = new ValueStore();
        void Set(string name, uint value) => typeof(ValueStore).GetField(name, Hidden)!.SetValue(store, value);
        object Get(string name) => typeof(ValueStore).GetField(name, Hidden)!.GetValue(store)!;
        store.PutDefEqNeg(3, 4);
        store.PutDefEqPos(5, 6);
        Set("_declEpoch", (1u << 31) - 1);
        Set("_failuresFrom", uint.MaxValue);
        store.PutDefEqNeg(7, 8);
        Assert.True(store.HasDefEqNeg(7, 8));
        store.NextDeclaration(keepFailures: true);
        Assert.Equal(1u, Get("_declEpoch"));
        Assert.False(store.HasDefEqNeg(3, 4));
        Assert.False(store.HasDefEqNeg(7, 8));
        store.PutDefEqNeg(3, 4);
        store.NextDeclaration(keepFailures: true);
        Assert.True(store.HasDefEqNeg(3, 4));

        store = new ValueStore();
        store.PutDefEqPos(5, 6);
        Set("_epoch", (1u << 31) - 1);
        store.PutDefEqPos(7, 8);
        Assert.True(store.HasDefEqPos(7, 8));
        store.ResetSession();
        Assert.Equal(1u, store.Epoch);
        Assert.False(store.HasDefEqPos(5, 6));
        Assert.False(store.HasDefEqPos(7, 8));
    }
#endif
}
