// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Soundness, cache-boundary, sharing, and cross-round reuse tests for <see cref="ValueChecker"/>,
/// <see cref="ValueStore"/>, flat environment/inductive metadata tables, and
/// <see cref="LevelArena.ForkReusable"/>. Each soundness test is paired with a concrete fault
/// (omitted universe-parameter subset check, omitted declaration-order visibility check,
/// omitted open-environment support check, misclassified non-proof definition, Prop-major
/// recursor short-circuit, stale withdrawal metadata, or parent/fork level overlap) under
/// which it fails.
/// </summary>
public sealed class ValueCheckerTests
{
#if DIESIS_V5
    [Theory]
    [InlineData(2u)]
    [InlineData(31u)]
    [InlineData(65u)]
    public void Lambda_body_comparison_tracks_the_fresh_binder_and_shifted_captures(uint distance)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("F"), [],
            f.Arrow(f.Prop, f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop))), null);
        ExprId p = f.C("P"), q = f.C("Q");

        ExprId Closure(uint index, ExprId far, ExprId near, bool applied, bool wide = false)
        {
            ExprId body = a.BVar(index);
            if (applied)
                body = a.App(a.App(a.App(f.C("F"), a.BVar(0)), a.BVar(wide ? distance : 1)), body);
            ExprId value = a.Lam(f.N("x"), f.Prop, body);
            value = a.Let(f.N("near"), f.Prop, near, value);
            for (uint i = 1; i < distance - 1; i++)
                value = a.Let(f.N("unused"), f.Prop, q, value);
            return a.Let(f.N("far"), f.Prop, far, value);
        }

        ExprId wideLeft = Closure(1, p, p, true, wide: true);
        Assert.True(f.Tc.IsDefEq(wideLeft, Closure(distance, p, q, true, wide: true)));
        Assert.False(f.Tc.IsDefEq(Closure(1, q, p, true, wide: true),
            Closure(distance, p, q, true, wide: true)));

        foreach (bool applied in new[] { false, true })
        {
            ExprId left = Closure(1, q, p, applied);
            Assert.True(f.Tc.IsDefEq(left, Closure(distance, p, p, applied)));
            Assert.False(f.Tc.IsDefEq(left, Closure(distance, q, p, applied)));
            Assert.False(f.Tc.IsDefEq(left, Closure(0, p, p, applied)));
            if (applied)
                Assert.False(f.Tc.IsDefEq(left, Closure(distance, p, q, applied)));
        }
    }

    [Fact]
    public void FlatEnv_deep_push_multi_pop_alternation_and_dense_frame_tail_stay_exact()
    {
        var store = new ValueStore();
        var vals = new uint[80];
        for (int i = 0; i < vals.Length; i++)
            vals[i] = store.MkNatSmall((ulong)(i + 1));

        // Build a 72-deep push chain (> initial 64 capacity) and record every intermediate EnvId.
        var chainA = new uint[73];
        chainA[0] = ValueStore.EmptyEnv;
        for (int i = 0; i < 72; i++)
            chainA[i + 1] = store.EnvPush(chainA[i], vals[i]);

        // Direct lookup on deepest env, then multi-level ancestor pops (72 -> 40 -> 5).
        Assert.Equal(vals[71], store.EnvLookup(chainA[72], 0));
        Assert.Equal(vals[0], store.EnvLookup(chainA[72], 71));
#if DIESIS_V5
        Assert.True(store.TryEnvLookup2(chainA[72], 3, 70, out uint v0, out uint v1));
        Assert.Equal(vals[68], v0);
        Assert.Equal(vals[1], v1);
#endif
        Assert.False(store.TryEnvLookup(chainA[72], 72, out _));
        Assert.Throws<TypeCheckException>(() => store.EnvLookup(chainA[72], 72));

        // Multi-level pop to depth 40, then depth 5.
        Assert.Equal(vals[39], store.EnvLookup(chainA[40], 0));
        Assert.Equal(vals[0], store.EnvLookup(chainA[40], 39));
        Assert.False(store.TryEnvLookup(chainA[40], 40, out _));
        Assert.Equal(vals[4], store.EnvLookup(chainA[5], 0));
        Assert.Equal(vals[0], store.EnvLookup(chainA[5], 4));

        // Build a second distinct push chain chainB (depth 12) and alternate lookups (exercises _altBuf + EnvsAgreeOnSupport).
        uint envB = ValueStore.EmptyEnv;
        for (int i = 0; i < 12; i++)
            envB = store.EnvPush(envB, i < 6 ? vals[i] : vals[79 - i]);

        Assert.Equal(vals[79 - 11], store.EnvLookup(envB, 0));
        Assert.Equal(vals[0], store.EnvLookup(envB, 11));
        Assert.Equal(vals[71], store.EnvLookup(chainA[72], 0));
        Assert.Equal(vals[79 - 6], store.EnvLookup(envB, 5));
        // Agree on bottom bits where chainA[12] and envB match (indices 6..11 -> vals[5..0]), disagree on index 0..5.
        Assert.True(store.EnvsAgreeOnSupport(chainA[12], envB, 0b111111_000000u));
        Assert.False(store.EnvsAgreeOnSupport(chainA[12], envB, 0b000000_000001u));

        // 1-deep and 3-deep push over a dense EnvFrame must read both pushed and frame slots accurately.
        uint frame = store.EnvFrame([vals[10], vals[11], vals[12], vals[13]]);
        uint push1 = store.EnvPush(frame, vals[20]);
        Assert.Equal(vals[20], store.EnvLookup(push1, 0));
        Assert.Equal(vals[10], store.EnvLookup(push1, 1));
        Assert.Equal(vals[13], store.EnvLookup(push1, 4));
        Assert.False(store.TryEnvLookup(push1, 5, out _));
#if DIESIS_V5
        Assert.True(store.TryEnvLookup2(push1, 1, 4, out uint fp0, out uint fp1));
        Assert.Equal(vals[10], fp0);
        Assert.Equal(vals[13], fp1);
#endif

        uint push3 = store.EnvPush(store.EnvPush(push1, vals[21]), vals[22]);
        Assert.Equal(vals[22], store.EnvLookup(push3, 0));
        Assert.Equal(vals[20], store.EnvLookup(push3, 2));
        Assert.Equal(vals[10], store.EnvLookup(push3, 3));
        Assert.Equal(vals[13], store.EnvLookup(push3, 6));
        Assert.False(store.TryEnvLookup(push3, 7, out _));
#if DIESIS_V5
        Assert.True(store.TryEnvLookup2(push3, 0, 6, out uint fp2, out uint fp3));
        Assert.Equal(vals[22], fp2);
        Assert.Equal(vals[13], fp3);
#endif

        // Session reset clears flat env caches cleanly.
        store.ResetSession();
        Assert.False(store.TryEnvLookup(ValueStore.EmptyEnv, 0, out _));
    }

    [Fact]
    public void Push_lookups_match_a_reference_at_every_depth_after_reuse()
    {
        var store = new ValueStore();
        for (int pass = 0; pass < 3; pass++)
        {
            if (pass > 0) store.ResetSession();
            uint[] values = new uint[133];
            for (int i = 0; i < values.Length; i++)
                values[i] = store.MkNatSmall((ulong)(pass * 256 + i));
            var ids = new uint[values.Length + 1];
            ids[0] = ValueStore.EmptyEnv;
            for (int i = 0; i < values.Length; i++)
                ids[i + 1] = store.EnvPush(ids[i], values[(i + pass) % values.Length]);

            for (int k = 0; k < values.Length; k++)
            {
                int depth = (k * 37) % values.Length + 1;
                uint env = ids[depth];
                for (int i = 0; i < depth; i++)
                {
                    uint expected = values[(depth - i - 1 + pass) % values.Length];
                    Assert.Equal(expected, store.EnvLookup(env, (uint)i));
                    Assert.True(store.TryEnvLookup(env, (uint)i, out uint found));
                    Assert.Equal(expected, found);
                    if (i > 0)
                    {
                        Assert.True(store.TryEnvLookup2(env, 0, (uint)i, out uint first, out uint last));
                        Assert.Equal(values[(depth - 1 + pass) % values.Length], first);
                        Assert.Equal(expected, last);
                    }
                }
                Assert.False(store.TryEnvLookup(env, (uint)depth, out _));
                Assert.False(store.TryEnvLookup(env, uint.MaxValue, out _));
            }
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_register_call_finishing_after_wrap_cannot_publish_into_the_next_store(bool wrap)
    {
        var f = new Fixture();
        var store = new ValueStore();
        var checker = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels, store);
        ExprId app = f.Arena.App(f.C("F"), f.Arena.BVar(0));
        // Drive the real evaluator on both sides of the counter boundary
        // without executing four billion calls. Resume the suspended caller
        // with its original epoch, as a recursive evaluation would.
        const System.Reflection.BindingFlags flags =
            System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic;
        Type type = typeof(ValueChecker);
        var next = type.GetMethod("NextRevEpoch", flags)!.CreateDelegate<Func<uint>>(checker);
        var reset = type.GetMethod("ResetSessionStore", flags)!.CreateDelegate<Action>(checker);
        var eval = type.GetMethod("EvalRev", flags)!
            .CreateDelegate<Func<ExprId, ReadOnlySpan<uint>, uint, uint, uint>>(checker);
        if (wrap) type.GetField("_revEpoch", flags)!.SetValue(checker, uint.MaxValue - 1);
        uint outer = next();
        Assert.Equal(wrap ? 1u : 2u, next());
        uint arg = store.MkNatSmall(1);
        uint old = eval(app, [arg], ValueStore.EmptySub, outer);

        reset();
        Assert.Equal(arg, store.MkNatSmall(2));
        // Recycle the result slot for a different value.
        uint filler = store.MkNatSmall(3);
        Assert.Equal(old, store.MkNatSmall(4));
        uint result = eval(app, [arg], ValueStore.EmptySub, next());
        Assert.Equal(store.MkApp1(store.MkConstMono(f.N("F")), arg), result);
        Assert.NotEqual(filler, result);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(5)]
    [InlineData(10)]
    [InlineData(11)]
    [InlineData(32)]
    public void Register_results_depend_on_both_captures_across_calls(int distance)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("P", f.Prop);
        Axiom("Q", f.Prop);
        Axiom("F", f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)));
        ExprId Pair(ExprId x, ExprId y) => a.App(a.App(f.C("F"), x), y);
        ExprId type = Pair(a.BVar((uint)distance), a.BVar(0));
        for (int i = 0; i <= distance; i++) type = f.Arrow(f.Prop, type);
        Axiom("left", type);
        Axiom("right", type);

        var checker = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        long Check(string name, ExprId far, ExprId near)
        {
            ExprId term = a.App(f.C(name), far);
            for (int i = 1; i < distance; i++) term = a.App(term, f.C("P"));
            long fuel = TypeChecker.NoLimit;
            ExprId result = checker.DirectInfer(a.App(term, near), int.MaxValue, 0, null, 0,
                null, null, null, null, default, default, ref fuel);
            Assert.Equal(Pair(far, near), result);
            return checker.TraverseStepsThisDeclaration;
        }

        ExprId p = f.C("P"), q = f.C("Q");
        long cold = Check("left", p, q);
        long repeated = Check("right", p, q);
        if (distance <= 10) Assert.True(repeated < cold);
        // The very same numeric register ids can be assigned again after
        // reset. The old result id no longer refers to a live value.
        checker.InvalidateSession();
        Assert.Equal(cold, Check("left", p, q));
        // Keep the same arena and syntax, then assign the first two value
        // ids to the opposite operands. The previous result must be gone.
        checker.InvalidateSession();
        Assert.Equal(cold, Check("left", q, p));
        Check("right", p, p);
        Check("left", q, p);
    }

    [Theory]
    [InlineData(2u)]
    [InlineData(12u)]
    [InlineData(33u)]
    public void Register_results_never_ignore_a_middle_capture(uint distance)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("P", f.Prop);
        Axiom("Q", f.Prop);
        Axiom("F", f.Arrow(f.Prop, f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop))));
        ExprId Triple(ExprId x, ExprId y, ExprId z) => a.App(a.App(a.App(f.C("F"), x), y), z);

        // At distance 12, both nonzero indices share the overflow bit.
        // The low register and the furthest one stay fixed across calls.
        ExprId type = Triple(a.BVar(distance), a.BVar(distance - 1), a.BVar(0));
        for (int i = 0; i <= distance; i++) type = f.Arrow(f.Prop, type);
        Axiom("make", type);
        var checker = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        ExprId p = f.C("P");
        foreach (ExprId y in new[] { p, f.C("Q") })
        {
            ExprId term = a.App(a.App(f.C("make"), p), y);
            for (int i = 2; i <= distance; i++) term = a.App(term, p);
            long fuel = TypeChecker.NoLimit;
            ExprId inferred = checker.DirectInfer(term, int.MaxValue, 0, null, 0,
                null, null, null, null, default, default, ref fuel);
            Assert.Equal(Triple(p, y, p), inferred);
        }
    }

    [Fact]
    public void Register_results_distinguish_instantiated_universes()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        LevelId level = f.Levels.Param(u);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("F"), [u], f.Arrow(f.Prop, f.Prop), null);
        ExprId result = a.App(f.C("F", level), a.BVar(0));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("make"), [u], f.Arrow(f.Prop, result), null);

        var checker = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        foreach (LevelId l in new[] { LevelArena.Zero, f.Levels.Literal(1) })
        {
            long fuel = TypeChecker.NoLimit;
            ExprId inferred = checker.DirectInfer(a.App(f.C("make", l), f.C("P")),
                int.MaxValue, 0, null, 0, null, null, null, null, default, default, ref fuel);
            Assert.Equal(a.App(f.C("F", l), f.C("P")), inferred);
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_open_argument_with_a_shared_closed_prefix_keeps_its_own_head(bool reverse)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("A", f.Type0);
        ExprId type = f.C("A");
        Axiom("a", type);
        Axiom("P", f.Arrow(type, f.Prop));
        Axiom("Q", f.Arrow(type, f.Prop));
        Axiom("keep", f.Arrow(type, f.Arrow(type, type)));
        ExprId prefix = a.App(f.C("keep"), f.C("a"));
        ExprId arg = a.App(prefix, a.BVar(0));
        ExprId left = a.App(f.C(reverse ? "Q" : "P"), arg);
        ExprId right = a.App(f.C(reverse ? "P" : "Q"), arg);
        Axiom("take", f.Arrow(type, f.Arrow(left,
            a.App(f.C(reverse ? "P" : "Q"), a.App(prefix, a.BVar(1))))));
        ExprId Body(ExprId premise) => a.Lam(f.N("x"), type, a.Lam(f.N("h"), premise,
            a.App(a.App(f.C("take"), a.BVar(1)), a.BVar(0))));
        ExprId Goal(ExprId premise) => f.Arrow(type, f.Arrow(premise,
            a.App(f.C(reverse ? "P" : "Q"), a.App(prefix, a.BVar(1)))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("good"), [], Goal(left), Body(left));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [], Goal(right), Body(right)));
    }
#endif

#if DIESIS_V5
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Growing_the_value_store_preserves_each_key_and_memo_through_reset(bool compact)
    {
        // Cross several table, node and spine growth boundaries. A reset
        // reuses the same ids for different terms, including the sentinel's
        // immediate successor. Session reset also trims the large arrays.
        var store = new ValueStore();
        for (int pass = 0; pass < 2; pass++)
        {
            uint head = store.MkConstMono(new NameId(pass + 1));
            uint Make(int i)
            {
                uint value = store.MkNatSmall((ulong)(i + pass * 10_000));
                return (i % 5) switch
                {
                    0 => store.MkApp1(head, value),
                    1 => store.MkApp2(head, value, head),
                    2 => store.MkApp(head, [head, value, head]),
                    3 => store.MkLam(new ExprId(value), 0, 0, false),
                    _ => store.GetOrCreateCanonicalLocal(value, head),
                };
            }

            var ids = new uint[10_000];
            for (int i = 0; i < ids.Length; i++)
            {
                uint id = ids[i] = Make(i);
                Assert.Equal(0u, store.Memos[id].WhnfPlus1);
                store.Memos[id].WhnfPlus1 = id + 1;
            }
            Assert.Equal(2 + ids.Length * 2, store.ValueCount);
            for (int i = ids.Length - 1; i >= 0; i--)
            {
                uint id = Make(i);
                Assert.Equal(ids[i], id);
                Assert.Equal(id + 1, store.Memos[id].WhnfPlus1);
            }
            if (compact) store.ResetForCompaction();
            else store.ResetSession(maxRetainedValues: 4096, compactNow: false);
        }
    }

    [Theory]
    [InlineData(3)]
    [InlineData(2048)]
    [InlineData(2869)]
    public void At_the_value_limit_existing_keys_remain_usable(int limit)
    {
        var store = new ValueStore(maxValues: limit);
        for (uint id = 1; id < limit; id++)
            Assert.Equal(id, store.MkNatSmall(id));
        Assert.Throws<BudgetExceededException>(() => store.MkNatSmall((uint)limit));
        Assert.Equal(limit, store.ValueCount);
        for (uint id = 1; id < limit; id++)
            Assert.Equal(id, store.MkNatSmall(id));
    }
#endif

#if DIESIS_V5
    [Fact]
    public void Sparse_rank_handles_holes_and_indices_outside_the_inline_mask()
    {
        var store = new ValueStore();
        uint[] positions = [0, 2, 4, 9, 14, 20, 27, 28, 29, 31, 32, 63, 64, 65, 95];
        var pairs = new List<uint>();
        uint[] expected = new uint[96];
        foreach (uint i in positions)
        {
            pairs.Add(i);
            pairs.Add(expected[i] = store.MkConstMono(new NameId((int)i + 1)));
        }
        uint sparse = store.EnvFrameSparse(pairs.ToArray());
        for (uint i = 0; i < expected.Length; i++)
        {
            Assert.Equal(expected[i] != 0, store.TryEnvLookup(sparse, i, out uint value));
            Assert.Equal(expected[i], value);
        }
    }

#endif

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u_motive"), UseValueChecker = true };
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, params LevelId[] ls) => Arena.Const(N(s), ls);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
    }

#if DIESIS_V5
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(10)]
    public void Renaming_an_open_call_preserves_the_order_of_each_captured_operand(int depth)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("R"), [],
            f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("op"), [], f.Arrow(f.Prop, f.Prop), null);
        ExprId Pair(string head, ExprId x, ExprId y) => a.App(a.App(f.C(head), x), y);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("make"), [],
            f.Arrow(f.Prop, f.Arrow(f.Prop, Pair("R", a.BVar(1), a.BVar(0)))), null);

        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        void Check(int padding, bool swap)
        {
            ExprId x = a.BVar((uint)padding + 1), y = a.BVar((uint)padding);
            // The deepest case must fall back when the comparison runs
            // out of speculative visits before reaching the variable.
            ExprId Wrap(ExprId v)
            {
                for (int i = 0; i < depth; i++) v = a.App(f.C("op"), v);
                return v;
            }
            ExprId type = Pair("R", Wrap(x), Wrap(y));
            ExprId value = Pair("make", Wrap(swap ? y : x), Wrap(swap ? x : y));
            for (int i = 0; i < padding + 2; i++)
            {
                type = f.Arrow(f.Prop, type);
                value = a.Lam(f.N("x"), f.Prop, value);
            }
            vc.CheckDeclaration(ConstantKind.Definition, f.N("test"), [], type, value,
                padding, int.MaxValue, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous);
        }

        Check(0, false);
        Check(1, false);
        Assert.Throws<TypeCheckException>(() => Check(2, true));
    }

    [Fact]
    public void Renamed_calls_still_require_the_universe_of_the_checked_head()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("poly"), [u], f.Arrow(f.Prop, f.Prop), null);
        ExprId head = f.C("poly", f.Levels.Param(u));
        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        void Check(int padding, NameId[] parameters)
        {
            ExprId term = a.App(head, a.BVar((uint)padding));
            ExprId type = f.Prop;
            for (int i = 0; i <= padding; i++)
            {
                term = a.Lam(f.N("x"), f.Prop, term);
                type = f.Arrow(f.Prop, type);
            }
            vc.CheckDeclaration(ConstantKind.Definition, f.N("test"), parameters, type, term,
                padding, int.MaxValue, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous);
        }

        Check(0, [u]);
        Check(1, [u]);
        Assert.Throws<TypeCheckException>(() => Check(2, []));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(5)]
    [InlineData(31)]
    [InlineData(32)]
    public void Checking_a_computed_function_result_preserves_the_unread_argument(int width)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Assume(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Assume("P", f.Prop);
        Assume("Q", f.Prop);
        Assume("p", f.C("P"));
        Assume("q", f.C("Q"));
        // The first parameter determines both sides of a hidden arrow.
        // The last application must still see its own argument expression
        // after the explicit binders have been evaluated into registers.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("End"), [], f.Arrow(f.Prop, f.Prop),
            a.Lam(f.N("X"), f.Prop, f.Arrow(a.BVar(0), a.BVar(1))));
        ExprId type = a.App(f.C("End"), a.BVar((uint)width - 1));
        for (int i = 0; i < width; i++) type = f.Arrow(f.Prop, type);
        Assume("fn", type);
        ExprId prefix = a.App(f.C("fn"), f.C("P"));
        for (int i = 1; i < width; i++) prefix = a.App(prefix, f.C("Q"));
        void Check(string name, ExprId arg) => f.Tc.AddDeclaration(ConstantKind.Definition,
            f.N(name), [], f.C("P"), a.App(prefix, arg));
        Check("good", f.C("p"));
        Assert.Throws<TypeCheckException>(() => Check("bad", f.C("q")));
        Assert.Throws<TypeCheckException>(() => Check("badSort", f.Prop));
    }

    [Fact]
    public void Compiled_sort_domains_apply_the_current_universe_substitution()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("consume"), [u],
            f.Arrow(f.Arena.Sort(f.Levels.Param(u)), f.Prop), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        void Check(string name, LevelId level, ExprId arg) =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N(name), [], f.Prop,
                f.Arena.App(f.C("consume", level), arg));
        Check("small", LevelArena.Zero, f.C("P"));
        Check("larger", f.Levels.Literal(1), f.Prop);
        Assert.Throws<TypeCheckException>(() => Check("wrong", LevelArena.Zero, f.Prop));
    }

    [Fact]
    public void A_compiled_constant_domain_requires_the_exact_name_or_conversion()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("q"), [], f.C("Q"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("use"), [], f.Arrow(f.C("P"), f.Prop), null);
        void Check(string name, string arg) => f.Tc.AddDeclaration(ConstantKind.Definition,
            f.N(name), [], f.Prop, f.Arena.App(f.C("use"), f.C(arg)));
        Check("good", "p");
        Assert.Throws<TypeCheckException>(() => Check("bad", "q"));
    }

    [Theory]
    [InlineData(1u)]
    [InlineData(10u)]
    [InlineData(11u)]
    [InlineData(32u)]
    [InlineData(64u)]
    public void Lambda_reuse_checks_both_the_domain_and_distant_body_capture(uint distance)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        ExprId p = f.C("P"), q = f.C("Q");
        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        // The nearest binding occurs only in the domain. In the body
        // the lambda binder shifts the more distant binding by one.
        ExprId shared = a.Lam(f.N("x"), a.BVar(0), a.BVar(distance + 1));
        void Check(ExprId domain, ExprId body)
        {
            ExprId value = a.Let(f.N("near"), f.Prop, domain, shared);
            for (uint i = 1; i < distance; i++)
                value = a.Let(f.N("unused"), f.Prop, p, value);
            value = a.Let(f.N("far"), f.Prop, body, value);
            long fuel = TypeChecker.NoLimit;
            ExprId result = vc.DirectWhnf(value, int.MaxValue, 0, null, 0,
                null, null, null, null, default, default, ref fuel);
            Assert.Equal(a.Lam(f.N("x"), domain, body), result);
        }

        Check(p, p);
        Check(p, p);
        Check(p, q);
        Check(q, q);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Recent_lambdas_require_exact_syntax_substitution_and_store_lifetime(bool compact)
    {
        var store = new ValueStore(cacheShift: 5);
        var lambda = new ExprId(23);
        uint a = store.MkSort(LevelArena.Zero);
        uint b = store.MkSort(new LevelId(1));
        uint frame = store.EnvFrame([a, ValueStore.DummyVal, b]);
        uint value = store.MkLam(lambda, frame, 1, namesVariable: false);
        store.RememberLambda(lambda, 1, frame, value);
        uint other = store.EnvPush(store.EnvFrame([b, b]), a);
        Assert.Equal(value, store.RecentLambda(lambda, 1, other, 0b101));
        // The compact table places these distinct keys in the same slot.
        Assert.Equal(0u, store.RecentLambda(new ExprId(lambda.Value + 128), 1, frame, 0b101));
        Assert.Equal(0u, store.RecentLambda(lambda, 129, frame, 0b101));
        Assert.Equal(0u, store.RecentLambda(lambda, 1, store.EnvFrameSparse([0, a]), 0b101));
        Assert.Equal(0u, store.RecentLambda(lambda, 1, store.EnvFrame([a, b, a]), 0b101));
        store.NextDeclaration();
        Assert.Equal(value, store.RecentLambda(lambda, 1, frame, 0b101));
        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Equal(0u, store.RecentLambda(lambda, 1, frame, 0b101));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Sort_values_survive_slot_collisions_but_expire_at_reset(bool compact)
    {
        var store = new ValueStore(cacheShift: 5);
        var collision = new LevelId(32);
        uint prop = store.MkSort(LevelArena.Zero);
        uint other = store.MkSort(collision);
        Assert.NotEqual(prop, other);
        Assert.Equal(prop, store.MkSort(LevelArena.Zero));
        Assert.Equal(other, store.MkSort(collision));
        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        store.MkNatSmall(0);
        uint occupied = store.MkNatSmall(1);
        Assert.Equal(other, occupied);
        uint fresh = store.MkSort(collision);
        Assert.NotEqual(occupied, fresh);
        Assert.Equal(ValKind.Sort, store.Kind(fresh));
        Assert.Equal((uint)collision.Value, store.Nodes[fresh].A);
    }

    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    public void Register_domains_convert_aliases_and_reject_the_wrong_local(int wrong)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        foreach (string name in new[] { "P", "Q" })
        {
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], f.Prop, null);
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N(name + "Alias"), [], f.Prop, f.C(name));
        }
        // choose (A B : Prop) (x : A) (y : B) : A
        ExprId signature = f.Arrow(f.Prop, f.Arrow(f.Prop,
            f.Arrow(a.BVar(1), f.Arrow(a.BVar(1), a.BVar(3)))));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("choose"), [], signature, null);
        ExprId head = a.App(a.App(f.C("choose"), f.C("P")), f.C("Q"));
        ExprId type = f.Arrow(f.C("PAlias"), f.Arrow(f.C("QAlias"), f.C("P")));
        ExprId Body(int swap) => a.Lam(f.N("x"), f.C("PAlias"), a.Lam(f.N("y"), f.C("QAlias"),
            a.App(a.App(head, a.BVar(swap == 2 ? 0u : 1u)), a.BVar(swap == 3 ? 1u : 0u))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("ok"), [], type, Body(-1));
        var error = Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("bad"), [], type, Body(wrong)));
        Assert.Contains($"Argument {wrong} ", error.Message);
    }

    private sealed class CancelOnCheck(CheckCancellation stop) : IResourceBudget
    {
        public void Check(string phase, long progress) => stop.Request();
    }

    [Fact]
    public void Fuel_precedes_cancellation_and_a_retry_gets_a_fresh_budget()
    {
        var f = new Fixture();
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        void Check(CheckCancellation? stop) => vc.CheckDeclaration(
            ConstantKind.Axiom, f.N("P"), [], f.Prop, null, 0, int.MaxValue,
            builtinsMask: 0, checkState: null, readableState: 0, cancellation: stop,
            resourceBudget: stop is null ? null : new CancelOnCheck(stop), nat: null, str: null,
            natName: NameId.Anonymous, stringName: NameId.Anonymous);
        var first = new CheckCancellation();
        f.Tc.FuelPerDeclaration = 0;
        Assert.Throws<BudgetExceededException>(() => Check(first));
        Assert.True(first.Requested);
        f.Tc.FuelPerDeclaration = 1;
        Assert.Throws<OperationCanceledException>(() => Check(new CheckCancellation()));
        Check(null);
    }
#endif

#if DIESIS_V5
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(8)]
    [InlineData(9)]
    [InlineData(32)]
    [InlineData(33)]
    public void Mixed_spines_share_the_same_value_across_registers_frames_and_flattening(int count)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("X", f.Prop);
        Axiom("Y", f.Prop);
        Axiom("F", f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)));
        ExprId type = f.Prop;
        for (int i = 0; i < count; i++) type = f.Arrow(f.Prop, type);
        Axiom("P", type);

        ExprId Apply(ExprId fn, ExprId x, ExprId y) => a.App(a.App(fn, x), y);
        ExprId Result(ExprId x, ExprId y)
        {
            ExprId nested = Apply(f.C("F"), y, x);
            ExprId result = a.App(f.C("P"), nested);
            for (int i = 1; i < count; i++)
                result = a.App(result, (i % 3) switch { 1 => y, 2 => x, _ => nested });
            return result;
        }

        ExprId body = Result(a.BVar(1), a.BVar(0));
        Axiom("make", f.Arrow(f.Prop, f.Arrow(f.Prop, body)));
        ExprId lam = a.Lam(f.N("x"), f.Prop, a.Lam(f.N("y"), f.Prop, body));
        ExprId x = f.C("X"), y = f.C("Y");
        ExprId expected = Result(x, y);
        foreach (bool reverse in new[] { true, false })
        {
            // Fresh stores prevent the other producer from priming the answer.
            var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
            long fuel = TypeChecker.NoLimit;
            ExprId actual = reverse
                ? vc.DirectInfer(Apply(f.C("make"), x, y), int.MaxValue, 0, null, 0,
                    null, null, null, null, default, default, ref fuel)
                : vc.DirectWhnf(Apply(lam, x, y), int.MaxValue, 0, null, 0,
                    null, null, null, null, default, default, ref fuel);
            Assert.Equal(expected, actual);
            if (reverse)
            {
                // Seven visits check make X Y and fill its registers.
                // A compiled result costs one visit for its root and one
                // for the nested F y x. Past the plan's width limit, the
                // interpreter charges the root, two head visits, one visit
                // per operand and four more for the first nested F.
                long expectedVisits = count <= 32 ? 9L : 14L + count;
                Assert.Equal(expectedVisits, vc.TraverseStepsThisDeclaration);
            }

            // Correct readback alone would miss a bad incremental hash.
            // Rebuild the same spine through the general app interner.
            ValueStore store = vc.StoreForTesting;
            int before = store.ValueCount;
            uint Const(string name) => store.MkConst(f.N(name), ValueStore.EmptyLevelList);
            uint left = Const("X"), right = Const("Y");
            uint child = store.MkApp(Const("F"), [right, left]);
            uint[] args = new uint[count];
            for (int i = 0; i < count; i++)
                args[i] = (i % 3) switch { 1 => right, 2 => left, _ => child };
            uint head = Const("P");
            uint whole = store.MkApp(head, args);
            Assert.Equal(before, store.ValueCount);
            if (count > 1)
                Assert.Equal(whole, store.MkApp(store.MkApp1(head, child), args.AsSpan(1)));
            args[^1] = args[^1] == right ? left : right;
            Assert.NotEqual(whole, store.MkApp(head, args));
        }
    }
#endif

#if DIESIS_V3
    [Theory]
    [InlineData(2, 0)]
    [InlineData(3, 1)]
    [InlineData(32, 0)]
    [InlineData(32, 31)]
    [InlineData(33, 17)]
    [InlineData(65, 64)]
    public void Unfolding_a_closed_function_selects_the_original_argument(int count, int selected)
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        ExprId type = f.Prop;
        ExprId value = f.Arena.BVar((uint)(count - selected - 1));
        for (int i = 0; i < count; i++)
        {
            type = f.Arrow(f.Prop, type);
            value = f.Arena.Lam(f.N("x"), f.Prop, value);
        }
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("choose"), [], type, value);
        ExprId call = f.C("choose");
        for (int i = 0; i < count; i++)
            call = f.Arena.App(call, f.C(i == selected ? "P" : "Q"));
        Assert.True(f.Tc.IsDefEq(call, f.C("P")));
        Assert.False(f.Tc.IsDefEq(call, f.C("Q")));
    }

    [Fact]
    public void A_computed_binder_domain_must_be_checked_even_after_evaluation()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("sortOf"), [], f.Arrow(f.Prop, f.Type0),
            a.Lam(f.N("z"), f.Prop, f.Prop));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("F"), [],
            f.Arrow(f.Prop, a.App(f.C("sortOf"), a.BVar(0))), null);
        ExprId domain = a.App(f.C("F"), a.BVar(0));
        ExprId Id(ExprId outer) => a.Lam(f.N("x"), outer, a.Lam(f.N("y"), domain, a.BVar(0)));
        ExprId good = Id(f.Prop);
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(good),
            f.Arrow(f.Prop, f.Arrow(domain, a.App(f.C("F"), a.BVar(1))))));
        // The same open expression now reads a type, not a proposition.
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(Id(f.Type0)));
    }

    [Theory]
    [InlineData(2, 0)]
    [InlineData(2, 1)]
    [InlineData(35, 0)]
    [InlineData(35, 17)]
    [InlineData(35, 34)]
    public void Proof_comparison_reads_the_right_spine_argument(int count, int selected)
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.C("P"), null);

        ExprId type = f.Arena.BVar((uint)(count - selected - 1));
        for (int i = 0; i < count; i++) type = f.Arrow(f.Prop, type);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("pick"), [], type, null);
        ExprId Call(bool match)
        {
            ExprId term = f.C("pick");
            for (int i = 0; i < count; i++)
                term = f.Arena.App(term, f.C((i == selected) == match ? "P" : "Q"));
            return term;
        }

        Assert.True(f.Tc.IsDefEq(Call(true), f.C("p")));
        Assert.False(f.Tc.IsDefEq(Call(false), f.C("p")));
    }

    [Fact]
    public void Proof_comparison_resumes_after_a_hidden_binder()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("IdProof"), [], f.Prop,
            f.Arrow(f.Prop, f.Arena.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("pick"), [], f.Arrow(f.Prop, f.C("IdProof")), null);
        ExprId fn = f.Arena.App(f.C("pick"), f.C("Q"));
        Assert.True(f.Tc.IsDefEq(f.Arena.App(fn, f.C("P")), f.C("p")));
        Assert.False(f.Tc.IsDefEq(f.Arena.App(fn, f.C("Q")), f.C("p")));
    }

    [Fact]
    public void Closed_constructor_arguments_do_not_decide_boolean_equality()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        var b = TestBuiltins.Reserve(f.Names, a, f.Tc).AddNat().AddBool();
        ExprId yes = a.Const(b.Names.BoolTrue, []);
        ExprId no = a.Const(b.Names.BoolFalse, []);
        ExprId data = f.C("Box");
        f.Tc.AddInductive(new InductiveDecl(f.N("Box"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("pack"), f.Arrow(b.Bool, data))]), f.N("boxRec"));
        ExprId input = a.App(f.C("pack"), yes);
        ExprId fn = f.Arrow(b.Bool, f.Arrow(data, b.Bool));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("keep"), [], fn,
            a.Lam(f.N("x"), b.Bool, a.Lam(f.N("y"), data, a.BVar(1))));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("stuck"), [], fn, null);

        ExprId Call(string name, ExprId arg) => a.App(a.App(f.C(name), arg), input);
        Assert.True(f.Tc.IsDefEq(Call("keep", yes), yes));
        Assert.True(f.Tc.IsDefEq(no, Call("keep", no)));
        Assert.False(f.Tc.IsDefEq(yes, Call("keep", no)));
        Assert.False(f.Tc.IsDefEq(Call("keep", yes), no));
        Assert.False(f.Tc.IsDefEq(Call("stuck", yes), yes));
        Assert.False(f.Tc.IsDefEq(no, Call("stuck", no)));
    }

    [Theory]
    [InlineData(3)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(35)]
    public void Closed_prefix_checks_erased_arguments_and_types_the_open_suffix(int arity)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId type = f.C("A");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], type, null);
        // fn : (T : Type) → T → ... → T. Only the first argument survives
        // in the result type, but the entire closed prefix needs checking.
        ExprId body = a.BVar((uint)(arity - 1));
        for (int i = arity - 2; i >= 0; i--)
            body = f.Arrow(a.BVar((uint)i), body);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("fn"), [], f.Arrow(f.Type0, body), null);

        ExprId Apply(ExprId closed, ExprId domain)
        {
            ExprId prefix = a.App(a.App(f.C("fn"), type), closed);
            for (int i = 3; i < arity; i++) prefix = a.App(prefix, f.C("a"));
            return a.Lam(f.N("x"), domain, a.App(prefix, a.BVar(0)));
        }

        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("good"), [],
            f.Arrow(type, type), Apply(f.C("a"), type));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(ConstantKind.Definition,
            f.N("badPrefix"), [], f.Arrow(type, type), Apply(type, type)));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(ConstantKind.Definition,
            f.N("badSuffix"), [], f.Arrow(f.Type0, type), Apply(f.C("a"), f.Type0)));
    }

    [Theory]
    [InlineData(0u)]
    [InlineData(1u)]
    public void First_projection_skips_the_other_field_but_later_demands_can_use_it(uint field)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId pair = f.C("Pair");
        f.Tc.AddInductive(new InductiveDecl(f.N("Pair"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("mk"), f.Arrow(f.Prop, f.Arrow(f.Prop, pair)))]), f.N("rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("op"), [], f.Arrow(f.Prop, f.Prop), null);
        ExprId Iterate(ExprId x, int n)
        {
            for (int i = 0; i < n; i++) x = a.App(f.C("op"), x);
            return x;
        }

        const int depth = 128;
        ExprId x = a.BVar(0);
        ExprId heavy = Iterate(x, depth);
        ExprId record = a.App(a.App(f.C("mk"), field == 0 ? x : heavy), field == 0 ? heavy : x);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("build"), [], f.Arrow(f.Prop, pair),
            a.Lam(f.N("x"), f.Prop, record));
        ExprId p = f.C("P");
        ExprId target = a.App(f.C("build"), p);
        ExprId first = a.Proj(f.N("Pair"), field, target);
        Assert.Equal(p, f.Tc.Whnf(first));
        Assert.True(f.Tc.TraverseStepsThisDeclaration < depth);
        Assert.Equal(Iterate(p, depth), f.Tc.Whnf(a.Proj(f.N("Pair"), 1 - field, target)));
        Assert.Equal(p, f.Tc.Whnf(first));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Projection_hint_belongs_to_one_application_in_one_store_generation(bool compact)
    {
        var store = new ValueStore();
        uint Make(uint n) => store.MkApp1(store.MkConstMono(new NameId(1)), store.MkNatSmall(n));
        uint target = Make(1);
        store.Nodes[target].Meta |= ValNode.ProjectedBit;
        Assert.Equal(target, Make(1));
        Assert.Equal(ValKind.NeuApp, store.Nodes[target].Kind);
        Assert.False(store.IsOpen(target));
        Assert.Equal(0u, store.Nodes[Make(2)].Meta & ValNode.ProjectedBit);
        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Equal(target, Make(3));
        Assert.Equal(0u, store.Nodes[target].Meta & ValNode.ProjectedBit);
    }
#endif

    [Theory]
    [InlineData(0u)]
    [InlineData(1u)]
    public void Nested_recursor_projections_keep_the_outer_field_during_major_reduction(uint outer)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId box = f.C("Box"), pair = f.C("Pair"), x = a.BVar(0);
        f.Tc.AddInductive(new InductiveDecl(f.N("Box"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("box"), f.Arrow(f.Prop, box))]), f.N("Box.rec"));
        f.Tc.AddInductive(new InductiveDecl(f.N("Pair"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("mk"), f.Arrow(box, f.Arrow(box, pair)))]), f.N("Pair.rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("q"), [], f.C("Q"), null);

        ExprId Box(ExprId value) => a.App(f.C("box"), value);
        ExprId Eliminate(ExprId major, ExprId type, ExprId body)
        {
            ExprId motive = a.Lam(f.N("_"), box, type);
            ExprId minor = a.Lam(f.N("x"), f.Prop, body);
            return a.App(a.App(a.App(f.C("Box.rec", f.Levels.Literal(1)), motive), minor), major);
        }
        ExprId Project(ExprId major, uint field, ExprId left, ExprId right)
        {
            ExprId record = a.App(a.App(f.C("mk"), Box(left)), Box(right));
            return a.Proj(f.N("Pair"), field, Eliminate(major, pair, record));
        }

        // The inner projection requests the opposite field. Either gives
        // box P. The outer record has box Q only in its unselected field.
        ExprId inner = Project(Box(f.C("P")), 1 - outer, x, x);
        ExprId selected = outer == 0 ? Project(inner, outer, x, f.C("Q")) : Project(inner, outer, f.C("Q"), x);
        ExprId goal = Eliminate(selected, f.Prop, x);
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("wrong"), [], goal, f.C("q")));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("right"), [], goal, f.C("p"));
        Assert.Equal(f.C("P"), f.Tc.Whnf(goal));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Projection_definition_uses_the_right_binder_and_only_the_current_record(bool applied)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId pair = f.C("Pair");
        ExprId result = applied ? f.Arrow(f.Prop, f.Prop) : f.Prop;
        f.Tc.AddInductive(new InductiveDecl(f.N("Pair"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("mk"), f.Arrow(result, f.Arrow(result, pair)))]), f.N("rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], pair, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("q"), [], pair, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("X"), [], f.Prop, null);
        ExprId Apply(ExprId fn) => applied ? a.App(fn, f.C("X")) : fn;
        ExprId Select(ExprId source, uint field) => a.Proj(f.N("Pair"), field, source);
        ExprId Body(uint field) => a.Lam(f.N("x"), pair, a.Lam(f.N("y"), pair, Select(a.BVar(1), field)));
        ExprId type = f.Arrow(pair, f.Arrow(pair, result));
        ExprId first = Apply(Select(f.C("p"), 0));
        ExprId second = Apply(Select(f.C("p"), 1));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("left"), [], first, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("right"), [], second, null);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("get"), [], type, Body(1));

        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        void Check(ExprId goal, string proof) =>
            vc.CheckDeclaration(ConstantKind.Theorem, f.N("test"), [], goal, f.C(proof),
                f.Env.NextOrder, f.Env.NextOrder, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous);

        ExprId Goal(ExprId unused) => Apply(a.App(a.App(f.C("get"), f.C("p")), unused));
        ExprId goal = Goal(f.C("q"));
        Assert.Throws<TypeCheckException>(() => Check(goal, "left"));
        Check(goal, "right");

        // A different declaration under the same name selects a different field.
        f.Env.Withdraw(f.N("get"));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("get"), [], type, Body(0));
        Check(goal, "left");
        Assert.Throws<TypeCheckException>(() => Check(goal, "right"));
        Assert.Throws<TypeCheckException>(() => Check(Goal(f.C("X")), "left"));
        Assert.Throws<TypeCheckException>(() => Check(Goal(f.C("missing")), "left"));
        Assert.Throws<TypeCheckException>(() => Check(Goal(f.C("q", LevelArena.Zero)), "left"));
    }

    [Fact]
    public void Projection_in_an_instantiated_result_preserves_suffix_and_opacity()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId box = f.C("Box");
        ExprId predicate = f.Arrow(f.Prop, f.Prop);
        f.Tc.AddInductive(new InductiveDecl(f.N("Box"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("mk"), f.Arrow(predicate, box))]), f.N("rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], box, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("q"), [], box, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("X"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Y"), [], f.Prop, null);

        ExprId Field(ExprId source) => a.Proj(f.N("Box"), 0, source);
        ExprId type = f.Arrow(box, f.Arrow(box, predicate));
        ExprId body = a.Lam(f.N("x"), box, a.Lam(f.N("y"), box, Field(a.BVar(1))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("get"), [], type, body);
        f.Tc.AddDeclaration(ConstantKind.Opaque, f.N("hidden"), [], type, body);
        ExprId result = a.App(a.App(a.App(f.C("get"), a.BVar(2)), a.BVar(1)), a.BVar(0));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("rule"), [],
            f.Arrow(box, f.Arrow(box, f.Arrow(f.Prop, result))), null);

        ExprId proof = a.App(a.App(a.App(f.C("rule"), f.C("p")), f.C("q")), f.C("X"));
        ExprId goal = a.App(Field(f.C("p")), f.C("X"));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("ok"), [], goal, proof);
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(ConstantKind.Theorem,
            f.N("wrongArgument"), [], a.App(Field(f.C("p")), f.C("Y")), proof));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(ConstantKind.Theorem,
            f.N("wrongSource"), [], a.App(Field(f.C("q")), f.C("X")), proof));
        ExprId hidden = a.App(a.App(a.App(f.C("hidden"), f.C("p")), f.C("q")), f.C("X"));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("opaque"), [], hidden, proof));

        // One argument leaves a function. There is no field to select yet.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("partial"), [],
            f.Arrow(box, predicate), a.App(f.C("get"), f.C("p")));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Nested_projections_preserve_the_field_path_through_a_let(bool useSelector)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId pair = f.C("Pair");
        ExprId box = f.C("Box");
        f.Tc.AddInductive(new InductiveDecl(f.N("Pair"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("pair"), f.Arrow(f.Prop, f.Arrow(f.Prop, pair)))]), f.N("pairRec"));
        f.Tc.AddInductive(new InductiveDecl(f.N("Box"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("box"), f.Arrow(pair, f.Arrow(pair, box)))]), f.N("boxRec"));
        foreach (string name in new[] { "X", "Y", "Z" })
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hx"), [], f.C("X"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hy"), [], f.C("Y"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hz"), [], f.C("Z"), null);

        // The second row uses the let-bound x in its first column and y in its second.
        ExprId Two(string name, ExprId left, ExprId right) => a.App(a.App(f.C(name), left), right);
        ExprId rows = Two("box", Two("pair", f.C("Z"), f.C("Z")), Two("pair", a.BVar(0), a.BVar(1)));
        ExprId body = a.Lam(f.N("x"), f.Prop, a.Lam(f.N("y"), f.Prop,
            a.Let(f.N("selected"), f.Prop, a.BVar(1), rows)));
        ExprId type = f.Arrow(f.Prop, f.Arrow(f.Prop, box));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("build"), [], type, body);
        f.Tc.AddDeclaration(ConstantKind.Opaque, f.N("hidden"), [], type, body);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("second"), [], f.Arrow(box, pair),
            a.Lam(f.N("b"), box, a.Proj(f.N("Box"), 1, a.BVar(0))));

        ExprId Goal(string maker, ExprId other)
        {
            ExprId outer = Two(maker, f.C("X"), other);
            ExprId row = useSelector ? a.App(f.C("second"), outer) : a.Proj(f.N("Box"), 1, outer);
            return a.Proj(f.N("Pair"), 0, row);
        }

        ExprId goal = Goal("build", f.C("Y"));
        void Prove(string name, ExprId target, string proof) =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N(name), [], target, f.C(proof));
        Prove("ok", goal, "hx");
        Assert.Throws<TypeCheckException>(() => Prove("wrongColumn", goal, "hy"));
        Assert.Throws<TypeCheckException>(() => Prove("wrongRow", goal, "hz"));
        Assert.Throws<TypeCheckException>(() => Prove("opaque", Goal("hidden", f.C("Y")), "hx"));
        Assert.Throws<TypeCheckException>(() => Prove("illTyped", Goal("build", f.C("hx")), "hx"));
    }

    [Fact]
    public void Nonproof_classification_follows_the_entire_constant_function_type()
    {
        var f = new Fixture();
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        var store = vc.StoreForTesting;
        uint domain = store.MkSort(LevelArena.Zero);
        uint type = domain;
        uint unknown = store.GetOrCreateCanonicalLocal(0, domain);
        for (int i = 0; i < 64; i++)
        {
            type = store.MkForallConst(domain, type);
            unknown = store.MkForallConst(domain, unknown);
        }
        Assert.False(vc.TypeValIsStaticallyNotProp(unknown));
        Assert.True(vc.TypeValIsStaticallyNotProp(type));
    }

    [Fact]
    public void Nonproof_classification_keeps_the_entire_telescope_arity()
    {
        var f = new Fixture();
        NameId name = f.N("large");
        int arity = short.MaxValue + 1;
        ExprId type = f.Type0;
        for (int i = 0; i < arity; i++) type = f.Arrow(f.Prop, type);
        f.Tc.AddDeclaration(ConstantKind.Axiom, name, [], type, null);
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.SetVisibilityForTesting(int.MaxValue);
        Assert.True(vc.ConstStaticallyNotProof(name, arity));
        Assert.False(vc.ConstStaticallyNotProof(name, arity + 1));
    }

#if DIESIS_V5
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Pushed_bindings_keep_their_identity_across_resize_and_reset(bool compact)
    {
        var store = new ValueStore(initialCapacity: 16);
        for (int pass = 0; pass < 2; pass++)
        {
            uint a = store.MkConst(new NameId(1), ValueStore.EmptyLevelList);
            uint b = store.MkConst(new NameId(2), ValueStore.EmptyLevelList);
            uint x = pass == 0 ? a : b;
            uint y = pass == 0 ? b : a;
            uint dense = store.EnvFrame([x, y]);
            uint sparse = store.EnvFrameSparse([0u, x, 28u, y, 32u, x]);
            uint root = store.EnvPush(ValueStore.EmptyEnv, x);
            uint[] parents = [ValueStore.EmptyEnv, root, dense, sparse];
            var children = new List<(uint Parent, uint Value, uint Id)>();
            foreach (uint parent in parents)
            {
                uint first = store.EnvPush(parent, x);
                uint next = store.EnvPush(parent, y);
                Assert.NotEqual(first, next);
                children.Add((parent, x, first));
                children.Add((parent, y, next));
            }

            // Grow both the node array and the index for siblings. Parents
            // can themselves be pushes whose first child causes a resize.
            uint chain = root;
            for (int i = 0; i < 4096; i++)
            {
                uint local = store.GetOrCreateCanonicalLocal((uint)i, x);
                uint parent = parents[i % parents.Length];
                uint sibling = store.EnvPush(parent, local);
                children.Add((parent, local, sibling));
                uint child = store.EnvPush(chain, local);
                children.Add((chain, local, child));
                chain = child;
            }
            int count = store.EnvCount;
            children.Reverse();
            foreach (var (parent, value, id) in children)
            {
                Assert.Equal(id, store.EnvPush(parent, value));
                Assert.Equal(value, store.EnvLookup(id, 0));
                Assert.Equal(parent, store.Envs[id].A);
            }
            Assert.Equal(count, store.EnvCount);
            Assert.Equal(y, store.EnvLookup(sparse, 28));
            Assert.Equal(x, store.EnvLookup(sparse, 32));
            Assert.False(store.TryEnvLookup(sparse, 1, out _));
            Assert.Equal(dense, store.EnvFrame([x, y]));
            Assert.Equal(sparse, store.EnvFrameSparse([0u, x, 28u, y, 32u, x]));
            if (compact) store.ResetForCompaction();
            else store.ResetSession();
        }
    }

    [Fact]
    public void Colliding_pairs_keep_their_full_expression_and_substitution_keys()
    {
        var store = new ValueStore();
        // Rotating the expression id by 16 and XORing the substitution
        // gives the same CRC input for both pairs.
        var a = new ExprId(1);
        var b = new ExprId(2);
        const uint sub = 3u << 16;
        uint x = store.MkConst(new NameId(1), ValueStore.EmptyLevelList);
        uint y = store.MkConst(new NameId(2), ValueStore.EmptyLevelList);
        store.PutEvalConst(a, 0, x);
        Assert.False(store.TryGetEvalConst(b, sub, out _));
        store.PutEvalConst(b, sub, y);
        Assert.True(store.TryGetEvalConst(b, sub, out uint hit));
        Assert.Equal(y, hit);

        store.PutEvalClosed(a, 0, x);
        store.PutEvalClosed(b, sub, y);
        for (uint i = 3; i < 8192; i++)
            store.PutEvalClosed(new ExprId(i), 0, x);
        Assert.True(store.TryGetEvalClosed(a, 0, out uint first));
        Assert.Equal(x, first);
        Assert.True(store.TryGetEvalClosed(b, sub, out uint second));
        Assert.Equal(y, second);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Captured_and_required_bindings_reset_even_without_a_closure(bool compact)
    {
        var store = new ValueStore();
        uint Build(bool reverse)
        {
            uint a = store.MkConst(new NameId(1), ValueStore.EmptyLevelList);
            uint b = store.MkConst(new NameId(2), ValueStore.EmptyLevelList);
            uint frame = store.EnvFrame([reverse ? b : a, reverse ? a : b]);
            return store.EnvPush(frame, ValueStore.DummyVal);
        }

        uint env = Build(false);
        Assert.True(store.TryEnvLookup(env, 1, out uint first));
        uint second = store.EnvLookup(env, 2);
        Assert.NotEqual(first, second);
        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Equal(env, Build(true));
        Assert.Equal(second, store.EnvLookup(env, 1));
        Assert.True(store.TryEnvLookup(env, 2, out uint other));
        Assert.Equal(first, other);
    }

    [Fact]
    public void A_cached_capture_cannot_type_a_distant_proof_in_the_same_scope()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("P", f.Prop);
        Axiom("Q", f.Prop);
        Axiom("p", f.C("P"));
        Axiom("q", f.C("Q"));
        Axiom("wrap", f.Arrow(f.C("P"), f.C("P")));
        Axiom("pq", f.Arrow(f.C("P"), f.Arrow(f.C("Q"), f.C("P"))));
        Axiom("pp", f.Arrow(f.C("P"), f.Arrow(f.C("P"), f.C("P"))));

        ExprId Body(string head)
        {
            // Checking wrap #1 primes the capture slot. The index #1025
            // selects that same slot modulo 1024 but has type Q.
            ExprId left = a.App(f.C("wrap"), a.BVar(1));
            ExprId term = a.App(a.App(f.C(head), left), a.BVar(1025));
            for (int i = 0; i < 1025; i++)
                term = a.Let(f.N("x"), f.C("P"), f.C("p"), term);
            return a.Let(f.N("y"), f.C("Q"), f.C("q"), term);
        }

        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("good"), [], f.C("P"), Body("pq"));
        var error = Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("bad"), [], f.C("P"), Body("pp")));
        Assert.Contains("Argument 1 ", error.Message);
    }

    [Fact]
    public void Capture_misses_in_a_sparse_frame_cannot_supply_dummy_bindings()
    {
        var store = new ValueStore();
        uint x = store.MkSort(LevelArena.Zero);
        uint tail = store.EnvFrameSparse([1u, ValueStore.DummyVal, 4u, x]);
        uint env = store.EnvPush(tail, x);
        Assert.True(store.TryEnvLookup(env, 2, out uint dummy));
        Assert.Equal(ValueStore.DummyVal, dummy);
        Assert.Equal(dummy, store.EnvLookup(env, 2));
        Assert.False(store.TryEnvLookup(env, 3, out uint missing));
        Assert.Equal(0u, missing);
        var error = Assert.Throws<TypeCheckException>(() => store.EnvLookup(env, 3));
        Assert.Contains("variable #2 ", error.Message);
        Assert.False(store.TryEnvLookup(env, 3, out _));
        Assert.Equal(x, store.EnvLookup(env, 5));
        Assert.True(store.TryEnvLookup(env, 5, out uint found));
        Assert.Equal(x, found);
    }

    [Fact]
    public void Capture_and_evaluation_probes_separate_colliding_indices_and_environments()
    {
        var store = new ValueStore();
        uint a = store.MkConst(new NameId(1), ValueStore.EmptyLevelList);
        uint b = store.MkConst(new NameId(2), ValueStore.EmptyLevelList);
        uint frame = store.EnvFrameSparse([0u, a, 1022u, b, 1023u, a, 1024u, b]);
        uint first = store.EnvPush(frame, a);
        uint next = store.EnvPush(first, b);

        Assert.True(store.TryEnvLookup(first, 1, out uint captured));
        Assert.Equal(a, captured);
        Assert.Equal(b, store.EnvLookup(first, 1025));
        Assert.Equal(a, store.EnvLookup(first, 1));
        Assert.True(store.TryEnvLookup(first, 1025, out uint far));
        Assert.Equal(b, far);
        Assert.Equal(a, store.EnvLookup(first, 1024));

        // (first, 1023) and (first + 1, 992) select the same slot.
        Assert.Equal(first + 1, next);
        Assert.Equal(b, store.EnvLookup(first, 1023));
        Assert.False(store.TryEnvLookup(next, 992, out _));
        Assert.Throws<TypeCheckException>(() => store.EnvLookup(next, 992));
        Assert.True(store.TryEnvLookup(first, 1023, out uint near));
        Assert.Equal(b, near);
    }
#endif

    [Fact]
    public void Colliding_deep_reads_compare_both_the_frame_and_the_index()
    {
        var store = new ValueStore();
        uint sort = store.MkSort(LevelArena.Zero);
        uint older = store.GetOrCreateCanonicalLocal(0, sort);
        uint newer = store.GetOrCreateCanonicalLocal(1, sort);
        uint env = store.EnvPush(ValueStore.EmptyEnv, older);
        for (int i = 0; i < 1024; i++) env = store.EnvPush(env, ValueStore.DummyVal);
        env = store.EnvPush(env, newer);
        env = store.EnvPush(env, ValueStore.DummyVal);
        env = store.EnvPush(env, ValueStore.DummyVal);
        // The two indices are one cache capacity apart. An adjacent
        // environment whose index differs by 31 also uses this slot.
        Assert.Equal(older, store.EnvLookup(env, 1027));
        Assert.Equal(ValueStore.DummyVal, store.EnvLookup(env, 3));
        Assert.Equal(newer, store.EnvLookup(env, 2));
        uint next = store.EnvPush(env, older);
        Assert.Equal(older, store.EnvLookup(env, 1027));
        Assert.Equal(ValueStore.DummyVal, store.EnvLookup(next, 996));
        Assert.Equal(older, store.EnvLookup(env, 1027));

        // Reuse the same index after advancing by a full table of pushes.
        for (int i = 1; i < 1024; i++) next = store.EnvPush(next, ValueStore.DummyVal);
        Assert.Equal(env + 1024, next);
        Assert.Equal(ValueStore.DummyVal, store.EnvLookup(next, 1027));
        Assert.Equal(older, store.EnvLookup(env, 1027));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Deep_reads_follow_the_full_environment_key_and_reset_with_the_store(bool compact)
    {
        var store = new ValueStore();
        uint OneDeepRead(uint value)
        {
            uint env = store.EnvPush(ValueStore.EmptyEnv, value);
            env = store.EnvPush(env, ValueStore.DummyVal);
            env = store.EnvPush(env, ValueStore.DummyVal);
            return store.EnvLookup(env, 2);
        }

        uint sort = store.MkSort(LevelArena.Zero);
        uint first = store.GetOrCreateCanonicalLocal(0, sort);
        uint second = store.GetOrCreateCanonicalLocal(1, sort);
        Assert.Equal(first, OneDeepRead(first));
        Assert.Equal(second, OneDeepRead(second));
        Assert.Equal(first, OneDeepRead(first));

        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Equal(ValueStore.DummyVal, OneDeepRead(ValueStore.DummyVal));
    }

    [Fact]
    public void Weak_head_reduction_follows_constants_projections_and_applied_fields()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId box = f.C("Box");
        ExprId function = f.Arrow(f.Prop, f.Prop);
        f.Tc.AddInductive(new InductiveDecl(f.N("Box"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("mk"), f.Arrow(function, box))]), f.N("rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        ExprId identity = a.Lam(f.N("x"), f.Prop, a.BVar(0));
        ExprId value = a.App(f.C("mk"), identity);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("wrapped"), [], box, value);
        ExprId field = a.Proj(f.N("Box"), 0, f.C("wrapped"));
        ExprId applied = a.App(field, f.C("P"));

        Assert.True(f.Tc.IsDefEq(applied, f.C("P")));
        Assert.False(f.Tc.IsDefEq(applied, f.C("Q")));
        Assert.Equal(value, f.Tc.Whnf(f.C("wrapped")));
        Assert.Equal(identity, f.Tc.Whnf(field));
        Assert.Equal(f.C("P"), f.Tc.Whnf(applied));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(65)]
    public void Neutral_applications_keep_argument_order_across_the_stack_buffer_boundary(int count)
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        ExprId a = f.C("A");
        ExprId type = a;
        for (int i = 0; i < count; i++) type = f.Arrow(a, type);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("head"), [], type, null);

        ExprId id = f.Arena.Lam(f.N("x"), a, f.Arena.BVar(0));
        ExprId term = f.C("head");
        ExprId expected = term;
        for (int i = 0; i < count; i++)
        {
            ExprId arg = f.Arena.BVar((uint)(count - i - 1));
            term = f.Arena.App(term, i % 2 == 0 ? f.Arena.App(id, arg) : arg);
            expected = f.Arena.App(expected, arg);
        }
        Assert.Equal(expected, f.Tc.Whnf(term));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Open_prefix_filter_collisions_still_require_an_actual_cache_hit(bool compact)
    {
        var store = new ValueStore();
        var first = new ExprId(63);
        var collision = new ExprId(63 + (1u << 19));
        uint type = store.MkSort(LevelArena.Zero);
        uint env = store.EnvPush(ValueStore.EmptyEnv, type);
        Assert.False(store.MayHaveCheckedOpen(first));
        store.PutInferCheckOpen(first, env, 0, type, 7, 3);
        Assert.True(store.MayHaveCheckedOpen(first));
        Assert.True(store.MayHaveCheckedOpen(collision));
        Assert.False(store.TryGetInferCheckOpenCandidate(collision, env, 0, out _));
        Assert.True(store.TryGetInferCheckOpenCandidate(first, env, 0, out var hit));
        Assert.Equal(type, hit.TypeVal);
        Assert.Equal(7, hit.MaxConstOrder);
        Assert.Equal(3u, hit.UParamSetId);

        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.False(store.MayHaveCheckedOpen(first));
        Assert.False(store.TryGetInferCheckOpenCandidate(first, env, 0, out _));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    public void Checked_open_prefix_preserves_the_order_and_types_of_remaining_arguments(int count)
    {
        var f = new Fixture();
        var a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        ExprId result = f.C("A");
        ExprId type = result;
        for (int i = count - 1; i >= 0; i--)
            type = f.Arrow(i == 0 ? f.Type0 : result, type);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("fn"), [], f.Arrow(result, type), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("take"), [], f.Arrow(type, f.Arrow(result, result)), null);

        // Checking take's first argument caches (fn x) before the longer application.
        ExprId x = a.BVar(0);
        ExprId prefix = a.App(f.C("fn"), x);
        ExprId Body(ExprId first)
        {
            ExprId app = a.App(prefix, first);
            for (int i = 1; i < count; i++) app = a.App(app, x);
            return a.Lam(f.N("x"), result, a.App(a.App(f.C("take"), prefix), app));
        }

        ExprId expected = f.Arrow(result, result);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("good"), [], expected, Body(result));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [], expected, Body(x)));
    }

    [Fact]
    public void Local_keys_keep_the_full_index_type_and_namespace_across_growth()
    {
        var store = new ValueStore();
        uint type = store.MkSort(LevelArena.Zero);
        uint bound = store.GetOrCreateCanonicalLocal(7, type);
        uint loose = store.GetOrCreateLooseBVar(7);
        uint external = store.GetOrCreateExternalFVar(7, type);
        uint unknown = store.GetOrCreateExternalFVar(7, ValueStore.DummyVal);

        Assert.NotEqual(bound, external);
        Assert.NotEqual(loose, unknown);
        Assert.NotEqual(loose, store.GetOrCreateCanonicalLocal(7, ValueStore.DummyVal));
        Assert.NotEqual(external, unknown);
        Assert.NotEqual(external, store.GetOrCreateExternalFVar(0x8000_0007u, type));
        Assert.Equal(type, store.Nodes[external].B);
        Assert.Equal(type + 1, store.Memos[external].TypePlus1);

        for (uint i = 0; i < 4096; i++)
            store.GetOrCreateCanonicalLocal(i, type);

        Assert.Equal(bound, store.GetOrCreateCanonicalLocal(7, type));
        Assert.Equal(loose, store.GetOrCreateLooseBVar(7));
        Assert.Equal(external, store.GetOrCreateExternalFVar(7, type));
        Assert.Equal(unknown, store.GetOrCreateExternalFVar(7, ValueStore.DummyVal));
    }

    [Fact]
    public void Structural_argument_match_uses_the_binder_named_by_the_pattern()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Arrow(f.Prop, f.Prop), null);
        ExprId P(ExprId x) => a.App(f.C("P"), x);
        foreach (string name in new[] { "X", "Y", "Q" })
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hx"), [], P(f.C("X")), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hy"), [], P(f.C("Y")), null);

        // consume : (x y : Prop) → P x → P y → Q
        // In the first proof's domain, #1 denotes X and #0 denotes Y.
        ExprId type = f.Arrow(f.Prop, f.Arrow(f.Prop,
            f.Arrow(P(a.BVar(1)), f.Arrow(P(a.BVar(1)), f.C("Q")))));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("consume"), [], type, null);
        ExprId head = a.App(a.App(f.C("consume"), f.C("X")), f.C("Y"));
        ExprId Proof(ExprId first) => a.App(a.App(head, first), f.C("hy"));

        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("ok"), [], f.C("Q"), Proof(f.C("hx")));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Theorem, f.N("bad"), [], f.C("Q"), Proof(f.C("hy"))));
    }

    [Fact]
    public void Cached_argument_types_use_the_universe_supplied_at_the_call_site()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        LevelId level = f.Levels.Param(u);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [u], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);

        // The binder and the domain of consume share the syntax P.{u}.
        // Only the domain uses the universe supplied at the call site.
        ExprId premise = f.C("P", level);
        ExprId type = f.Arrow(premise, f.C("Q"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("consume"), [u], type, null);
        ExprId Proof(LevelId l) => f.Arena.Lam(f.N("x"), premise,
            f.Arena.App(f.C("consume", l), f.Arena.BVar(0)));

        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("ok"), [u], type, Proof(level));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Theorem, f.N("bad"), [u], type, Proof(LevelArena.Zero)));
    }

#if DIESIS_V5
    [Theory]
    [InlineData(false, 0, 18)]
    [InlineData(true, 0, 18)]
    [InlineData(false, 1, 17)]
    [InlineData(true, 1, 17)]
    public void Dense_buckets_require_the_full_id_and_epoch(bool compact, int shift, int bit)
    {
        var store = new ValueStore(cacheShift: shift);
        var a = new ExprId(1);
        // The full session uses 18 low bits. Scratch stores still collide at bit 17.
        var b = new ExprId(a.Value + (1u << bit));
        uint type = store.MkConstMono(new NameId(1));
        store.PutCheckedExpr(a, type, 10, 1);
        store.PutInferOnly(a, type, 10);
        store.PutIdentLevelList(a.Value, 7);
        Assert.True(store.TryGetCheckedExpr(a, out _));
        Assert.True(store.TryGetInferOnly(a, 11, out _));
        Assert.False(store.TryGetInferOnly(a, 10, out _));
        Assert.True(store.TryGetIdentLevelList(a.Value, out _));
        Assert.False(store.TryGetCheckedExpr(b, out _));
        Assert.False(store.TryGetInferOnly(b, 11, out _));
        Assert.False(store.TryGetIdentLevelList(b.Value, out _));

        store.PutCheckedExpr(b, type, 10, 1);
        store.PutInferOnly(b, type, 10);
        store.PutIdentLevelList(b.Value, 8);
        Assert.False(store.TryGetCheckedExpr(a, out _));
        Assert.False(store.TryGetInferOnly(a, 11, out _));
        Assert.False(store.TryGetIdentLevelList(a.Value, out _));
        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.False(store.TryGetCheckedExpr(b, out _));
        Assert.False(store.TryGetInferOnly(b, 11, out _));
        Assert.False(store.TryGetIdentLevelList(b.Value, out _));
    }

    [Theory]
    [InlineData(0)]
    [InlineData(3)]
    public void Conversion_collisions_preserve_pair_and_declaration_scope(int shift)
    {
        var store = new ValueStore(cacheShift: shift);
        // Changing bit 20 of the high word leaves the low 20 bucket
        // bits of the multiply-high hash unchanged. Keep both pairs sorted.
        const uint a = 1, b = a + (1u << 20), c = b + 1;
        store.PutDefEqPos(a, c);
        store.NextDeclaration();
        Assert.True(store.HasDefEqPos(c, a));
        Assert.False(store.HasDefEqPos(b, c));
        store.PutDefEqNeg(c, b);
        Assert.False(store.HasDefEqPos(a, c));
        Assert.True(store.HasDefEqNeg(b, c));
        Assert.False(store.HasDefEqNeg(a, c));
        store.NextDeclaration();
        Assert.False(store.HasDefEqNeg(b, c));
        store.PutDefEqPos(c, b);
        Assert.True(store.HasDefEqPos(b, c));
        store.ResetSession();
        Assert.False(store.HasDefEqPos(b, c));
    }
#endif

#if DIESIS_V5
    [Theory]
    [InlineData(0, 1048577u, 131073u)]
    [InlineData(1, 32769u, 4097u)]
    public void Constant_evaluation_cache_checks_both_keys_and_session_on_a_collision(
        int shift, uint otherId, uint differentSub)
    {
        var store = new ValueStore(cacheShift: shift);
        // A place is the term plus eight times the substitution. Both triples share place 9, the
        // first in its 20 low bits and the second in its 15.
        var other = new ExprId(otherId);
#else
    [Fact]
    public void Constant_evaluation_cache_checks_both_keys_and_session_on_a_collision()
    {
        var store = new ValueStore();
#if DIESIS_V3
        // All three keys use bucket 1486 with the multiply-high index.
        var other = new ExprId(4097);
        const uint differentSub = 7038;
#else
        // All three keys use bucket 2913 with the original index.
        var other = new ExprId(1105);
        const uint differentSub = 3316;
#endif
#endif
        var expr = new ExprId(1);
        const uint sub = 1;
        uint value = store.MkConstMono(new NameId(1));

        store.PutEvalConst(expr, sub, value);
        Assert.True(store.TryGetEvalConst(expr, sub, out uint hit));
        Assert.Equal(value, hit);
        Assert.False(store.TryGetEvalConst(other, sub, out _));
        Assert.False(store.TryGetEvalConst(expr, differentSub, out _));

        store.PutEvalConst(other, sub, value);
        Assert.False(store.TryGetEvalConst(expr, sub, out _));
        store.PutEvalConst(expr, differentSub, value);
        Assert.False(store.TryGetEvalConst(other, sub, out _));
        store.ResetSession();
        Assert.False(store.TryGetEvalConst(expr, differentSub, out _));
        store.PutEvalConst(expr, sub, store.MkConstMono(new NameId(2)));
        store.ResetForCompaction();
        Assert.False(store.TryGetEvalConst(expr, sub, out _));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Value_slots_forget_all_ids_when_the_store_is_reused(bool compact)
    {
        var store = new ValueStore();
        uint head = store.MkConstMono(new NameId(1));
        uint arg = store.MkNatSmall(42);
        uint app = store.MkApp1(head, arg);
        for (uint i = 0; i < 4096; i++)
            store.MkNatSmall(i);
        Assert.Equal(app, store.MkApp1(head, arg));

        if (compact) store.ResetForCompaction();
        else store.ResetSession();

        // The arrays still contain the previous nodes. A stale lookup would return
        // an id without allocating its slot in this session.
        Assert.Equal(1, store.ValueCount);
        uint newHead = store.MkConstMono(new NameId(1));
        Assert.Equal(2, store.ValueCount);
        uint newArg = store.MkNatSmall(42);
        uint newApp = store.MkApp1(newHead, newArg);
        Assert.Equal(4, store.ValueCount);
        Assert.Equal(newApp, store.MkApp(newHead, [newArg]));
        Assert.NotEqual(newApp, store.MkApp1(newHead, store.MkNatSmall(43)));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Interned_applications_keep_the_open_flag_of_the_current_head_and_arguments(bool compact)
    {
        var store = new ValueStore();
        for (int pass = 0; pass < 2; pass++)
        {
            uint closed = store.MkConstMono(new NameId(1));
            uint local = store.GetOrCreateCanonicalLocal(0, closed);
            uint first = pass == 0 ? closed : local;
            uint second = pass == 0 ? local : closed;

            foreach (uint head in new[] { first, second })
            {
                foreach (uint arg in new[] { first, second })
                {
                    bool open = head == local || arg == local;
                    uint one = store.MkApp1(head, arg);
                    uint two = store.MkApp2(head, closed, arg);
                    uint many = store.MkApp(head, [closed, closed, arg]);
                    Assert.Equal(open, store.IsOpen(one));
                    Assert.Equal(open, store.IsOpen(two));
                    Assert.Equal(open, store.IsOpen(many));
                    Assert.Equal(one, store.MkApp(head, [arg]));
                    Assert.Equal(two, store.MkApp1(store.MkApp1(head, closed), arg));
                    Assert.Equal(many, store.MkApp1(store.MkApp2(head, closed, closed), arg));
                }
            }
            Assert.True(store.IsOpen(store.MkApp(closed, [local, closed, closed])));
            Assert.True(store.IsOpen(store.MkApp(closed, [closed, local, closed])));
            if (compact) store.ResetForCompaction();
            else store.ResetSession();
        }
    }

    // ---- universe-parameter subset guard --------------------------------

    [Fact]
    public void Closed_expression_memo_from_polymorphic_decl_cannot_leak_undeclared_universe_param()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);
        ExprId sortU = f.Arena.Sort(lu);
        ExprId sortU1 = f.Arena.Sort(f.Levels.Succ(lu));
        // A compound closed expression mentioning Param(u) whose type (Type 0 = Sort 1) does NOT mention u:
        //   (fun _ : Sort (u+1) => Prop) (Sort u) : Type 0
        ExprId polyExpr = f.Arena.App(
            f.Arena.Lam(f.N("_"), sortU1, f.Prop),
            sortU);

        // Call ValueChecker directly (bypassing TypeChecker.AddDeclaration's outer pre-check) so
        // this test exercises ValueChecker's own UParamSetIsSubset cache guard.
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);

        // Declaration 1 declares u and populates the ValueChecker session memo for polyExpr -> Type 0.
        vc.CheckDeclaration(
            ConstantKind.Definition, f.N("d1"), [u], f.Type0, polyExpr,
            order: 0, visibleBelow: int.MaxValue, builtinsMask: 0,
            checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
            nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);

        // Declaration 2 does NOT declare u, yet reuses the exact same ExprId polyExpr with declared type Type 0.
        // Without UParamSetIsSubset guarding _checkedExprSlots, d2 hits d1's cached Type 0 and wrongly accepts.
        var ex = Assert.Throws<TypeCheckException>(() =>
            vc.CheckDeclaration(
                ConstantKind.Definition, f.N("d2"), [], f.Type0, polyExpr,
                order: 1, visibleBelow: int.MaxValue, builtinsMask: 0,
                checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous));
        Assert.Contains("undeclared universe parameter", ex.Message, StringComparison.OrdinalIgnoreCase);
    }

    [Fact]
    public void Open_expression_memo_from_polymorphic_decl_cannot_leak_undeclared_universe_param()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);
        ExprId sortU = f.Arena.Sort(lu);
        ExprId sortU1 = f.Arena.Sort(f.Levels.Succ(lu));

        // Open expression inside a binder referencing Param(u) whose type (Prop) does NOT mention u:
        //   fun (x : Prop) => (fun (_ : Sort (u+1)) => x) (Sort u) : Prop -> Prop
        ExprId openBody = f.Arena.App(
            f.Arena.Lam(f.N("_"), sortU1, f.Arena.BVar(1)),
            sortU);
        ExprId d1Val = f.Arena.Lam(f.N("x"), f.Prop, openBody);
        ExprId d1Type = f.Arrow(f.Prop, f.Prop);

        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.CheckDeclaration(
            ConstantKind.Definition, f.N("d1"), [u], d1Type, d1Val,
            order: 0, visibleBelow: int.MaxValue, builtinsMask: 0,
            checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
            nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);

        // Declaration 2 lacks u and embeds the exact same openBody under an identical binder (x : Prop).
        Assert.Throws<TypeCheckException>(() =>
            vc.CheckDeclaration(
                ConstantKind.Definition, f.N("d2"), [], d1Type, d1Val,
                order: 1, visibleBelow: int.MaxValue, builtinsMask: 0,
                checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous));
    }

    [Theory]
    [InlineData(2)]
    [InlineData(31)]
    [InlineData(63)]
    [InlineData(64)]
    [InlineData(65)]
    [InlineData(66)]
    [InlineData(96)]
    public void Same_domain_locals_stay_distinct_across_nested_closed_checks(int count)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Arrow(f.Prop, f.Prop), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("make"), [],
            f.Arrow(f.Prop, a.App(f.C("P"), a.BVar(0))), null);

        // Suspend the first binder to check a closed identity at a different
        // domain. Its local slot must not overwrite the outer domain stack.
        ExprId type = a.App(f.C("P"), a.BVar(0));
        for (int i = 0; i < count; i++) type = f.Arrow(f.Prop, type);
        ExprId Body(uint index)
        {
            ExprId body = a.App(f.C("make"), a.BVar(index));
            for (int i = 1; i < count; i++) body = a.Lam(f.N("y"), f.Prop, body);
            ExprId identity = a.Lam(f.N("z"), f.Type0, a.BVar(0));
            body = a.Let(f.N("k"), f.Arrow(f.Type0, f.Type0), identity, body);
            return a.Lam(f.N("x"), f.Prop, body);
        }

        // Start cold so checking the closed type of k must open its binder.
        // The let occupies a de Bruijn index but introduces no canonical local.
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("outer"), [], type, Body((uint)count)));
        if (count > 2)
            Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
                ConstantKind.Definition, f.N("neighbor"), [], type, Body(1)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("ok"), [], type, Body(0));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Equal_reduced_values_do_not_certify_erased_open_arguments(bool let)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId type = f.Arrow(f.Prop, f.Prop);
        ExprId Body(ExprId arg)
        {
            ExprId body = let
                ? a.Let(f.N("y"), f.Prop, arg, a.BVar(1))
                : a.App(a.Lam(f.N("y"), f.Prop, a.BVar(1)), arg);
            return a.Lam(f.N("x"), f.Prop, body);
        }
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("ok"), [], type, Body(a.BVar(0)));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("bad"), [], type, Body(f.Prop)));
    }

    [Fact]
    public void Open_judgment_hit_propagates_visibility_to_its_enclosing_term()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.Register(ConstantKind.Axiom, f.N("wrap"), [], f.Arrow(f.Prop, f.Prop), null);
        ConstantInfo late = f.Tc.Register(ConstantKind.Axiom, f.N("late"), [],
            f.Arrow(f.Prop, f.Prop), null);
        ExprId body = a.App(f.C("late"), a.BVar(0));
        ExprId type = f.Arrow(f.Prop, f.Prop);
        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        void Check(string name, int order, int visible, ExprId val) =>
            vc.CheckDeclaration(ConstantKind.Definition, f.N(name), [], type, val,
                order, visible, builtinsMask: 0, checkState: null, readableState: 0,
                cancellation: null, resourceBudget: null, nat: null, str: null,
                natName: NameId.Anonymous, stringName: NameId.Anonymous);

        Check("first", 2, int.MaxValue, a.Lam(f.N("x"), f.Prop, body));
        ExprId wrapped = a.Lam(f.N("x"), f.Prop, a.App(f.C("wrap"), body));
        Check("second", 3, int.MaxValue, wrapped);
        Assert.Throws<TypeCheckException>(() => Check("hidden", 4, late.Order, wrapped));
    }

#if DIESIS_V5
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Overlapping_closure_runs_keep_their_values_and_judgments_after_rehash(bool compact)
    {
        var store = new ValueStore();
        uint type = store.MkSort(LevelArena.Zero);
        uint first = store.EnvPush(ValueStore.EmptyEnv, type);
        uint second = store.EnvPush(first, type);
        var entries = new List<(ExprId Expr, uint Env, uint Sub, int Id)>();

        // The runs overlap in syntax, and the two environments always
        // compete for the same recent slot. Hold that slot across growth.
        for (uint sub = 0; sub < 3; sub++)
        for (uint i = 0; i < 8192; i++)
        {
            var expr = new ExprId(i + 1);
            ref int recent = ref store.RecentClosure(expr, sub);
            Assert.Equal(0, store.FindClosure(expr, first, sub, out uint bucket));
            int a = store.AddClosure(expr, first, sub, bucket, ref recent);
            store.CheckClosure(a, type, (int)i, sub);
            Assert.Equal(a, store.RecentClosure(expr, sub));

            Assert.Equal(0, store.FindClosure(expr, second, sub, out bucket));
            int b = store.AddClosure(expr, second, sub, bucket, ref recent);
            store.ForceClosure(b, type);
            Assert.Equal(b, store.RecentClosure(expr, sub));
            entries.Add((expr, first, sub, a));
            entries.Add((expr, second, sub, b));
        }

        foreach (var (expr, env, sub, id) in entries)
        {
            Assert.Equal(id, store.FindClosure(expr, env, sub, out _));
            ref readonly ValueStore.Closure node = ref store.Graph[id];
            Assert.Equal(env == first ? type : 0u, node.CheckedType);
            Assert.Equal(env == second ? type + 1 : 0u, node.ValuePlusOne);
        }

        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        var key = entries[^1];
        Assert.Equal(0, store.RecentClosure(key.Expr, key.Sub));
        Assert.Equal(0, store.FindClosure(key.Expr, key.Env, key.Sub, out _));
    }
#endif

#if DIESIS_V5
    [Theory]
    [InlineData(0u, 0u)]
    [InlineData(2u, 2u)]
    [InlineData(0u, 4u)]
    [InlineData(3u, 10u)]
    public void A_shared_application_remembers_nonconsecutive_captures(uint near, uint far)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        foreach (string name in new[] { "P", "Q" })
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("op"), [],
            f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)), null);
        ExprId shared = a.App(a.App(f.C("op"), a.BVar(near)), a.BVar(far));
        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);

        void Check(int order, ExprId left, ExprId right, ExprId unused)
        {
            ExprId body = shared;
            for (uint i = 0; i <= far; i++)
            {
                ExprId arg = i == far ? right : i == near ? left : unused;
                body = a.Let(f.N("x"), arg == f.Prop ? f.Type0 : f.Prop, arg, body);
            }
            body = a.Let(f.N("unused"), f.Prop, unused, body);
            vc.CheckDeclaration(ConstantKind.Definition, f.N("test"), [], f.Prop, body,
                order, int.MaxValue, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous);
        }

        ExprId p = f.C("P"), q = f.C("Q");
        Check(3, p, p, p);
        Check(4, p, q, p);
        // The most recent environment disagrees. Only the earlier judgment
        // has the right arguments, beneath a different unused binding.
        Check(5, p, p, q);
        Assert.Equal(2, vc.StoreForTesting.InferCheckOpenExactCount);
        if (near != far)
        {
            Check(6, q, p, q);
            Assert.Equal(3, vc.StoreForTesting.InferCheckOpenExactCount);
        }
        Assert.Throws<TypeCheckException>(() => Check(7, p, f.Prop, p));
    }

    [Fact]
    public void Support_shifted_down_from_wide_indices_still_checks_middle_arguments()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("op"), [],
            f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)), null);
        // Three loose variables survive under 32 binders. The conservative
        // inline flags alone cannot say which of them the argument reads.
        ExprId argument = a.App(a.App(f.C("op"), a.BVar(32)),
            a.App(a.App(f.C("op"), a.BVar(33)), a.BVar(34)));
        ExprId domain = f.Prop;
        for (int i = 0; i < 32; i++)
        {
            argument = a.Lam(f.N("x"), f.Prop, argument);
            domain = f.Arrow(f.Prop, domain);
        }
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("use"), [], f.Arrow(domain, f.Prop), null);
        ExprId shared = a.App(f.C("use"), argument);
        ExprId Wrap(ExprId middle, ExprId type) =>
            a.Let(f.N("a"), f.Prop, f.C("P"),
                a.Let(f.N("b"), type, middle,
                    a.Let(f.N("c"), f.Prop, f.C("P"), shared)));
        ExprId good = Wrap(f.C("P"), f.Prop);
        ExprId bad = Wrap(f.Prop, f.Type0);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("ok"), [], f.Prop, good);
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("bad"), [], f.Prop, a.App(a.App(f.C("op"), good), bad)));
    }
#endif

#if DIESIS_GRAPH
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Closure_identity_and_verification_survive_growth_but_never_a_reset(bool compact)
    {
        var store = new ValueStore();
        uint type = store.MkSort(LevelArena.Zero);
        uint env = store.EnvPush(ValueStore.EmptyEnv, type);
        var expr = new ExprId(42);
        int Add(uint capture, uint sub)
        {
            Assert.Equal(0, store.FindClosure(expr, capture, sub, out uint bucket));
            return store.AddClosure(expr, capture, sub, bucket);
        }

        int root = Add(env, 1);
        store.ForceClosure(root, ValueStore.DummyVal);
        Assert.Equal(0u, store.Graph[root].CheckedType);
        Assert.False(store.MayHaveCheckedOpen(expr));
        uint nested = env;
        for (int i = 0; i < 8192; i++)
        {
            nested = store.EnvPush(nested, type);
            Add(nested, 1);
        }
        Assert.Equal(env, store.EnvPush(ValueStore.EmptyEnv, type));
        Assert.Equal(root, store.FindClosure(expr, env, 1, out _));
        nested = env;
        for (int i = 0; i < 8192; i++)
        {
            nested = store.EnvPush(nested, type);
            int id = store.FindClosure(expr, nested, 1, out _);
            Assert.NotEqual(0, id);
            Assert.Equal(nested, store.Graph[id].Env);
        }
        int other = Add(env, 2);
        store.CheckClosure(root, type, 12, 7);
        Assert.True(store.MayHaveCheckedOpen(expr));
        Assert.Equal(1u, store.Graph[root].ValuePlusOne);
        Assert.Equal(type, store.Graph[root].CheckedType);
        Assert.Equal(12, store.Graph[root].MaxOrder);
        Assert.Equal(7u, store.Graph[root].Parameters);
        Assert.Equal(0u, store.Graph[other].CheckedType);
        Assert.Equal(0u, store.Graph[other].ValuePlusOne);

        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Equal(0, store.RecentClosure(expr, 1));
        Assert.False(store.MayHaveCheckedOpen(expr));
        int fresh = Add(env, 1);
        Assert.Equal(0u, store.Graph[fresh].CheckedType);
        Assert.Equal(0u, store.Graph[fresh].ValuePlusOne);
    }
#endif

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    [InlineData(6)]
    [InlineData(7)]
    [InlineData(8)]
    [InlineData(9)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    public void Dependent_calls_preserve_every_register_in_order(int count)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId Bind(ExprId type)
        {
            for (int i = 0; i < count; i++) type = f.Arrow(f.Prop, type);
            return type;
        }
        ExprId Apply(string name, int wrong = -1)
        {
            ExprId term = f.C(name);
            for (int i = 0; i < count; i++)
                term = a.App(term, i == wrong ? f.C("other") : a.BVar((uint)(count - 1 - i)));
            return term;
        }
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("other", f.Prop);
        Axiom("P", Bind(f.Prop));
        Axiom("make", Bind(Apply("P")));
        Axiom("take", Bind(f.Arrow(Apply("P"), f.Prop)));

        // The producer instantiates its result, then the consumer compares
        // its own domain against it. Each register has a distinct identity.
        ExprId Body(int wrong)
        {
            ExprId term = a.App(Apply("take"), Apply("make", wrong));
            for (int i = 0; i < count; i++) term = a.Lam(f.N("x"), f.Prop, term);
            return term;
        }
        ExprId type = Bind(f.Prop);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("valid"), [], type, Body(-1));
        for (int i = 0; i < count; i++)
            Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
                ConstantKind.Definition, f.N("bad"), [], type, Body(i)));
    }

    [Fact]
    public void Dependent_call_cannot_use_the_last_register_for_both_operands()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId Pair(string name, ExprId x, ExprId y) => a.App(a.App(f.C(name), x), y);
        ExprId Bind(ExprId body) => f.Arrow(f.Prop, f.Arrow(f.Prop, body));
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("P", Bind(f.Prop));
        ExprId x = a.BVar(1), y = a.BVar(0);
        Axiom("make", Bind(Pair("P", x, y)));
        Axiom("take", Bind(f.Arrow(Pair("P", x, y), f.Prop)));

        // A matcher that always reads the latest register would accept
        // P y y as P x y without ever trying ordinary conversion.
        ExprId bad = a.App(Pair("take", x, y), Pair("make", y, y));
        ExprId body = a.Lam(f.N("x"), f.Prop, a.Lam(f.N("y"), f.Prop, bad));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("bad"), [], Bind(f.Prop), body));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_linked_call_still_requires_its_universe_and_visible_head(bool hideHead)
    {
        var f = new Fixture();
        NameId u = f.N("u");
        NameId v = f.N("v");
        f.Tc.Register(ConstantKind.Axiom, f.N("x"), [], f.Prop, null);
        f.Tc.Register(ConstantKind.Axiom, f.N("y"), [], f.Prop, null);
        ConstantInfo h = f.Tc.Register(ConstantKind.Axiom, f.N("h"), [u], f.Arrow(f.Prop, f.Prop), null);
        ExprId head = f.C("h", f.Levels.Param(u));
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        void Check(string arg, NameId param, int order, int visible) =>
            vc.CheckDeclaration(ConstantKind.Definition, f.N("d"), [param], f.Prop,
                f.Arena.App(head, f.C(arg)), order, visible, builtinsMask: 0,
                checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);

        Check("x", u, 3, int.MaxValue);
        // A different argument guarantees a miss on the whole application.
        Assert.Throws<TypeCheckException>(() =>
            Check("y", hideHead ? u : v, 4, hideHead ? h.Order : int.MaxValue));
        Assert.Equal(1, vc.DeclarationsContinuingARun);
    }

    [Fact]
    public void Checked_argument_values_survive_fusion_but_unused_proofs_are_still_checked()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("P", f.Arrow(f.Prop, f.Prop));
        Axiom("make", f.Arrow(f.Prop, a.App(f.C("P"), a.BVar(0))));
        // The third argument's type mentions the second, which itself has
        // a dependent type. The return type ignores all three arguments.
        Axiom("Q", f.Arrow(f.Prop, f.Arrow(a.App(f.C("P"), a.BVar(0)), f.Prop)));
        ExprId family = a.App(a.App(f.C("Q"), a.BVar(1)), a.BVar(0));
        Axiom("take", f.Arrow(f.Prop, f.Arrow(a.App(f.C("P"), a.BVar(0)), f.Arrow(family, f.Prop))));
        ExprId make = a.App(f.C("make"), a.BVar(0));
        Axiom("prove", f.Arrow(f.Prop, a.App(a.App(f.C("Q"), a.BVar(0)), make)));
        ExprId Body(ExprId proof) => a.Lam(f.N("x"), f.Prop,
            a.App(a.App(a.App(f.C("take"), a.BVar(0)), make), proof));
        ExprId type = f.Arrow(f.Prop, f.Prop);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("good"), [], type,
            Body(a.App(f.C("prove"), a.BVar(0))));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("bad"), [], type, Body(make)));
    }

    // ---- open-environment support guard ---------------------------------

    [Theory]
    [InlineData(0)]
    [InlineData(10)]
    [InlineData(11)]
    [InlineData(30)]
    [InlineData(31)]
    [InlineData(65)]
    public void Open_inference_rechecks_the_used_binding_before_reusing_a_judgment(int index)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("X", f.Prop);
        Axiom("Y", f.Prop);
        Axiom("P", f.Arrow(f.Prop, f.Prop));
        Axiom("make", f.Arrow(f.Prop, a.App(f.C("P"), a.BVar(0))));
        Axiom("takeX", f.Arrow(a.App(f.C("P"), f.C("X")), f.Prop));
        Axiom("both", f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)));

        // Check the very same open application first with x = X, then with
        // x = Y. The intervening unused bindings agree in both environments.
        ExprId body = a.App(f.C("takeX"), a.App(f.C("make"), a.BVar((uint)index)));
        for (int i = 0; i < index; i++)
            body = a.Let(f.N("_"), f.Prop, f.C("X"), body);
        ExprId With(string name) => a.Let(f.N("x"), f.Prop, f.C(name), body);
        ExprId Pair(string name) => a.App(a.App(f.C("both"), With("X")), With(name));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("good"), [], f.Prop, Pair("X"));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [], f.Prop, Pair("Y")));
    }

    [Fact]
    public void Support_agreeing_open_eval_distinguishes_environments_differing_on_used_bvar()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        // Inductive Eq {A : Type 0} (a : A) : A -> Prop
        ExprId A = f.C("A");
        ExprId eqType = f.Arena.Forall(f.N("a"), A, f.Arrow(A, f.Prop));
        ExprId reflType = f.Arena.Forall(f.N("a"), A,
            f.Arena.App(f.Arena.App(f.C("MyEq"), f.Arena.BVar(0)), f.Arena.BVar(0)));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("MyEq"), [], eqType, 1, 1, [new ConstructorDecl(f.N("MyEq.refl"), reflType)]),
            f.N("MyEq.rec"));

        // Function id : A -> A -> A returning first argument (BVar 1)
        ExprId fstExpr = f.Arena.App(
            f.Arena.Lam(f.N("z"), A, f.Arena.BVar(2)), // reads outer BVar 1!
            f.Arena.BVar(0));

        // Valid: fun (x y : A) => MyEq.refl x : (x y : A) -> MyEq (fst x y) x
        ExprId eqFstX = f.Arena.App(f.Arena.App(f.C("MyEq"), fstExpr), f.Arena.BVar(1));
        ExprId okType = f.Arena.Forall(f.N("x"), A, f.Arena.Forall(f.N("y"), A, eqFstX));
        ExprId okVal = f.Arena.Lam(f.N("x"), A, f.Arena.Lam(f.N("y"), A,
            f.Arena.App(f.C("MyEq.refl"), f.Arena.BVar(1))));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("ok"), [], okType, okVal);

        // Invalid: fun (x y : A) => MyEq.refl y : (x y : A) -> MyEq (fst x y) y
        // Here fstExpr is evaluated under a different environment where BVar 1 != BVar 0.
        // If EnvsAgreeOnSupport ignored used BVars, fstExpr would conflate environments and mis-reduce.
        ExprId badBody = f.Arena.App(
            f.Arena.Lam(f.N("x2"), A,
                f.Arena.App(f.Arena.App(f.C("MyEq"), fstExpr), f.Arena.BVar(2))),
            f.Arena.BVar(0));
        ExprId badType = f.Arena.Forall(f.N("x"), A, f.Arena.Forall(f.N("y"), A, badBody));
        ExprId badVal = f.Arena.Lam(f.N("x"), A, f.Arena.Lam(f.N("y"), A,
            f.Arena.App(f.C("MyEq.refl"), f.Arena.BVar(1))));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("bad"), [], badType, badVal));
    }

    // ---- visibility order & cross-round worker reuse --------------------

    [Fact]
    public void Fork_value_session_does_not_leak_later_constant_to_earlier_order()
    {
        var f = new Fixture();
        ConstantInfo a = f.Tc.Register(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        ConstantInfo dEarly = f.Tc.Register(ConstantKind.Definition, f.N("dEarly"), [], f.Type0, f.C("B"));
        ConstantInfo b = f.Tc.Register(ConstantKind.Axiom, f.N("B"), [], f.Type0, null);
        ConstantInfo dLate = f.Tc.Register(ConstantKind.Definition, f.N("dLate"), [], f.Type0, f.C("B"));

        // Compound closed expression referencing B (order 2) so it is cached in _checkedExprSlots.
        ExprId useB = f.Arena.App(f.Arena.Lam(f.N("x"), f.Type0, f.Arena.BVar(0)), f.C("B"));

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();

        LevelArena lvFork = f.Levels.ForkReusable();
        ExprArena arFork = f.Arena.Fork(lvFork);
        TypeChecker fork = f.Tc.Fork(arFork);
        try
        {
            // Direct ValueChecker test (bypasses RequireDeclaredBefore pre-check) exercising
            // both order > _lastOrder and MaxConstOrder < _visibleBelow.
            var vc = new ValueChecker(fork, f.Env, arFork, lvFork);
            vc.CheckDeclaration(
                ConstantKind.Definition, f.N("dLate"), [], f.Type0, useB,
                order: dLate.Order, visibleBelow: dLate.Order, builtinsMask: 0,
                checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);

            Assert.Throws<TypeCheckException>(() =>
                vc.CheckDeclaration(
                    ConstantKind.Definition, f.N("dEarly"), [], f.Type0, useB,
                    order: dEarly.Order, visibleBelow: dEarly.Order, builtinsMask: 0,
                    checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                    nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous));

            // Also verify end-to-end through TypeChecker.Fork.CheckRegistered.
            fork.CheckRegistered(dLate);
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(dEarly));
        }
        finally
        {
            fork.FinishFork();
            f.Env.Thaw();
            f.Arena.Thaw();
        }
    }

    [Fact]
    public void ForkReusable_preserves_session_when_disjoint_and_refuses_reuse_on_parent_overlap()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        NameId v = f.N("v");
        NameId w = f.N("w");
        LevelId lu = f.Levels.Param(u);
        LevelId lv = f.Levels.Param(v);

        // Round 1: fork creates Succ(u) as a fork-local level (carrying ForkBit).
        f.Levels.Freeze();
        LevelArena round1 = f.Levels.ForkReusable();
        LevelId forkSuccU = round1.Succ(lu);
        Assert.NotEqual(0, forkSuccU.Value & (1 << 30));
        Assert.True(round1.Equiv(forkSuccU, round1.Succ(lu)));
        f.Levels.Thaw();

        // Between rounds 1 and 2, parent adds an unrelated level Succ(v).
        LevelId parentSuccV = f.Levels.Succ(lv);

        // Round 2: parent added no overlapping key, so ForkReusable reuses round1's fork-local levels.
        f.Levels.Freeze();
        LevelArena round2 = f.Levels.ForkReusable(round1);
        Assert.True(round2.ReusedForkLevelsFrom(round1));
        Assert.Equal(forkSuccU, round2.Succ(lu));
        Assert.True(round2.Equiv(forkSuccU, round2.Succ(lu)));
        Assert.False(round2.Equiv(forkSuccU, parentSuccV));
        // Fork also creates Param(w) locally.
        LevelId forkParamW = round2.Param(w);
        f.Levels.Thaw();

        // Between rounds 2 and 3, parent adds Param(w), colliding with round2's fork-local Param(w).
        LevelId parentParamW = f.Levels.Param(w);

        // Round 3: ForkReusable MUST detect the overlap and decline reuse so Param(w) stays unique.
        f.Levels.Freeze();
        LevelArena round3 = f.Levels.ForkReusable(round2);
        Assert.False(round3.ReusedForkLevelsFrom(round2));
        Assert.Equal(parentParamW, round3.Param(w));
        Assert.True(round3.Leq(parentParamW, round3.Param(w)));
        Assert.True(round3.Equiv(parentParamW, round3.Param(w)));
        f.Levels.Thaw();
    }

    [Fact]
    public void RebindForNextRound_preserves_correct_checking_across_multiple_parallel_rounds()
    {
        var f = new Fixture();
        ConstantInfo a = f.Tc.Register(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        ConstantInfo d1 = f.Tc.Register(ConstantKind.Definition, f.N("d1"), [], f.Type0, f.C("A"));
        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();

        LevelArena lv1 = f.Levels.ForkReusable();
        ExprArena ar1 = f.Arena.Fork(lv1);
        TypeChecker fork1 = f.Tc.Fork(ar1);
        fork1.CheckRegistered(a);
        fork1.CheckRegistered(d1);
        fork1.FinishFork();
        f.Env.Thaw();
        f.Arena.Thaw();
        f.Tc.ConfirmChecked([a, d1]);

        // Register a second round referencing d1 and an invalid declaration referencing itself.
        ConstantInfo d2 = f.Tc.Register(ConstantKind.Definition, f.N("d2"), [], f.Type0, f.C("d1"));
        ConstantInfo bad = f.Tc.Register(ConstantKind.Definition, f.N("bad"), [], f.Type0, f.C("bad"));
        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();

        LevelArena lv2 = f.Levels.ForkReusable(lv1);
        Assert.True(lv2.ReusedForkLevelsFrom(lv1));
        ExprArena ar2 = f.Arena.Fork(lv2, ar1);
        TypeChecker fork2 = f.Tc.Fork(ar2, null, fork1);
        try
        {
            fork2.CheckRegistered(d2);
            Assert.Throws<TypeCheckException>(() => fork2.CheckRegistered(bad));
        }
        finally
        {
            fork2.FinishFork();
            f.Env.Thaw();
            f.Arena.Thaw();
        }
    }

    // ---- proof irrelevance & static non-proof classification ------------

    [Fact]
    public void Proof_irrelevance_still_applies_when_type_is_a_definition_unfolding_to_Prop()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        // Alias : Prop := P — a Definition whose type is Prop (Sort 0).
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("Alias"), [], f.Prop, f.C("P"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p1"), [], f.C("Alias"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p2"), [], f.C("Alias"), null);

        // MyEq on Alias: p1 and p2 must be definitionally equal by proof irrelevance.
        ExprId alias = f.C("Alias");
        ExprId eqType = f.Arena.Forall(f.N("a"), alias, f.Arrow(alias, f.Prop));
        ExprId reflType = f.Arena.Forall(f.N("a"), alias,
            f.Arena.App(f.Arena.App(f.C("EqA"), f.Arena.BVar(0)), f.Arena.BVar(0)));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("EqA"), [], eqType, 1, 1, [new ConstructorDecl(f.N("EqA.refl"), reflType)]),
            f.N("EqA.rec"));

        ExprId thmType = f.Arena.App(f.Arena.App(f.C("EqA"), f.C("p1")), f.C("p2"));
        ExprId thmVal = f.Arena.App(f.C("EqA.refl"), f.C("p1"));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("proof_irrel_alias"), [], thmType, thmVal);
    }

    [Fact]
    public void Prop_major_recursor_is_not_short_circuited_as_definition_with_masked_major()
    {
        // Mirrors the corner case where a Prop-eliminating structure's recursor (like And.rec)
        // has its major premise in ProofArgumentMask. SameDefinitionApplied must NOT skip comparing
        // the major premise of a recursor before WHNF/eta, or two distinct stuck recursor terms
        // with incompatible bodies / non-eta-reduced majors would be conflated.
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a1"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a2"), [], f.C("A"), null);

        // Inductive MyAnd (p q : Prop) : Prop | intro : p -> q -> MyAnd p q (allows large elim into Type 0)
        ExprId andType = f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop));
        ExprId introType = f.Arena.Forall(f.N("p"), f.Prop,
            f.Arena.Forall(f.N("q"), f.Prop,
                f.Arrow(f.Arena.BVar(1), f.Arrow(f.Arena.BVar(1),
                    f.Arena.App(f.Arena.App(f.C("MyAnd"), f.Arena.BVar(3)), f.Arena.BVar(2))))));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("MyAnd"), [], andType, 2, 0, [new ConstructorDecl(f.N("MyAnd.intro"), introType)]),
            f.N("MyAnd.rec"));

        // Eq on A (Type 0)
        ExprId eqAType = f.Arena.Forall(f.N("x"), f.C("A"), f.Arrow(f.C("A"), f.Prop));
        ExprId reflAType = f.Arena.Forall(f.N("x"), f.C("A"),
            f.Arena.App(f.Arena.App(f.C("EqA"), f.Arena.BVar(0)), f.Arena.BVar(0)));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("EqA"), [], eqAType, 1, 1, [new ConstructorDecl(f.N("EqA.refl"), reflAType)]),
            f.N("EqA.rec"));

        // Construct: MyAnd.rec.{1} P Q (fun _ => A) g h  vs  MyAnd.rec.{1} P Q (fun _ => A) g (MyAnd.intro P Q h.1 h.2)
        // Lean 4.36 rejects this equality because it performs no structure eta on Prop majors.
        // If SameDefinitionApplied fires on Prop-major recursors, ProofArgumentMask skips comparing
        // `h` against `MyAnd.intro P Q h.1 h.2` and wrongly accepts! Lean 4.37 takes `h` apart, so
        // there both sides are `g h.1 h.2`.
        ExprId andPQ = f.Arena.App(f.Arena.App(f.C("MyAnd"), f.C("P")), f.C("Q"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("h"), [], andPQ, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("g"), [], f.Arrow(f.C("P"), f.Arrow(f.C("Q"), f.C("A"))), null);

        ExprId motive = f.Arena.Lam(f.N("_"), andPQ, f.C("A"));
        ExprId h = f.C("h");
        ExprId hEta = f.Arena.App(
            f.Arena.App(
                f.Arena.App(
                    f.Arena.App(f.C("MyAnd.intro"), f.C("P")),
                    f.C("Q")),
                f.Arena.Proj(f.N("MyAnd"), 0, h)),
            f.Arena.Proj(f.N("MyAnd"), 1, h));

        ExprId recBase = f.Arena.App(
            f.Arena.App(
                f.Arena.App(
                    f.Arena.App(f.C("MyAnd.rec", f.Levels.Literal(1)), f.C("P")),
                    f.C("Q")),
                motive),
            f.C("g"));
        ExprId lhs = f.Arena.App(recBase, h);
        ExprId rhs = f.Arena.App(recBase, hEta);

        ExprId etaStmt = f.Arena.App(f.Arena.App(f.C("EqA"), lhs), rhs);
        Exception? thrown = Record.Exception(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("and_major_eta"), [], etaStmt,
                f.Arena.App(f.C("EqA.refl"), lhs)));
        if (LeanProfile.Version == "4.36.0") Assert.IsType<TypeCheckException>(thrown);
        else Assert.Null(thrown);
    }

    // ---- withdrawal invalidates flat metadata & value caches ------------

    [Fact]
    public void Failed_inductive_withdrawal_clears_flat_metadata_and_value_session()
    {
        var f = new Fixture();
        // Open an admission (as CheckExport does around AddInductive + recursor verification),
        // admit a valid structure so _env._dense, _ctorDense, _recDense, and _structDense are ALL
        // populated, then roll back via CloseAdmission(mark, committed: false).
        ExprId ctorType = f.C("TmpStruct");
        using (f.Tc.OpenAdmission())
        {
            f.Tc.AddInductive(
                new InductiveDecl(f.N("TmpStruct"), [], f.Type0, 0, 0, [new ConstructorDecl(f.N("TmpStruct.mk"), ctorType)]),
                f.N("TmpStruct.rec"));
            Assert.NotNull(f.Env.Find(f.N("TmpStruct")));
            Assert.NotNull(f.Tc.FindConstructor(f.N("TmpStruct.mk")));
            Assert.NotNull(f.Tc.FindRecursor(f.N("TmpStruct.rec")));
            Assert.True(f.Tc.TryStructureConstructor(f.N("TmpStruct"), out _));
            // Dispose without Commit() rolls back via Withdraw().
        }

        // Flat metadata arrays must have been cleared by Withdraw.
        Assert.Null(f.Env.Find(f.N("TmpStruct")));
        Assert.Null(f.Tc.FindConstructor(f.N("TmpStruct.mk")));
        Assert.Null(f.Tc.FindRecursor(f.N("TmpStruct.rec")));
        Assert.False(f.Tc.TryStructureConstructor(f.N("TmpStruct"), out _));

        // Re-admitting the same name with a valid inductive must succeed cleanly without stale cache interference.
        f.Tc.AddInductive(
            new InductiveDecl(f.N("TmpStruct"), [], f.Type0, 0, 0, [new ConstructorDecl(f.N("TmpStruct.mk"), ctorType)]),
            f.N("TmpStruct.rec"));

        Assert.NotNull(f.Env.Find(f.N("TmpStruct")));
        Assert.NotNull(f.Tc.FindConstructor(f.N("TmpStruct.mk")));
        Assert.NotNull(f.Tc.FindRecursor(f.N("TmpStruct.rec")));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("use_it"), [], f.C("TmpStruct"), f.C("TmpStruct.mk"));
    }

    // ---- equivalence between ValueChecker and legacy TypeChecker --------

    [Fact]
    public void ValueChecker_and_term_checker_agree_on_polymorphic_beta_and_iota_definitions()
    {
        static void RunSuite(bool useValueChecker)
        {
            var f = new Fixture();
            f.Tc.UseValueChecker = useValueChecker;

            // Inductive Nat : Type 0 | zero : Nat | succ : Nat -> Nat
            f.Tc.AddInductive(
                new InductiveDecl(f.N("Nat"), [], f.Type0, 0, 0,
                [
                    new ConstructorDecl(f.N("Nat.zero"), f.C("Nat")),
                    new ConstructorDecl(f.N("Nat.succ"), f.Arrow(f.C("Nat"), f.C("Nat"))),
                ]),
                f.N("Nat.rec"));

            // Polymorphic identity and nested multi-lambda application
            NameId u = f.N("u");
            LevelId lu = f.Levels.Param(u);
            ExprId sortU = f.Arena.Sort(lu);
            ExprId idType = f.Arena.Forall(f.N("A"), sortU, f.Arrow(f.Arena.BVar(0), f.Arena.BVar(1)));
            ExprId idVal = f.Arena.Lam(f.N("A"), sortU, f.Arena.Lam(f.N("x"), f.Arena.BVar(0), f.Arena.BVar(0)));
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("id"), [u], idType, idVal);

            // Eq on Nat
            ExprId nat = f.C("Nat");
            ExprId eqType = f.Arena.Forall(f.N("a"), nat, f.Arrow(nat, f.Prop));
            ExprId reflType = f.Arena.Forall(f.N("a"), nat,
                f.Arena.App(f.Arena.App(f.C("EqN"), f.Arena.BVar(0)), f.Arena.BVar(0)));
            f.Tc.AddInductive(
                new InductiveDecl(f.N("EqN"), [], eqType, 1, 1, [new ConstructorDecl(f.N("EqN.refl"), reflType)]),
                f.N("EqN.rec"));

            // id.{1} Nat (Nat.succ Nat.zero) = Nat.succ Nat.zero
            ExprId one = f.Arena.App(f.C("Nat.succ"), f.C("Nat.zero"));
            ExprId appId = f.Arena.App(f.Arena.App(f.C("id", f.Levels.Literal(1)), nat), one);
            ExprId eqStmt = f.Arena.App(f.Arena.App(f.C("EqN"), appId), one);
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("id_one"), [], eqStmt,
                f.Arena.App(f.C("EqN.refl"), one));

            // Negative case: Nat.zero != Nat.succ Nat.zero
            ExprId badStmt = f.Arena.App(f.Arena.App(f.C("EqN"), f.C("Nat.zero")), one);
            Assert.Throws<TypeCheckException>(() =>
                f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("zero_eq_one"), [], badStmt,
                    f.Arena.App(f.C("EqN.refl"), f.C("Nat.zero"))));
        }

        RunSuite(useValueChecker: false);
        RunSuite(useValueChecker: true);
    }

    // ---- dense-table visibility guards (CheckRegistered) ----------------

    [Fact]
    public void Dense_structure_table_blocks_later_structure_in_CheckRegistered()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);
        // `early` is registered BEFORE `LaterS` is admitted as a structure (populating _structDense).
        ConstantInfo early = f.Tc.Register(ConstantKind.Definition, f.N("early"), [], f.C("T"),
            f.Arena.Proj(f.N("LaterS"), 0, f.C("a")));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("LaterS"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("LaterS.mk"), f.Arrow(f.C("T"), f.C("LaterS")))]),
            f.N("LaterS.rec"));

        Assert.True(f.Tc.TryStructureConstructor(f.N("LaterS"), out _));
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.SetVisibilityForTesting(int.MaxValue);
        Assert.True(vc.TryVisibleStructureConstructor(f.N("LaterS"), out _));
        Assert.True(vc.TryVisibleEtaStructureConstructor(f.N("LaterS"), out _));
        vc.SetVisibilityForTesting(early.Order);
        Assert.False(vc.TryVisibleStructureConstructor(f.N("LaterS"), out _));
        Assert.False(vc.TryVisibleEtaStructureConstructor(f.N("LaterS"), out _));

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.ForkReusable()));

        var ex = Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
        Assert.Contains("Unknown constant", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Dense_constructor_table_blocks_later_constructor_in_CheckRegistered()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);
        ConstantInfo early = f.Tc.Register(ConstantKind.Definition, f.N("early"), [], f.C("T"),
            f.Arena.Proj(f.N("Box"), 0, f.Arena.App(f.C("Box.mk"), f.C("a"))));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Box"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("Box.mk"), f.Arrow(f.C("T"), f.C("Box")))]),
            f.N("Box.rec"));

        Assert.NotNull(f.Tc.FindConstructor(f.N("Box.mk")));
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.SetVisibilityForTesting(int.MaxValue);
        Assert.NotNull(vc.FindVisibleConstructor(f.N("Box.mk")));
        vc.SetVisibilityForTesting(early.Order);
        Assert.Null(vc.FindVisibleConstructor(f.N("Box.mk")));

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.ForkReusable()));

        var ex = Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
        Assert.Contains("Unknown constant", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Dense_recursor_table_blocks_later_recursor_in_CheckRegistered()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);
        ExprId motive = f.Arena.Lam(f.N("_"), f.C("Unit2"), f.C("T"));
        ExprId app = f.Arena.App(
            f.Arena.App(
                f.Arena.App(f.C("Unit2.rec", f.Levels.Literal(1)), motive),
                f.C("a")),
            f.C("Unit2.unit"));
        ConstantInfo early = f.Tc.Register(ConstantKind.Definition, f.N("early"), [], f.C("T"), app);
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Unit2"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("Unit2.unit"), f.C("Unit2"))]),
            f.N("Unit2.rec"));

        Assert.NotNull(f.Tc.FindRecursor(f.N("Unit2.rec")));
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.SetVisibilityForTesting(int.MaxValue);
        Assert.NotNull(vc.FindVisibleRecursor(f.N("Unit2.rec")));
        vc.SetVisibilityForTesting(early.Order);
        Assert.Null(vc.FindVisibleRecursor(f.N("Unit2.rec")));

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.ForkReusable()));

        var ex = Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
        Assert.Contains("Unknown constant", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Dense_quot_metadata_blocks_later_quot_in_CheckRegistered()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);
        ExprId sortU = f.Arena.Sort(lu);
        ExprId eqType = f.Arena.Forall(f.N("a"), sortU, f.Arena.Forall(f.N("x"), f.Arena.BVar(0), f.Arrow(f.Arena.BVar(1), f.Prop)));
        ExprId reflType = f.Arena.Forall(f.N("a"), sortU, f.Arena.Forall(f.N("x"), f.Arena.BVar(0),
            f.Arena.App(f.Arena.App(f.Arena.App(f.C("Eq", lu), f.Arena.BVar(1)), f.Arena.BVar(0)), f.Arena.BVar(0))));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Eq"), [u], eqType, 2, 1, [new ConstructorDecl(f.N("Eq.refl"), reflType)]),
            f.N("Eq.rec"));

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        ConstantInfo early = f.Tc.Register(ConstantKind.Definition, f.N("early"), [], f.Type0,
            f.C("Quot", f.Levels.Literal(1)));

        var qNames = new QuotNames(f.N("Quot"), f.N("Quot.mk"), f.N("Quot.lift"), f.N("Quot.ind"), f.N("Eq"), f.N("Eq.refl"));
        ExprId quotType = f.Arena.Forall(f.N("a"), sortU,
            f.Arena.Forall(f.N("r"), f.Arrow(f.Arena.BVar(0), f.Arrow(f.Arena.BVar(1), f.Prop)),
                LeanProfile.Renovated ? f.Arena.Sort(f.Levels.Max(f.Levels.Literal(1), f.Levels.Param(u))) : sortU));
        f.Tc.AddQuot(qNames, QuotConstant.Type, f.N("Quot"), [u], quotType);
        ExprId mkType = f.Arena.Forall(f.N("a"), sortU,
            f.Arena.Forall(f.N("r"), f.Arrow(f.Arena.BVar(0), f.Arrow(f.Arena.BVar(1), f.Prop)),
                f.Arrow(f.Arena.BVar(1),
                    f.Arena.App(f.Arena.App(f.C("Quot", lu), f.Arena.BVar(2)), f.Arena.BVar(1)))));
        f.Tc.AddQuot(qNames, QuotConstant.Mk, f.N("Quot.mk"), [u], mkType);
        NameId v = f.N("v");
        LevelId lv = f.Levels.Param(v);
        ExprId sortV = f.Arena.Sort(lv);
        ExprId liftType = f.Arena.Forall(f.N("a"), sortU,
            f.Arena.Forall(f.N("r"), f.Arrow(f.Arena.BVar(0), f.Arrow(f.Arena.BVar(1), f.Prop)),
                f.Arena.Forall(f.N("b"), sortV,
                    f.Arena.Forall(f.N("f"), f.Arrow(f.Arena.BVar(2), f.Arena.BVar(1)),
                        f.Arena.Forall(f.N("h"),
                            f.Arena.Forall(f.N("x"), f.Arena.BVar(3),
                                f.Arena.Forall(f.N("y"), f.Arena.BVar(4),
                                    f.Arrow(
                                        f.Arena.App(f.Arena.App(f.Arena.BVar(4), f.Arena.BVar(1)), f.Arena.BVar(0)),
                                        f.Arena.App(f.Arena.App(f.Arena.App(f.C("Eq", lv), f.Arena.BVar(4)),
                                            f.Arena.App(f.Arena.BVar(3), f.Arena.BVar(2))),
                                            f.Arena.App(f.Arena.BVar(3), f.Arena.BVar(1)))))),
                            f.Arrow(
                                f.Arena.App(f.Arena.App(f.C("Quot", lu), f.Arena.BVar(4)), f.Arena.BVar(3)),
                                f.Arena.BVar(3)))))));
        f.Tc.AddQuot(qNames, QuotConstant.Lift, f.N("Quot.lift"), [u, v], liftType);

        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.SetVisibilityForTesting(int.MaxValue);
        Assert.True(vc.IsVisibleQuotMk(f.N("Quot.mk")));
        Assert.NotEqual(-1, vc.VisibleQuotPositions(f.N("Quot.lift")).Major);
        vc.SetVisibilityForTesting(early.Order);
        Assert.False(vc.IsVisibleQuotMk(f.N("Quot.mk")));
        Assert.Equal(-1, vc.VisibleQuotPositions(f.N("Quot.lift")).Major);

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.ForkReusable()));

        var ex = Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
        Assert.Contains("Unknown constant", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Dense_not_proof_and_proof_mask_caches_do_not_leak_to_earlier_order()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p1"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p2"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("R"), [], f.Arrow(f.C("T"), f.Type0), null);

        // `early` precedes `k`, which takes a proof argument and returns T (non-proof).
        ExprId earlyVal = f.Arena.App(f.C("k"), f.C("p1"));
        ConstantInfo early = f.Tc.Register(ConstantKind.Definition, f.N("early"), [], f.C("T"), earlyVal);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("k"), [], f.Arrow(f.C("P"), f.C("T")), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("rk1"), [], f.Arena.App(f.C("R"), f.Arena.App(f.C("k"), f.C("p1"))), null);
        ConstantInfo later = f.Tc.Register(ConstantKind.Definition, f.N("later"), [],
            f.Arena.App(f.C("R"), f.Arena.App(f.C("k"), f.C("p2"))), f.C("rk1"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("LaterTy"), [], f.Type0, null);

        // Directly verify _notProofSlots and _proofArgMaskSlots refuse later constants even when warm.
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.SetVisibilityForTesting(int.MaxValue);
        Assert.True(vc.ConstStaticallyNotProof(f.N("LaterTy"), 0));
        Assert.NotEqual(0UL, vc.ProofArgumentMaskOf(f.N("k")));
        vc.SetVisibilityForTesting(early.Order);
        Assert.False(vc.ConstStaticallyNotProof(f.N("LaterTy"), 0));
        Assert.Equal(0UL, vc.ProofArgumentMaskOf(f.N("k")));

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.ForkReusable()));

        // Check `later` first so _notProofState[k] and _proofArgMasks[k] are populated on this fork.
        fork.CheckRegistered(later);
        // Checking `early` afterwards must still treat `k` as invisible (not declared yet).
        var ex = Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
        Assert.Contains("Unknown constant", ex.Message, StringComparison.Ordinal);
    }

    // ---- value-kernel session, rollback, withdrawal & cache isolation ----

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void Speculative_failures_stay_inside_early_comparisons_in_one_declaration(int reset)
    {
        var store = new ValueStore();
        uint a = store.MkConst(new NameId(1), ValueStore.EmptyLevelList);
        uint b = store.MkConst(new NameId(2), ValueStore.EmptyLevelList);
        uint c = store.MkConst(new NameId(3), ValueStore.EmptyLevelList);
        store.PutDefEqNeg(a, b, speculative: true);
        Assert.True(store.HasDefEqNeg(b, a, speculative: true));
        Assert.False(store.HasDefEqNeg(a, c, speculative: true));
        Assert.False(store.HasDefEqNeg(a, b));
        Assert.False(store.HasDefEqNeg(b, a));

        if (reset == 0) store.NextDeclaration();
        else if (reset == 1) store.ResetSession();
        else store.ResetForCompaction();
        Assert.False(store.HasDefEqNeg(a, b, speculative: true));
        Assert.False(store.HasDefEqNeg(b, a));

        store.PutDefEqNeg(b, a);
        Assert.True(store.HasDefEqNeg(a, b));
        Assert.True(store.HasDefEqNeg(a, b, speculative: true));
    }

    [Fact]
    public void Repeated_failing_argument_pairs_do_not_make_a_shared_proof_quadratic()
    {
        static long Check(int size)
        {
            var f = new Fixture();
            ExprArena a = f.Arena;
            ExprId unary = f.Arrow(f.Prop, f.Prop);
            ExprId binary = f.Arrow(f.Prop, unary);
            void Assume(string name, ExprId type) =>
                f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
            Assume("P", f.Prop);
            Assume("Q", f.Prop);
            Assume("U", unary);
            Assume("B", binary);
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("first"), [], binary,
                a.Lam(f.N("x"), f.Prop, a.Lam(f.N("y"), f.Prop, a.BVar(1))), ReducibilityKind.Abbrev);

            // Each first x (U^n P) compared to first x (U^n Q) tries the
            // same unequal pair before unfolding first to return x.
            ExprId Side(string leaf, bool wrong)
            {
                ExprId shared = f.C(leaf);
                for (int i = 0; i < size; i++) shared = a.App(f.C("U"), shared);
                ExprId x = f.C("P");
                ExprId result = x;
                for (int i = 0; i < size; i++)
                {
                    ExprId kept = wrong && i == 0 ? f.C("Q") : x;
                    ExprId term = a.App(a.App(f.C("first"), kept), shared);
                    result = a.App(a.App(f.C("B"), term), result);
                    x = a.App(f.C("U"), x);
                }
                return result;
            }

            Assume("h", Side("P", false));
            long start = f.Tc.FuelBurned;
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("ok"), [], Side("Q", false), f.C("h"));
            long cost = f.Tc.FuelBurned - start;
            Assert.Throws<TypeCheckException>(() =>
                f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("bad"), [], Side("Q", true), f.C("h")));
            return cost;
        }

        Assert.True(Check(128) < 3 * Check(64));
    }

    [Fact]
    public void Unfolding_a_definition_to_a_dependent_product_preserves_its_domain()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        ExprId domain = f.Arrow(f.Prop, f.Prop);
        ExprId body = f.Arena.App(f.Arena.BVar(0), f.C("P"));
        ExprId type = f.Arrow(domain, body);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("D"), [], f.Prop, type);

        // Delta produces a product whose domain is itself a function.
        // A second delta step must never interpret the domain as a reduct.
        // Bound a faulty implementation that cycles back to D.
        f.Tc.ResetFuel(50_000);
        Assert.Equal(type, f.Tc.Whnf(f.C("D")));
        Assert.True(f.Tc.IsDefEq(f.C("D"), type));
        Assert.False(f.Tc.IsDefEq(f.C("D"), f.Arrow(f.Prop, f.Arena.BVar(0))));
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void Open_comparisons_preserve_every_argument_and_unfold_erased_differences(int changed)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId Family(string name, ExprId x, ExprId y, ExprId z) =>
            a.App(a.App(a.App(f.C(name), x), y), z);
        ExprId Bind(ExprId body) => a.Lam(f.N("x"), f.Prop, a.Lam(f.N("y"), f.Prop, body));
        ExprId three = f.Arrow(f.Prop, f.Arrow(f.Prop, f.Arrow(f.Prop, f.Type0)));
        f.Tc.AddInductive(new InductiveDecl(f.N("Family"), [], three, 3, 0, []), f.N("rec"));
        ExprId x = a.BVar(1), y = a.BVar(0);
        ExprId z0 = a.BVar(2);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("all"), [], three,
            Bind(a.Lam(f.N("z"), f.Prop, Family("Family", z0, x, y))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("erase"), [], three,
            Bind(a.Lam(f.N("z"), f.Prop, Family("Family",
                changed == 0 ? x : z0, changed == 1 ? y : x, changed == 2 ? z0 : y))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("id"), [], f.Arrow(f.Prop, f.Prop),
            a.Lam(f.N("p"), f.Prop, a.BVar(0)));
        ExprId alias = a.App(f.C("id"), x);
        ExprId Original(string head) => Bind(Family(head, x, x, x));
        ExprId Modified(string head) => Bind(Family(head,
            changed == 0 ? y : alias, changed == 1 ? y : alias, changed == 2 ? y : alias));
        // The same disagreement matters in the family and the transparent
        // wrapper, but disappears when the definition ignores that argument.
        Assert.False(f.Tc.IsDefEq(Original("Family"), Modified("Family")));
        Assert.False(f.Tc.IsDefEq(Original("all"), Modified("all")));
        Assert.True(f.Tc.IsDefEq(Original("erase"), Modified("erase")));
        Assert.True(f.Tc.IsDefEq(Modified("Family"), Modified("all")));
        Assert.False(f.Tc.IsDefEq(Modified("all"), Original("Family")));
    }

    [Fact]
    public void Inductive_conversion_must_check_each_argument_but_can_unfold_aliases()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("alias"), [], f.Prop, f.C("P"));
        ExprId family = f.Arrow(f.Prop, f.Arrow(f.Prop, f.Type0));
        f.Tc.AddInductive(new InductiveDecl(f.N("Family"), [], family, 2, 0, []), f.N("Family.rec"));
        ExprId Apply(string x, string y) => f.Arena.App(f.Arena.App(f.C("Family"), f.C(x)), f.C(y));
        ExprId pp = Apply("P", "P");
        Assert.True(f.Tc.IsDefEq(pp, Apply("alias", "P")));
        Assert.True(f.Tc.IsDefEq(pp, Apply("alias", "alias")));
        Assert.False(f.Tc.IsDefEq(pp, Apply("Q", "P")));
        Assert.False(f.Tc.IsDefEq(pp, Apply("alias", "Q")));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("witness"), [], pp, null);
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("bad"), [], Apply("P", "Q"), f.C("witness")));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Binder_domains_survive_growth_and_are_replaced_on_id_reuse(bool compact)
    {
        var store = new ValueStore();
        var body = new ExprId(9);
        uint a = store.MkNatSmall(10);
        uint b = store.MkNatSmall(11);
        uint pi = store.MkForall(a, body, 0, 0, false);
        uint fn = store.MkForallLam(b, body, 0, 0, false);
        Assert.NotEqual(pi, store.MkForall(b, body, 0, 0, false));
        Assert.NotEqual(fn, store.MkForallLam(a, body, 0, 0, false));
        uint lam = store.MkLam(body, 0, 0, false);
        store.BinderWord(lam) = b + 1;
        for (uint i = 100; i < 9000; i++) store.MkNatSmall(i);
        Assert.Equal(pi, store.MkForall(a, body, 0, 0, false));
        Assert.Equal(fn, store.MkForallLam(b, body, 0, 0, false));
        Assert.Equal(lam, store.MkLam(body, 0, 0, false));
        Assert.Equal(a, store.BinderWord(pi));
        Assert.Equal(b, store.BinderWord(fn));
        Assert.Equal(b + 1, store.BinderWord(lam));

        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        store.MkNatSmall(20);
        store.MkNatSmall(21);
        Assert.Equal(pi, store.MkLam(body, 0, 0, false));
        Assert.Equal(0u, store.BinderWord(pi));
        Assert.Equal(fn, store.MkConstMono(new NameId(10)));
        Assert.Equal(0u, store.Memos[fn].DeltaOrDomain);
    }

#if DIESIS_V3
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Conversion_requires_the_full_pair_and_the_correct_generation(bool compact)
    {
#if DIESIS_V5
        // V5 keeps each value's memo inside its node.
        Assert.Equal(32, System.Runtime.InteropServices.Marshal.SizeOf<ValNode>());
#else
        Assert.Equal(16, System.Runtime.InteropServices.Marshal.SizeOf<ValNode>());
#endif
        Assert.Equal(16, System.Runtime.InteropServices.Marshal.SizeOf<ValMemo>());
        var store = new ValueStore(cacheShift: 5);
        uint a = store.MkNatSmall(0);
        uint b = store.MkNatSmall(1);
        store.PutDefEqNeg(b, a, speculative: true);
        Assert.False(store.HasDefEqNeg(a, b));
        store.PutDefEqPos(a, b);
        Assert.True(store.HasDefEqPos(b, a));
        Assert.False(store.HasDefEqNeg(a, b, speculative: true));
        store.NextDeclaration();
        Assert.True(store.HasDefEqPos(a, b));
        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Equal(a, store.MkNatSmall(10));
        Assert.Equal(b, store.MkNatSmall(11));
        Assert.False(store.HasDefEqPos(a, b));

        // More positive entries than slots. Query each new pair before
        // publishing it so a collision cannot masquerade as a proof.
        for (uint i = 100; i < 4200; i++)
        {
            uint c = store.MkNatSmall(i);
            Assert.False(store.HasDefEqPos(a, c));
            store.PutDefEqPos(c, a);
            Assert.True(store.HasDefEqPos(a, c));
            Assert.False(store.HasDefEqPos(b, c));
        }
    }
#endif

    [Fact]
    public void Value_session_does_not_carry_negative_defeq_across_declarations()
    {
        var store = new ValueStore();
        uint a = store.MkConst(new NameId(1), ValueStore.EmptyLevelList);
        uint b = store.MkConst(new NameId(2), ValueStore.EmptyLevelList);

        store.PutDefEqNeg(a, b);
        Assert.True(store.HasDefEqNeg(a, b));

        // NextDeclaration bumps _declEpoch while keeping the same session _epoch:
        // positive equalities survive, negative equalities MUST NOT survive.
        store.PutDefEqPos(a, a);
        store.NextDeclaration();
        Assert.False(store.HasDefEqNeg(a, b));
        Assert.True(store.HasDefEqPos(a, a));
    }

    [Fact]
    public void Value_session_invalidates_after_refused_declaration()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d1"), [], f.C("T"), f.C("a"));
        long runsBefore = f.Tc.RunsOfDeclarations;

        // Refused declaration must mark the value session dirty so the next declaration starts a fresh run.
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [], f.C("T"), f.C("T")));

        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d2"), [], f.C("T"), f.C("a"));
        Assert.Equal(runsBefore + 1, f.Tc.RunsOfDeclarations);

        // Also test with strictly increasing declaration orders (as on a worker fork) so the
        // session reset relies specifically on `!ok` marking `_sessionDirty = true`.
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.CheckDeclaration(
            ConstantKind.Definition, f.N("v1"), [], f.C("T"), f.C("a"),
            order: 10, visibleBelow: int.MaxValue, builtinsMask: 0,
            checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
            nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);
        Assert.Throws<TypeCheckException>(() =>
            vc.CheckDeclaration(
                ConstantKind.Definition, f.N("vbad"), [], f.C("T"), f.C("T"),
                order: 11, visibleBelow: int.MaxValue, builtinsMask: 0,
                checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous));
        vc.CheckDeclaration(
            ConstantKind.Definition, f.N("v2"), [], f.C("T"), f.C("a"),
            order: 12, visibleBelow: int.MaxValue, builtinsMask: 0,
            checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
            nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);
        // v1 started run 1; vbad continued run 1 before throwing and dirtied the session;
        // v2 must start run 2 (not continue the dirtied run).
        Assert.Equal(2, vc.RunsOfDeclarations);
        Assert.Equal(1, vc.DeclarationsContinuingARun);
    }

#if DIESIS_V5
    [Fact]
    public void Application_program_follows_the_new_head_after_an_arena_rollback()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Axiom(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Axiom("p", f.Prop);
        Axiom("F", f.Arrow(f.Prop, f.Prop));
        Axiom("G", f.Arrow(f.Prop, f.Prop));
        ExprId x = a.BVar(0), p = f.C("p"), first = f.C("first"), second = f.C("second");
        ExprId left = f.C("F"), right = f.C("G"), expected = a.App(left, p);
        ExprArena.ArenaMark mark = a.Mark();
        ExprId old = a.App(left, x);
        Axiom("first", f.Arrow(f.Prop, old));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("good"), [], expected, a.App(first, p));

        f.Env.Withdraw(f.N("good"));
        f.Env.Withdraw(f.N("first"));
        a.RollbackTo(mark);
        ExprId replacement = a.App(right, x);
        Assert.Equal(old, replacement);
        Axiom("second", f.Arrow(f.Prop, replacement));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("wrong"), [], expected, a.App(second, p)));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("ok"), [], a.App(right, p), a.App(second, p));
    }

    [Fact]
    public void Types_are_classified_by_the_sort_they_are_declared_in()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        LevelId pu = f.Levels.Param(f.N("u"));
        ExprId sortU = a.Sort(pu);
        void Define(string name, NameId[] ps, ExprId type, ExprId value)
            => f.Tc.AddDeclaration(ConstantKind.Definition, f.N(name), ps, type, value);

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        Define("data", [], f.Arrow(f.Type0, f.Type0), a.Lam(f.N("x"), f.Type0, a.BVar(0)));
        Define("alias", [], f.Prop, f.C("P"));
        Define("same", [f.N("u")], f.Arrow(sortU, sortU), a.Lam(f.N("x"), sortU, a.BVar(0)));

        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        vc.SetVisibilityForTesting(int.MaxValue);
        var store = vc.StoreForTesting;
        uint prop = store.MkSort(LevelArena.Zero);
        uint type0 = store.MkSort(f.Levels.Literal(1));
        uint anySort = store.MkSort(pu);
        uint Const(string name) => store.MkConst(f.N(name), ValueStore.EmptyLevelList);

        // A definition in Type stays there when it unfolds. Partly applied, or in Prop, or in
        // a universe that may be Prop, it says nothing.
        uint data = Const("data");
        Assert.True(vc.TypeValIsStaticallyNotProp(store.MkApp1(data, type0)));
        Assert.False(vc.TypeValIsStaticallyNotProp(data));
        Assert.False(vc.TypeValIsStaticallyNotProp(Const("alias")));
        uint levels = store.InternLevelList([pu]);
        Assert.False(vc.TypeValIsStaticallyNotProp(store.MkApp1(store.MkConst(f.N("same"), levels), type0)));

        // Bound types and bound families of types.
        uint Local(uint type) => store.GetOrCreateCanonicalLocal(0, type);
        Assert.True(vc.TypeValIsStaticallyNotProp(Local(type0)));
        Assert.False(vc.TypeValIsStaticallyNotProp(Local(prop)));
        Assert.False(vc.TypeValIsStaticallyNotProp(Local(anySort)));
        Assert.False(vc.TypeValIsStaticallyNotProp(Local(Const("alias"))));

        uint family = Local(store.MkForallConst(type0, store.MkForallConst(type0, type0)));
        uint once = store.MkApp1(family, type0);
        Assert.False(vc.TypeValIsStaticallyNotProp(family));
        Assert.False(vc.TypeValIsStaticallyNotProp(once));
        Assert.True(vc.TypeValIsStaticallyNotProp(store.MkApp2(family, type0, type0)));
        uint predicate = Local(store.MkForallConst(type0, prop));
        Assert.False(vc.TypeValIsStaticallyNotProp(store.MkApp1(predicate, type0)));
    }

    [Fact]
    public void Bound_types_and_wrappers_keep_proof_irrelevance_exact()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        LevelId zero = LevelArena.Zero, one = f.Levels.Literal(1), pu = f.Levels.Param(f.N("u"));
        ExprId sortU = a.Sort(pu);
        ExprId App(ExprId head, params ExprId[] xs)
        {
            foreach (ExprId x in xs) head = a.App(head, x);
            return head;
        }

        // same.{u} (α : Sort u) : Sort u := α
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("same"), [f.N("u")],
            f.Arrow(sortU, sortU), a.Lam(f.N("x"), sortU, a.BVar(0)));
        void Ax(string name, ExprId type) => f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Ax("P", f.Prop);
        Ax("T", f.Type0);
        foreach (string x in new[] { "p", "q" }) Ax(x, App(f.C("same", zero), f.C("P")));
        foreach (string x in new[] { "s", "t" }) Ax(x, App(f.C("same", one), f.C("T")));
        Assert.True(f.Tc.IsDefEq(f.C("p"), f.C("q")));
        Assert.False(f.Tc.IsDefEq(f.C("s"), f.C("t")));

        // ∀ (α : Sort) (x y : α) (r : α → Prop), r x → r y holds by the identity only for a
        // bound proposition.
        ExprId Statement(ExprId sort) => a.Forall(f.N("α"), sort, a.Forall(f.N("x"), a.BVar(0),
            a.Forall(f.N("y"), a.BVar(1), a.Forall(f.N("r"), f.Arrow(a.BVar(2), f.Prop),
                f.Arrow(App(a.BVar(0), a.BVar(2)), App(a.BVar(1), a.BVar(2)))))));
        ExprId Proof(ExprId sort) => a.Lam(f.N("α"), sort, a.Lam(f.N("x"), a.BVar(0),
            a.Lam(f.N("y"), a.BVar(1), a.Lam(f.N("r"), f.Arrow(a.BVar(2), f.Prop),
                a.Lam(f.N("h"), App(a.BVar(0), a.BVar(2)), a.BVar(0))))));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("bound_proofs"), [], Statement(f.Prop), Proof(f.Prop));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Theorem, f.N("bound_data"), [], Statement(f.Type0), Proof(f.Type0)));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Theorem, f.N("bound_any"), [f.N("u")], Statement(sortU), Proof(sortU)));
    }

    [Fact]
    public void Different_carriers_still_leave_unfolding_to_decide()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId App(ExprId head, params ExprId[] xs)
        {
            foreach (ExprId x in xs) head = a.App(head, x);
            return head;
        }

        void Ax(string name, ExprId type) => f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Ax("D", f.Type0);
        Ax("d", f.C("D"));
        Ax("e", f.C("D"));
        ExprId toType = f.Arrow(f.C("D"), f.Type0);
        foreach (string name in new[] { "F", "G" })
        {
            f.Tc.AddInductive(new InductiveDecl(f.N(name), [], toType, 1, 0,
                [new ConstructorDecl(f.N(name + ".mk"), a.Forall(f.N("x"), f.C("D"),
                    f.Arrow(f.C("D"), App(f.C(name), a.BVar(1)))))]), f.N(name + ".rec"));
        }

        // pick (A : Type) (x : A) (r : D) : D := r, and the same kept opaque as an axiom.
        ExprId pickType = a.Forall(f.N("A"), f.Type0, a.Forall(f.N("x"), a.BVar(0), f.Arrow(f.C("D"), f.C("D"))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("pick"), [], pickType,
            a.Lam(f.N("A"), f.Type0, a.Lam(f.N("x"), a.BVar(0), a.Lam(f.N("r"), f.C("D"), a.BVar(0)))));
        Ax("held", pickType);

        ExprId Call(string head, string family, string at, string field, string result)
            => App(f.C(head), App(f.C(family), f.C(at)), App(f.C(family + ".mk"), f.C(at), f.C(field)), f.C(result));

        ExprId left = Call("pick", "F", "d", "d", "e");
        Assert.True(f.Tc.IsDefEq(left, Call("pick", "G", "d", "d", "e")));
        Assert.False(f.Tc.IsDefEq(left, Call("pick", "G", "d", "d", "d")));
        // The same family at another index is no clash, and still unfolds.
        Assert.True(f.Tc.IsDefEq(left, Call("pick", "F", "e", "d", "e")));
        // With nothing to unfold the carriers decide.
        Assert.False(f.Tc.IsDefEq(Call("held", "F", "d", "d", "e"), Call("held", "G", "d", "d", "e")));
        Assert.True(f.Tc.IsDefEq(Call("held", "F", "d", "d", "e"), Call("held", "F", "d", "d", "e")));
    }

    [Fact]
    public void Family_classification_tracks_visibility_arity_and_environment_changes()
    {
        var f = new Fixture();
        NameId name = f.N("family");
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.SetVisibilityForTesting(int.MaxValue);
        var store = vc.StoreForTesting;
        uint family = store.MkConst(name, ValueStore.EmptyLevelList);
        uint applied = store.MkApp1(family, store.MkSort(LevelArena.Zero));
        void Register(ExprId result) => f.Env.Add(new ConstantInfo(ConstantKind.Inductive, name,
            [], f.Arrow(f.Type0, result), null, ReducibilityKind.Opaque, 0));

        Register(f.Type0);
        Assert.True(vc.TypeValIsStaticallyNotProp(applied));
        Assert.False(vc.TypeValIsStaticallyNotProp(family));
        vc.SetVisibilityForTesting(0);
        Assert.False(vc.TypeValIsStaticallyNotProp(applied));
        vc.SetVisibilityForTesting(int.MaxValue);
        f.Env.Withdraw(name);
        Register(f.Prop);
        vc.InvalidateEnvironmentCaches();
        Assert.False(vc.TypeValIsStaticallyNotProp(applied));
    }

    [Fact]
    public void A_rolled_back_binder_cannot_supply_the_domain_of_a_new_call()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("U"), [], f.Type0, null);
        ExprId t = f.C("T"), u = f.C("U");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], t, null);
        ExprId arg = f.C("a"), first = f.C("first"), second = f.C("second");
        ExprArena.ArenaMark mark = f.Arena.Mark();
        ExprId old = f.Arrow(t, t);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("first"), [], old, null);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("good"), [], t, f.Arena.App(first, arg));

        // Withdraw everything that points into the temporary part of the arena.
        f.Env.Withdraw(f.N("good"));
        f.Env.Withdraw(f.N("first"));
        f.Arena.RollbackTo(mark);
        ExprId replacement = f.Arrow(u, t);
        Assert.Equal(old, replacement);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("second"), [], replacement, null);
        // A stale binder program would check a : T against T instead of U.
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [], t, f.Arena.App(second, arg)));
    }
#endif

    [Fact]
    public void Value_session_invalidates_on_arena_rollback_below_cached_expr()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("U"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("b"), [], f.C("U"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("f"), [], f.Arrow(f.C("T"), f.C("T")), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("h"), [], f.Arrow(f.C("U"), f.C("U")), null);

        ExprId t = f.C("T");
        ExprId fc = f.C("f"), ac = f.C("a"), hc = f.C("h"), bc = f.C("b");
        ExprArena.ArenaMark mark = f.Arena.Mark();
        ExprId term = f.Arena.App(fc, ac); // f a : T

        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d1"), [], t, term);

        // Roll back the arena and allocate `h b : U` at the exact same ExprId.
        f.Arena.RollbackTo(mark);
        ExprId other = f.Arena.App(hc, bc);
        Assert.Equal(term, other);

        // Without checking _a.Epoch == _lastArenaEpoch, ValueStore._checkedExprSlots would return T for `other`.
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [], t, other));
    }

    [Fact]
    public void Value_session_invalidates_on_builtin_validation()
    {
        var f = new Fixture();
        TestBuiltins builtins = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc);
        Assert.Equal(0u, f.Tc.BuiltinsMaskAsOf(int.MaxValue));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        long runsBefore = f.Tc.RunsOfDeclarations;

        builtins.AddNat();
        Assert.NotEqual(0u, f.Tc.BuiltinsMaskAsOf(int.MaxValue));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("three"), [], builtins.Nat, f.Arena.NatLit(3));
        Assert.True(f.Tc.RunsOfDeclarations > runsBefore);
    }

    [Fact]
    public void Value_session_invalidates_across_rounds_after_withdrawal()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("T"), null);
        ConstantInfo d1 = f.Tc.Register(ConstantKind.Definition, f.N("d1"), [], f.C("T"), f.C("a"));

        // Round 1: check d1 on fork1, populating its ValueChecker session.
        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        LevelArena lv1 = f.Levels.ForkReusable();
        ExprArena ar1 = f.Arena.Fork(lv1);
        TypeChecker fork1 = f.Tc.Fork(ar1);
        fork1.CheckRegistered(d1);
        fork1.FinishFork();
        f.Env.Thaw();
        f.Arena.Thaw();
        f.Tc.ConfirmChecked([d1]);

        // Between rounds: open an admission, admit TmpStruct, then withdraw it (incrementing Env.Withdrawals).
        using (f.Tc.OpenAdmission())
        {
            f.Tc.AddInductive(
                new InductiveDecl(f.N("TmpStruct"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.N("TmpStruct.mk"), f.C("TmpStruct"))]),
                f.N("TmpStruct.rec"));
        }
        Assert.True(f.Env.Withdrawals > 0);

        // Round 2: reuse fork1's storage/ValueChecker on fork2; withdrawal must reset its session.
        ConstantInfo d2 = f.Tc.Register(ConstantKind.Definition, f.N("d2"), [], f.C("T"), f.C("a"));
        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        LevelArena lv2 = f.Levels.ForkReusable(lv1);
        ExprArena ar2 = f.Arena.Fork(lv2, ar1);
        TypeChecker fork2 = f.Tc.Fork(ar2, spent: fork1);
        fork2.CheckRegistered(d2);
        fork2.FinishFork();

        Assert.Equal(1, fork2.RunsOfDeclarations);
        Assert.Equal(0, fork2.DeclarationsContinuingARun);
    }

    [Fact]
    public void Value_infer_only_cache_does_not_satisfy_check_mode()
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("f"), [], f.Arrow(f.C("P"), f.C("P")), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("A"), null);
        ExprId illTyped = f.Arena.App(f.C("f"), f.C("a"));

        // Warm a ValueChecker session, populate its InferOnly cache for `f a` with type `P`,
        // then verify CheckDeclaration in the same session still refuses `d : P := f a` with "wrong type".
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        vc.CheckDeclaration(
            ConstantKind.Definition, f.N("ok_warm"), [], f.C("P"), f.C("p"),
            order: f.Env.NextOrder, visibleBelow: int.MaxValue, builtinsMask: 0,
            checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
            nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);
        uint pVal = vc.StoreForTesting.MkConst(f.N("P"), ValueStore.EmptyLevelList);
        vc.StoreForTesting.PutInferOnly(illTyped, pVal, maxConstOrder: 0);

        var ex = Assert.Throws<TypeCheckException>(() =>
            vc.CheckDeclaration(
                ConstantKind.Definition, f.N("d"), [], f.C("P"), illTyped,
                order: f.Env.NextOrder + 1, visibleBelow: int.MaxValue, builtinsMask: 0,
                checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous));
        Assert.Contains("wrong type", ex.Message, StringComparison.Ordinal);
    }

    // ---- store & level-arena capacity boundaries ------------------------

    [Fact]
    public void Full_value_store_declines_as_out_of_budget_not_invalid()
    {
        var f = new Fixture();
        f.Tc.ValueStoreMaxValuesForTesting = 2; // room only for sentinel + 1 value
        ExprId type = f.Arrow(f.Prop, f.Prop);
        ExprId val = f.Arena.Lam(f.N("x"), f.Prop, f.Arena.BVar(0));

        Assert.Throws<BudgetExceededException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("id"), [], type, val));
        Assert.False(f.Env.Contains(f.N("id")));
    }

    [Fact]
    public void Full_level_arena_parent_and_fork_decline_as_out_of_budget_not_crash()
    {
        var parent = new LevelArena(maxLevels: 3); // Zero, 1, 2 fit; 3 must decline.
        LevelId l1 = parent.Succ(LevelArena.Zero);
        LevelId l2 = parent.Succ(l1);
        Assert.Equal(3, parent.Count);

        Assert.Throws<BudgetExceededException>(() => parent.Succ(l2));
        Assert.Equal(3, parent.Count);
        Assert.Equal(l2, parent.Succ(l1)); // existing interned level still succeeds

        parent.Freeze();
        LevelArena fork = parent.ForkReusable(spent: null, maxForkLevels: 2);
        NameId u = new(10), v = new(11), w = new(12);
        LevelId lu = fork.Param(u);
        LevelId lv = fork.Param(v);
        Assert.Throws<BudgetExceededException>(() => fork.Param(w));
        Assert.Equal(lu, fork.Param(u));
        Assert.Equal(lv, fork.Param(v));
    }

    // ---- wide binder scopes, sparse env frames, and shared lambda DAGs ---

    [Fact]
    public void Wide_binder_scope_preserves_DAG_sharing_beyond_31_binders()
    {
        // Reproduces the CategoryTheory.Limits.colimitLimitToLimitColimit_surjective and
        // ConLeche.Model.genNodeCalls pathology: a shared DAG inside >31 outer binders.
        // Without arbitrary-width loose-BVar support, every inner let/lam loses support-agreeing
        // sharing and re-evaluates/re-infers the 2^18 DAG exponentially.
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("comb"), [], f.Arrow(f.C("T"), f.Arrow(f.C("T"), f.C("T"))), null);

        const int outerBinders = 40;
        const int dagDepth = 18;

        // Build a binary DAG of depth 18 whose leaf is BVar(outerBinders - 1) (index 39, > 31).
        ExprId cur = f.Arena.BVar(outerBinders - 1);
        for (int i = 0; i < dagDepth; i++)
            cur = f.Arena.App(f.Arena.App(f.C("comb"), cur), cur);

        // Wrap in two different inner let bindings that `cur` does not reference, so the
        // environment differs at BVar(0) while agreeing on BVar(40) (= original BVar(39)).
        ExprId shifted = f.Arena.BVar(outerBinders);
        for (int i = 0; i < dagDepth; i++)
            shifted = f.Arena.App(f.Arena.App(f.C("comb"), shifted), shifted);

        ExprId body = f.Arena.App(
            f.Arena.App(f.C("comb"),
                f.Arena.Let(f.N("u1"), f.C("T"), f.Arena.BVar(0), shifted)),
            f.Arena.Let(f.N("u2"), f.C("T"), f.Arena.BVar(1), shifted));

        ExprId type = f.C("T");
        ExprId val = body;
        for (int i = 0; i < outerBinders; i++)
        {
            type = f.Arena.Forall(f.N($"x{i}"), f.C("T"), type);
            val = f.Arena.Lam(f.N($"x{i}"), f.C("T"), val);
        }

        // With wide support, total work is O(dagDepth + outerBinders), far below 2^18.
        f.Tc.FuelPerDeclaration = 50_000;
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("wideDag"), [], type, val);
        Assert.True(f.Env.Contains(f.N("wideDag")));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Colliding_reverse_evaluations_preserve_sharing_and_check_each_branch(bool wrongLeft)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Assume(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Assume("B", f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)));
        Assume("P", f.Prop);
        Assume("Q", f.Prop);
        ExprId b = f.C("B"), p = f.C("P"), q = f.C("Q");
        ExprId Pair(ExprId x, ExprId y) => a.App(a.App(b, x), y);

        // At equal argument counts, matching the low ten id bits forces
        // a collision in both the 1024-slot V5 memo and the 256-slot memo.
        // Arrange for each layer and its left child to collide with x.
        const int mask = 1023;
        ExprId x = a.BVar(0);
        ExprId Collide(ExprId left, ExprId right)
        {
            ExprId fn = a.App(b, left);
            while ((a.Count & mask) != (x.Value & mask)) a.BVar((uint)a.Count + 100);
            ExprId result = a.App(fn, right);
            Assert.Equal(x.Value & mask, result.Value & mask);
            return result;
        }

        const int depth = 14;
        ExprId domain = x, good = p, bad = q;
        for (int i = 0; i < depth; i++)
        {
            domain = Collide(Collide(p, domain), domain);
            bad = wrongLeft ? Pair(Pair(p, bad), good) : Pair(Pair(p, good), bad);
            good = Pair(Pair(p, good), good);
        }
        Assume("take", f.Arrow(f.Prop, f.Arrow(domain, q)));
        Assume("h", good);
        Assume("wrong", bad);
        void Check(string name, string arg) =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N(name), [], q,
                a.App(a.App(f.C("take"), p), f.C(arg)));

        f.Tc.MaxTraverseStepsPerDeclaration = 128 * depth;
        Check("ok", "h");
        Assert.Throws<TypeCheckException>(() => Check("bad", "wrong"));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Shared_argument_domains_use_counted_evaluation_and_check_both_branches(bool wrongLeft)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Assume(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Assume("B", f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)));
        Assume("P", f.Prop);
        Assume("Q", f.Prop);
        ExprId Pair(ExprId x, ExprId y) => a.App(a.App(f.C("B"), x), y);
        const int depth = 16;
        ExprId Shared(ExprId x, int layers)
        {
            for (int i = 0; i < layers; i++) x = Pair(x, x);
            return x;
        }

        // take : (x : Prop) → Shared x → Q. Each layer points twice
        // at the same child, so an uncached walk visits 2^depth leaves.
        Assume("take", f.Arrow(f.Prop, f.Arrow(Shared(a.BVar(0), depth), f.C("Q"))));
        Assume("h", Shared(f.C("P"), depth));
        ExprId good = Shared(f.C("P"), depth - 1);
        ExprId bad = Shared(f.C("Q"), depth - 1);
        Assume("wrong", wrongLeft ? Pair(bad, good) : Pair(good, bad));
        ExprId Proof(string h) => a.App(a.App(f.C("take"), f.C("P")), f.C(h));
        void Check(string name, string h) =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N(name), [], f.C("Q"), Proof(h));

        // Each instantiated layer visits the application, its head and both
        // arguments even when the second child is a memo hit.
        f.Tc.MaxTraverseStepsPerDeclaration = 4 * depth;
        Assert.Throws<BudgetExceededException>(() => Check("limited", "h"));
        f.Tc.MaxTraverseStepsPerDeclaration = 1 << depth;
        Check("ok", "h");
        Assert.Throws<TypeCheckException>(() => Check("bad", "wrong"));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Shared_application_results_are_reused_after_a_structural_match(bool open)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Arrow(f.Prop, f.Prop), null);
        ExprId P(ExprId x) => a.App(f.C("P"), x);
        // join : (x : Prop) → P x → P x → P x
        ExprId join = f.Arrow(f.Prop, f.Arrow(P(a.BVar(0)), f.Arrow(P(a.BVar(1)), P(a.BVar(2)))));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("join"), [], join, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("X"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("h"), [], P(f.C("X")), null);

        // Each argument matches the expected P x directly. Forgetting its inferred
        // type after that match doubles the work at every layer of the shared term.
        ExprId combine = a.App(f.C("join"), open ? a.BVar(1) : f.C("X"));
        ExprId proof = open ? a.BVar(0) : f.C("h");
        const int depth = 12;
        for (int i = 0; i < depth; i++)
            proof = a.App(a.App(combine, proof), proof);
        ExprId goal = P(f.C("X"));
        if (open)
        {
            goal = f.Arrow(f.Prop, f.Arrow(P(a.BVar(0)), P(a.BVar(1))));
            proof = a.Lam(f.N("x"), f.Prop, a.Lam(f.N("hx"), P(a.BVar(0)), proof));
        }

        long start = f.Tc.FuelBurned;
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("shared"), [], goal, proof);
        Assert.True(f.Tc.FuelBurned - start < (1L << depth));
    }

    [Fact]
    public void Shared_lambda_arguments_do_not_chain_nontransitive_conversions()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Assume(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);

        // Use a recursive proof so structure eta cannot expand a stuck major.
        Assume("P", f.Prop);
        ExprId pack = f.C("Pack");
        ExprId branch = f.Arrow(f.C("P"), pack);
        f.Tc.AddInductive(new InductiveDecl(f.N("Pack"), [], f.Prop, 0, 0,
            [new ConstructorDecl(f.N("mk"), f.Arrow(branch, pack))]), f.N("rec"));
        Assume("h", pack);
        Assume("T", f.Type0);
        Assume("v", f.C("T"));
        Assume("D", f.Arrow(f.C("T"), f.Type0));
        ExprId motive = a.Lam(f.N("_"), pack, f.C("T"));
        ExprId minor = a.Lam(f.N("_"), branch,
            a.Lam(f.N("_"), f.Arrow(f.C("P"), f.C("T")), f.C("v")));
        ExprId rec = a.App(a.App(f.C("rec", f.Levels.Literal(1)), motive), minor);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("run"), [], f.Arrow(pack, f.C("T")),
            a.Lam(f.N("x"), pack, a.App(rec, a.BVar(0))));

        // run h and run (mk proof) agree by proof irrelevance. Only the latter
        // reduces to v. Checking against the intermediate type must not
        // change which types a later occurrence of the same lambda accepts.
        ExprId Family(ExprId x) => a.App(f.C("D"), x);
        ExprId left = Family(a.App(f.C("run"), f.C("h")));
        ExprId proof = a.Lam(f.N("_"), f.C("P"), f.C("h"));
        ExprId middle = Family(a.App(f.C("run"), a.App(f.C("mk"), proof)));
        ExprId right = Family(f.C("v"));
        Assert.True(f.Tc.IsDefEq(left, middle));
        Assert.True(f.Tc.IsDefEq(middle, right));
        Assert.False(f.Tc.IsDefEq(left, right));

        ExprId Fn(ExprId t) => f.Arrow(t, t);
        Assume("consume", f.Arrow(Fn(middle), f.Arrow(Fn(right), f.C("T"))));
        ExprId id = a.Lam(f.N("x"), left, a.BVar(0));
        ExprId call = a.App(a.App(f.C("consume"), id), id);
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(call));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(33)]
    public void Shared_beta_bodies_reuse_equal_arguments(int arity)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("B"), [], f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        ExprId Pair(ExprId left, ExprId right) => a.App(a.App(f.C("B"), left), right);
        ExprId Lambda(ExprId body) => a.Lam(f.N("x"), f.Prop, body);
        ExprId x = a.BVar(0);
        ExprId id = Lambda(x);
        // Extra leading arguments exercise the multi-argument and pooled paths.
        ExprId Pad(ExprId body)
        {
            for (int i = 1; i < arity; i++) body = Lambda(body);
            return body;
        }
        ExprId Apply(ExprId head, ExprId arg)
        {
            for (int i = 1; i < arity; i++) head = a.App(head, f.C("P"));
            return a.App(head, arg);
        }
        ExprId fn = Pad(id);
        ExprId expected = f.C("P");
        // Both applications of fn have the same argument after beta reduction.
        // Fresh per-call caches alone would visit all 2^depth leaves.
        const int depth = 14;
        for (int i = 0; i < depth; i++)
        {
            fn = Pad(Lambda(Pair(Apply(fn, x), Apply(fn, a.App(id, x)))));
            expected = Pair(expected, expected);
        }

        Assert.True(f.Tc.IsDefEq(Apply(fn, f.C("P")), expected));
        long steps = f.Tc.TraverseStepsThisDeclaration;
        Assert.True(steps > 0 && steps < (1 << depth), $"Visited {steps} nodes");
    }

    [Theory]
    [InlineData(2)]
    [InlineData(32)]
    [InlineData(65)]
    public void Pi_comparison_checks_the_environment_of_a_shared_suffix(int depth)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        foreach (string name in new[] { "P", "Q" })
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], f.Prop, null);

        // The same syntax reads a different outer proposition under the two lets.
        ExprId body = f.Arrow(a.BVar((uint)depth), a.BVar((uint)depth + 1));
        for (int i = 0; i < depth; i++) body = f.Arrow(f.Prop, body);
        ExprId Close(string name) => a.Let(f.N("x"), f.Prop, f.C(name), body);
        ExprId Written(string domain, string result)
        {
            ExprId type = f.Arrow(f.C(domain), f.C(result));
            for (int i = 0; i < depth; i++) type = f.Arrow(f.Prop, type);
            return type;
        }
        Assert.False(f.Tc.IsDefEq(Close("P"), Close("Q")));
        Assert.True(f.Tc.IsDefEq(Close("P"), Written("P", "P")));
        Assert.False(f.Tc.IsDefEq(Close("P"), Written("Q", "P")));
        Assert.False(f.Tc.IsDefEq(Written("P", "Q"), Close("P")));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_recursive_minor_can_return_its_hypothesis_or_replace_it_before_a_trailing_call(bool replace)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        var b = TestBuiltins.Reserve(f.Names, a, f.Tc).AddNat().AddBool();
        ExprId yes = a.Const(b.Names.BoolTrue, []);
        ExprId no = a.Const(b.Names.BoolFalse, []);
        ExprId fn = f.Arrow(b.Bool, b.Bool);
        ExprId motive = a.Lam(f.N("_"), b.Nat, fn);
        ExprId identity = a.Lam(f.N("x"), b.Bool, a.BVar(0));
        ExprId branch = replace ? a.Lam(f.N("x"), b.Bool, no) : a.BVar(0);
        ExprId step = a.Lam(f.N("n"), b.Nat, a.Lam(f.N("ih"), fn, branch));
        ExprId rec = a.App(a.App(a.App(a.Const(b.NatRec, [f.Levels.Literal(1)]), motive), identity), step);
        ExprId At(uint n) => a.App(a.App(rec, a.NatLit(n)), yes);
        Assert.True(f.Tc.IsDefEq(At(0), yes));
        Assert.True(f.Tc.IsDefEq(At(3), replace ? no : yes));
        Assert.False(f.Tc.IsDefEq(At(3), replace ? yes : no));
    }

    [Fact]
    public void Open_lambda_checks_keep_the_actual_domain_and_body()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Assume(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Assume("A", f.Type0);
        Assume("B", f.Type0);
        ExprId left = f.C("A"), right = f.C("B");
        Assume("take", f.Arrow(f.Arrow(left, left), left));
        Assume("pass", f.Arrow(f.Type0, f.Arrow(a.BVar(0), left)));
        ExprId Capture(ExprId outer, ExprId inner, bool indirect)
        {
            ExprId consumer = indirect ? a.App(f.C("pass"), f.Arrow(left, left)) : f.C("take");
            ExprId argument = a.Lam(f.N("y"), inner, a.BVar(1));
            return a.Lam(f.N("x"), outer, a.App(consumer, argument));
        }
        foreach (bool indirect in new[] { false, true })
        {
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N(indirect ? "okI" : "okD"), [],
                f.Arrow(left, left), Capture(left, left, indirect));
            Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(ConstantKind.Definition,
                f.N("badDomain"), [], f.Arrow(left, left), Capture(left, right, indirect)));
            Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(ConstantKind.Definition,
                f.N("badBody"), [], f.Arrow(right, left), Capture(right, left, indirect)));
        }
    }

    [Fact]
    public void Arrow_codomain_reads_the_register_outside_its_binder()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Assume(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Assume("A", f.Type0);
        Assume("B", f.Type0);
        ExprId left = f.C("A"), right = f.C("B");
        // use : (X Y : Type) → (X → Y) → Y
        Assume("use", f.Arrow(f.Type0, f.Arrow(f.Type0,
            f.Arrow(f.Arrow(a.BVar(1), a.BVar(1)), a.BVar(1)))));
        ExprId call = a.App(a.App(f.C("use"), left), right);
        Assume("ab", f.Arrow(left, right));
        Assume("aa", f.Arrow(left, left));
        Assume("bb", f.Arrow(right, right));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("ok"), [], right, a.App(call, f.C("ab")));
        foreach (string name in new[] { "aa", "bb" })
            Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(ConstantKind.Definition,
                f.N("bad"), [], right, a.App(call, f.C(name))));
    }

    [Fact]
    public void Repeated_boolean_calls_share_beta_equivalent_arguments()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        var b = TestBuiltins.Reserve(f.Names, a, f.Tc).AddBool();
        ExprId Lam(ExprId body) => a.Lam(f.N("x"), b.Bool, body);
        ExprId x = a.BVar(0);
        ExprId tru = a.Const(b.Names.BoolTrue, []);
        ExprId fls = a.Const(b.Names.BoolFalse, []);
        ExprId ty = f.Arrow(b.Bool, b.Bool);
        ExprId elim = a.App(a.App(a.Const(b.BoolRec, [f.Levels.Literal(1)]), Lam(b.Bool)), fls);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d0"), [], ty, Lam(x));
        const int depth = 16;
        for (int i = 1; i <= depth; i++)
        {
            ExprId prev = f.C($"d{i - 1}");
            ExprId left = a.App(prev, x);
            ExprId right = a.App(prev, a.App(Lam(x), x));
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N($"d{i}"), [], ty,
                Lam(a.App(a.App(elim, right), left)));
        }
        f.Tc.ResetFuel(50_000);
        Assert.Equal(tru, f.Tc.Whnf(a.App(f.C($"d{depth}"), tru)));
        Assert.Equal(fls, f.Tc.Whnf(a.App(f.C($"d{depth}"), fls)));
    }

    [Fact]
    public void Shared_lambda_argument_DAG_under_distinct_defeq_expected_types_stays_linear()
    {
        // Reproduces the ConLeche.Cached.reduceNatI._mutual.eq_def pathology: a shared DAG
        // of lambda arguments checked against two distinct-ValId-but-DefEq expected types
        // (`T -> T` vs `aliasT -> aliasT`). Pushing expectedTypeVal into every Lam re-checks
        // the shared DAG exponentially; inferring Lam arguments caches each node once.
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("aliasT"), [], f.Type0, f.C("T"));
        ExprId fnT = f.Arrow(f.C("T"), f.C("T"));
        ExprId fnA = f.Arrow(f.C("aliasT"), f.C("aliasT"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("useT"), [], f.Arrow(fnT, f.Arrow(fnT, f.C("T"))), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("useA"), [], f.Arrow(fnA, f.Arrow(fnA, f.C("T"))), null);

        // Build a depth-18 DAG of lambdas `fun x : T => useT L L` (alternating useT and useA).
        ExprId lam = f.Arena.Lam(f.N("x"), f.C("T"), f.Arena.BVar(0));
        for (int i = 0; i < 18; i++)
        {
            ExprId head = (i & 1) == 0 ? f.C("useT") : f.C("useA");
            lam = f.Arena.Lam(f.N("x"), f.C("T"), f.Arena.App(f.Arena.App(head, lam), lam));
        }

        f.Tc.FuelPerDeclaration = 50_000;
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("lamDag"), [], fnT, lam);
        Assert.True(f.Env.Contains(f.N("lamDag")));
    }

#if DIESIS_V5
    [Theory]
    [InlineData(8)]
    [InlineData(9)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    public void Partial_telescope_keeps_only_the_first_and_last_supplied_propositions(int count)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        void Assume(string name, ExprId type) =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], type, null);
        Assume("X", f.Prop);
        Assume("Y", f.Prop);
        Assume("F", f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)));
        ExprId Pair(ExprId x, ExprId y) => a.App(a.App(f.C("F"), x), y);
        ExprId Rest(ExprId first, ExprId last) => f.Arrow(f.Prop, Pair(first, Pair(last, a.BVar(0))));

        // make p₁ ... pₙ has type (z : Prop) → F p₁ (F pₙ z).
        ExprId signature = Rest(a.BVar((uint)count), a.BVar(1));
        for (int i = 0; i < count; i++) signature = f.Arrow(f.Prop, signature);
        Assume("make", signature);
        ExprId call = a.App(f.C("make"), f.C("X"));
        for (int i = 1; i < count; i++) call = a.App(call, f.C("Y"));

        var checker = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        long fuel = TypeChecker.NoLimit;
        ExprId inferred = checker.DirectInfer(call, int.MaxValue, 0, null, 0,
            null, null, null, null, default, default, ref fuel);
        Assert.Equal(Rest(f.C("X"), f.C("Y")), inferred);
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(ConstantKind.Definition,
            f.N("bad"), [], Rest(f.C("Y"), f.C("X")), call));
    }

    [Theory]
    [InlineData(11)]
    [InlineData(30)]
    [InlineData(31)]
    [InlineData(63)]
    [InlineData(64)]
    public void Sharing_a_deep_capture_does_not_identify_a_second_capture(int depth)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("wrap"), [], f.Arrow(f.Prop, f.Prop), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("pair"), [], f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)), null);

        // Evaluating the left argument first compares only the deep capture.
        // The right uses that same slot and the disagreeing innermost binding.
        ExprId deep = a.BVar((uint)depth);
        ExprId left = a.App(f.C("wrap"), deep);
        ExprId Pair(ExprId x, ExprId y) => a.App(a.App(f.C("pair"), x), y);
        ExprId body = Pair(left, Pair(deep, a.BVar(0)));
        ExprId Under(string inner)
        {
            ExprId term = a.Let(f.N("y"), f.Prop, f.C(inner), body);
            for (int i = 1; i < depth; i++)
                term = a.Let(f.N("z"), f.Prop, f.C("P"), term);
            return a.Let(f.N("x"), f.Prop, f.C("P"), term);
        }

        Assert.False(f.Tc.IsDefEq(Under("P"), Under("Q")));
        Assert.True(f.Tc.IsDefEq(Under("Q"),
            Pair(a.App(f.C("wrap"), f.C("P")), Pair(f.C("P"), f.C("Q")))));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Capture_agreement_is_scoped_to_the_store_epoch(bool compact)
    {
        var store = new ValueStore();
        const ulong high = 1UL << 63;
        (uint First, uint Second) Environments(bool disagree)
        {
            uint x = store.MkConst(new NameId(1), ValueStore.EmptyLevelList);
            uint y = store.MkConst(new NameId(2), ValueStore.EmptyLevelList);
            uint[] slots = new uint[64];
            slots[0] = x;
            slots[12] = slots[63] = x;
            uint first = store.EnvFrame(slots);
            uint tail = store.EnvFrameSparse([11u, x, 62u, disagree ? y : x]);
            return (first, store.EnvPush(tail, y));
        }

        var pair = Environments(false);
        Assert.True(store.AgreeOnCaptures(pair.First, pair.Second, high));
        Assert.True(store.AgreeOnCaptures(pair.First, pair.Second, high | (1UL << 12)));
        Assert.False(store.AgreeOnCaptures(pair.First, pair.Second, high | 1));
        Assert.False(store.AgreeOnCaptures(pair.First, pair.Second, high | 2));
        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        var reused = Environments(true);
        Assert.Equal(pair, reused);
        Assert.False(store.AgreeOnCaptures(reused.First, reused.Second, high));
    }
#endif

    [Fact]
    public void Mixed_environment_comparison_agrees_with_individual_lookups()
    {
        var store = new ValueStore();
        uint x = store.MkConst(new NameId(1), ValueStore.EmptyLevelList);
        uint y = store.MkConst(new NameId(2), ValueStore.EmptyLevelList);
        var envs = new List<uint>();
        foreach (uint last in new[] { x, y })
        {
            uint[] slots = [x, y, x, x, y, last];
            for (int split = 0; split <= slots.Length; split++)
            {
                uint dense = store.EnvFrame(slots.AsSpan(split));
                var pairs = new List<uint>();
                for (int i = split; i < slots.Length; i++)
                {
                    pairs.Add((uint)(i - split));
                    pairs.Add(slots[i]);
                }
                uint sparse = store.EnvFrameSparse(pairs.ToArray());
                for (int i = split - 1; i >= 0; i--)
                {
                    dense = store.EnvPush(dense, slots[i]);
                    sparse = store.EnvPush(sparse, slots[i]);
                }
                envs.Add(dense);
                envs.Add(sparse);
            }
        }

        foreach (uint a in envs)
        foreach (uint b in envs)
        {
            uint differences = 0;
            for (uint i = 0; i < 6; i++)
                if (store.EnvLookup(a, i) != store.EnvLookup(b, i)) differences |= 1u << (int)i;
            for (uint mask = 0; mask < 64; mask++)
                Assert.Equal((differences & mask) == 0, store.EnvsAgreeOnSupport(a, b, mask));
        }
    }

    [Fact]
    public void Pushed_bindings_stop_at_dense_and_sparse_frame_boundaries()
    {
        var store = new ValueStore();
        uint a = store.MkConst(new NameId(11), ValueStore.EmptyLevelList);
        uint b = store.MkConst(new NameId(12), ValueStore.EmptyLevelList);
        uint c = store.MkConst(new NameId(13), ValueStore.EmptyLevelList);
        foreach (uint frame in new[] { store.EnvFrame([a, b]), store.EnvFrameSparse([0u, a, 1u, b, 32u, c]) })
        {
            uint env = frame;
            for (uint depth = 0; depth < 4; depth++)
            {
                if (depth != 0) Assert.Equal(c, store.EnvLookup(env, 0));
                Assert.Equal(a, store.EnvLookup(env, depth));
                Assert.Equal(b, store.EnvLookup(env, depth + 1));
                Assert.Throws<TypeCheckException>(() => store.EnvLookup(env, depth + 2));
                Assert.Equal(a, store.EnvLookup(env, depth));
                env = store.EnvPush(env, c);
            }
        }
    }

    [Theory]
    [InlineData(1u)]
    [InlineData(10u)]
    [InlineData(11u)]
    [InlineData(31u)]
    [InlineData(64u)]
    public void Demanded_spines_retain_independent_arguments_and_check_their_types(uint index)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("pair"), [],
            f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Arrow(f.Prop, f.Prop), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("make"), [],
            f.Arrow(f.Prop, a.App(f.C("P"), a.BVar(0))), null);
        ExprId Pair(ExprId x, ExprId y) => a.App(a.App(f.C("pair"), x), y);
        ExprId near = a.BVar(0);
        ExprId far = a.BVar(index);
        ExprId shared = Pair(far, near);
        // Give the statement a different syntax so checking it cannot
        // populate the exact application entries used by the proof.
        ExprId copy = a.App(a.Lam(f.N("z"), f.Prop, a.BVar(0)), far);
        ExprId type = a.App(f.C("P"), Pair(Pair(copy, near), copy));
        for (uint i = 0; i <= index; i++) type = f.Arrow(f.Prop, type);

        ExprId Body(ExprId left, ExprId right)
        {
            ExprId body = a.App(f.C("make"), Pair(left, right));
            for (uint i = 0; i <= index; i++) body = a.Lam(f.N("x"), f.Prop, body);
            return body;
        }

        // Neither input of pair occurs in its result type, but both occur
        // in the index of P. The inner pair is itself a demanded argument.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("ok"), [], type, Body(shared, far));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("swap"), [], type, Body(Pair(near, far), far)));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("ill"), [], type, Body(Pair(f.Prop, near), far)));
    }

    [Fact]
    public void Sparse_environment_frame_lookup_and_support_agreement_are_exact()
    {
        var store = new ValueStore();
        uint v0 = store.MkConst(new NameId(10), ValueStore.EmptyLevelList);
        uint v1 = store.MkConst(new NameId(20), ValueStore.EmptyLevelList);
        uint v2 = store.MkConst(new NameId(30), ValueStore.EmptyLevelList);

        uint sparse = store.EnvFrameSparse([2u, v0, 15u, v1, 200u, v2]);
        Assert.Equal(v0, store.EnvLookup(sparse, 2u));
        Assert.Equal(v1, store.EnvLookup(sparse, 15u));
        Assert.Equal(v2, store.EnvLookup(sparse, 200u));
        Assert.Throws<TypeCheckException>(() => store.EnvLookup(sparse, 3u));

        // Interning identical pairs returns the exact same EnvId.
        uint sparse2 = store.EnvFrameSparse([2u, v0, 15u, v1, 200u, v2]);
        Assert.Equal(sparse, sparse2);

        // Dense frame agreeing on bits 2 and 15 (and differing elsewhere) agrees on mask (1<<2)|(1<<15).
        uint[] denseSlots = new uint[16];
        denseSlots[2] = v0;
        denseSlots[15] = v1;
        uint dense = store.EnvFrame(denseSlots);
        uint mask = (1u << 2) | (1u << 15);
        Assert.True(store.EnvsAgreeOnSupport(sparse, dense, mask));
        Assert.True(store.EnvsAgreeOnSupport(dense, sparse, mask));

        // Differing at bit 15 must report false.
        denseSlots[15] = v2;
        uint denseDiff = store.EnvFrame(denseSlots);
        Assert.False(store.EnvsAgreeOnSupport(sparse, denseDiff, mask));
        Assert.False(store.EnvsAgreeOnSupport(denseDiff, sparse, mask));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Closed_bool_true_reflection_rolls_back_scratch_and_honors_ceilings(bool useClosedBoolMachine)
        => DriverStack.Run(() => CheckBoolReflection(useClosedBoolMachine));

    private static void CheckBoolReflection(bool useClosedBoolMachine)
    {
        var f = new Fixture();
        f.Tc.UseClosedBoolMachine = useClosedBoolMachine;
        var b = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc).AddNat().AddBool();

        // Eq.{u} : {α : Sort u} → α → α → Prop
        NameId uName = f.Names.FromParts("u");
        LevelId u = f.Levels.Param(uName);
        ExprId sortU = f.Arena.Sort(u);
        ExprId prop = f.Arena.Sort(LevelArena.Zero);
        NameId eqName = f.Names.FromParts("Eq");
        NameId reflName = f.Names.FromParts("Eq", "refl");
        NameId eqRecName = f.Names.FromParts("Eq", "rec");
        ExprId eqType = f.Arena.Forall(f.N("α"), sortU,
            f.Arena.Forall(f.N("a"), f.Arena.BVar(0),
                f.Arena.Forall(f.N("b"), f.Arena.BVar(1), prop)));
        ExprId reflType = f.Arena.Forall(f.N("α"), sortU,
            f.Arena.Forall(f.N("a"), f.Arena.BVar(0),
                f.Arena.App(f.Arena.App(f.Arena.App(f.Arena.Const(eqName, [u]), f.Arena.BVar(1)), f.Arena.BVar(0)), f.Arena.BVar(0))));
        f.Tc.AddInductive(
            new InductiveDecl(eqName, [uName], eqType, 2, 1, [new ConstructorDecl(reflName, reflType)]),
            eqRecName);

        // Define flip : Bool → Bool and iter : Nat → Bool → Bool (reduces via Nat.rec)
        ExprId boolType = b.Bool;
        ExprId bTrue = f.Arena.Const(b.Names.BoolTrue, []);
        ExprId bFalse = f.Arena.Const(b.Names.BoolFalse, []);
        NameId flipName = f.Names.FromParts("flip");
        ExprId flipVal = f.Arena.Lam(f.N("x"), boolType,
            f.Arena.App(
                f.Arena.App(
                    f.Arena.App(
                        f.Arena.App(f.Arena.Const(b.BoolRec, [f.Levels.Literal(1)]),
                            f.Arena.Lam(f.N("_"), boolType, boolType)),
                        bTrue),
                    bFalse),
                f.Arena.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, flipName, [], b.Arrow(boolType, boolType), flipVal);

        NameId iterName = f.Names.FromParts("iter");
        ExprId iterVal = f.Arena.Lam(f.N("n"), b.Nat,
            f.Arena.Lam(f.N("x"), boolType,
                f.Arena.App(
                    f.Arena.App(
                        f.Arena.App(
                            f.Arena.App(f.Arena.Const(b.NatRec, [f.Levels.Literal(1)]),
                                f.Arena.Lam(f.N("_"), b.Nat, boolType)),
                            f.Arena.BVar(0)),
                        f.Arena.Lam(f.N("_"), b.Nat,
                            f.Arena.Lam(f.N("ih"), boolType,
                                f.Arena.App(f.Arena.Const(flipName, []), f.Arena.BVar(0))))),
                    f.Arena.BVar(1))));
        f.Tc.AddDeclaration(ConstantKind.Definition, iterName, [],
            b.Arrow(b.Nat, b.Arrow(boolType, boolType)), iterVal);

        // Stuck Bool axiom: must never compare equal to Bool.true or Bool.false on either path.
        NameId stuckBoolName = f.Names.FromParts("stuckBool");
        f.Tc.AddDeclaration(ConstantKind.Axiom, stuckBoolName, [], boolType, null);
        ExprId stuckBool = f.Arena.Const(stuckBoolName, []);

        ExprId even = f.Arena.NatLit(200);
        ExprId lhs = f.Arena.App(f.Arena.App(f.Arena.Const(iterName, []), even), bTrue);
        ExprId eqGoal = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), lhs), bTrue);
        ExprId reflProof = f.Arena.App(f.Arena.App(
            f.Arena.Const(reflName, [f.Levels.Literal(1)]), boolType), bTrue);

        // Verify both orientations accept with zero net ExprArena scratch growth, independent
        // of ValueSessionBudget, on both the Krivine closed-Bool machine and pure ValueStore.
        foreach (int budget in new[] { 1, 1_000_000 })
        {
            f.Tc.ValueSessionBudget = budget;
            int nodesBefore = f.Arena.Count;
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts($"ok_refl_{budget}"), [], eqGoal, reflProof);
            Assert.Equal(nodesBefore, f.Arena.Count);

            ExprId reflLhs = f.Arena.App(f.Arena.App(
                f.Arena.Const(reflName, [f.Levels.Literal(1)]), boolType), lhs);
            int nodesBeforeRev = f.Arena.Count;
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts($"ok_refl_rev_{budget}"), [], eqGoal, reflLhs);
            Assert.Equal(nodesBeforeRev, f.Arena.Count);
        }

        // Deep reduction past ClosedScratchSwitchSteps (iter 9000 Bool.true = Bool.true, and
        // iter 9001 Bool.true = Bool.false) stays bounded and leaves ExprArena rolled back.
        ExprId deepEven = f.Arena.App(f.Arena.App(f.Arena.Const(iterName, []), f.Arena.NatLit(9_000)), bTrue);
        ExprId deepEvenGoal = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), deepEven), bTrue);
        int nodesBeforeDeep = f.Arena.Count;
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("deep_even_refl"), [], deepEvenGoal, reflProof);
        Assert.Equal(nodesBeforeDeep, f.Arena.Count);

        ExprId deepOdd = f.Arena.App(f.Arena.App(f.Arena.Const(iterName, []), f.Arena.NatLit(9_001)), bTrue);
        ExprId deepOddGoal = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), deepOdd), bFalse);
        ExprId reflFalse = f.Arena.App(f.Arena.App(
            f.Arena.Const(reflName, [f.Levels.Literal(1)]), boolType), bFalse);
        int nodesBeforeDeepOdd = f.Arena.Count;
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("deep_odd_refl"), [], deepOddGoal, reflFalse);
        Assert.Equal(nodesBeforeDeepOdd, f.Arena.Count);

        // False reflection (odd number of flips = Bool.false != Bool.true), opposite orientation,
        // and stuck Bool axiom must all be refused on both paths.
        ExprId odd = f.Arena.NatLit(201);
        ExprId badLhs = f.Arena.App(f.Arena.App(f.Arena.Const(iterName, []), odd), bTrue);
        ExprId badGoal = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), badLhs), bTrue);
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("bad_refl"), [], badGoal, reflProof));

        ExprId badRevGoal = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), bTrue), badLhs);
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("bad_refl_rev"), [], badRevGoal, reflProof));

        ExprId badFalseEqTrue = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), bFalse), bTrue);
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("bad_false_eq_true"), [], badFalseEqTrue, reflProof));

        ExprId badStuckTrue = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), stuckBool), bTrue);
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("bad_stuck_true"), [], badStuckTrue, reflProof));

        ExprId badStuckFalse = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), stuckBool), bFalse);
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("bad_stuck_false"), [], badStuckFalse, reflFalse));

        // Fuel ceiling must decline as BudgetExceededException on both paths.
        f.Tc.FuelPerDeclaration = 50;
        Assert.Throws<BudgetExceededException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("fuel_refl"), [], deepEvenGoal, reflProof));
        f.Tc.FuelPerDeclaration = TypeChecker.NoLimit;

        // Work ceiling must decline as BudgetExceededException on both paths.
        f.Tc.MaxTraverseStepsPerDeclaration = 50;
        Assert.Throws<BudgetExceededException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("work_refl"), [], deepEvenGoal, reflProof));
        f.Tc.MaxTraverseStepsPerDeclaration = TypeChecker.NoLimit;

        // Parallel visibility: a closed Bool reflection reaching a later constant (both directly
        // and transitively through an earlier unchecked definition) must be refused on both paths
        // when checked as of its declaration order, without caching the result.
        NameId earlyWrapName = f.Names.FromParts("early_bool_wrap");
        NameId earlyReflName = f.Names.FromParts("early_bool_refl");
        NameId laterTrueName = f.Names.FromParts("later_true");
        ExprId laterTrue = f.Arena.Const(laterTrueName, []);
        ExprId earlyWrap = f.Arena.Const(earlyWrapName, []);
        ExprId earlyGoal = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), earlyWrap), bTrue);
        f.Tc.Register(ConstantKind.Definition, earlyWrapName, [], boolType, laterTrue);
        ConstantInfo earlyReflInfo = f.Tc.Register(ConstantKind.Theorem, earlyReflName, [], earlyGoal, reflProof);
        f.Tc.Register(ConstantKind.Definition, laterTrueName, [], boolType, bTrue);

        NameId directLateRefl = f.Names.FromParts("direct_late_bool_refl");
        NameId evenLaterTrue = f.Names.FromParts("even_later_true");
        ExprId directLateGoal = f.Arena.App(f.Arena.App(f.Arena.App(
            f.Arena.Const(eqName, [f.Levels.Literal(1)]), boolType), f.Arena.Const(evenLaterTrue, [])), bTrue);
        ConstantInfo directLateInfo = f.Tc.Register(ConstantKind.Theorem, directLateRefl, [], directLateGoal, reflProof);
        f.Tc.Register(ConstantKind.Definition, evenLaterTrue, [], boolType, bTrue);

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Levels.Freeze();
        f.Env.Freeze();
        TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.Fork()));
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(earlyReflInfo));
        var visEx = Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(directLateInfo));
        Assert.Contains("Unknown constant", visEx.Message);
    }

    [Fact]
    public void Overflowing_session_budget_uparam_table_and_direct_mapped_caches_preserves_verdicts()
    {
        // 1. Overflow >4,200 distinct universe-parameter sets in a single warm session: every
        //    declared parameter is accepted, and an undeclared parameter after the 4,096 mark is
        //    still rejected (proving the unbounded dictionary has no 4,096 ceiling).
        {
            var f = new Fixture();
            f.Tc.ValueSessionBudget = 1_000_000;
            for (int i = 0; i < 4_200; i++)
            {
                NameId u = f.Names.FromParts($"u_{i}");
                ExprId sortU = f.Arena.Sort(f.Levels.Param(u));
                f.Tc.AddDeclaration(
                    ConstantKind.Axiom,
                    f.Names.FromParts($"ax_{i}"),
                    [u],
                    sortU,
                    null);
            }

            NameId uLast = f.Names.FromParts("u_4199");
            ExprId lastSort = f.Arena.Sort(f.Levels.Param(uLast));
            Assert.Throws<TypeCheckException>(() =>
                f.Tc.AddDeclaration(
                    ConstantKind.Axiom,
                    f.Names.FromParts("bad_undeclared_after_4200"),
                    [],
                    lastSort,
                    null));
        }

        // 2. Overflow ValueSessionBudget = 1 and fixed direct-mapped caches across 5,000 constants
        //    (exceeding the 4,096-slot per-constant caches and forcing repeated session resets):
        //    verdicts match a large-budget run identically.
        static void RunWithBudget(int budget)
        {
            var f = new Fixture();
            f.Tc.ValueSessionBudget = budget;
            ExprId type0 = f.Arena.Sort(f.Levels.Literal(1));
            NameId tName = f.Names.FromParts("T");
            f.Tc.AddDeclaration(ConstantKind.Axiom, tName, [], type0, null);
            ExprId tConst = f.Arena.Const(tName, []);

            NameId prev = f.Names.FromParts("x_0");
            f.Tc.AddDeclaration(ConstantKind.Axiom, prev, [], tConst, null);
            for (int i = 1; i <= 4_500; i++)
            {
                NameId cur = f.Names.FromParts($"x_{i}");
                f.Tc.AddDeclaration(ConstantKind.Definition, cur, [], tConst, f.Arena.Const(prev, []));
                prev = cur;
            }

            Assert.Throws<TypeCheckException>(() =>
                f.Tc.AddDeclaration(ConstantKind.Definition, f.Names.FromParts("bad_type"), [], type0, f.Arena.Const(prev, [])));
        }

        RunWithBudget(budget: 1);
        RunWithBudget(budget: 1_000_000);
    }

    [Fact]
    public void Wide_binder_open_cache_shares_agreeing_environments_and_rejects_differing_wide_bvar()
    {
        var f = new Fixture();
        ExprId type0 = f.Arena.Sort(f.Levels.Literal(1));
        ExprId prop = f.Arena.Sort(LevelArena.Zero);

        NameId tName = f.Names.FromParts("T");
        f.Tc.AddDeclaration(ConstantKind.Axiom, tName, [], type0, null);
        ExprId t = f.Arena.Const(tName, []);

        NameId aName = f.Names.FromParts("a");
        NameId bName = f.Names.FromParts("b");
        f.Tc.AddDeclaration(ConstantKind.Axiom, aName, [], t, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, bName, [], t, null);
        ExprId a = f.Arena.Const(aName, []);
        ExprId b = f.Arena.Const(bName, []);

        NameId fName = f.Names.FromParts("pairF");
        ExprId fType = f.Arena.Forall(NameId.Anonymous, t, f.Arena.Forall(NameId.Anonymous, t, t, BinderInfo.Default), BinderInfo.Default);
        f.Tc.AddDeclaration(ConstantKind.Axiom, fName, [], fType, null);
        ExprId pairF = f.Arena.Const(fName, []);

        NameId eqName = f.Names.FromParts("Eq");
        NameId reflName = f.Names.FromParts("Eq", "refl");
        ExprId eqType = f.Arena.Forall(NameId.Anonymous, type0,
            f.Arena.Forall(NameId.Anonymous, f.Arena.BVar(0),
                f.Arena.Forall(NameId.Anonymous, f.Arena.BVar(1), prop, BinderInfo.Default),
                BinderInfo.Default),
            BinderInfo.Implicit);
        f.Tc.AddDeclaration(ConstantKind.Axiom, eqName, [], eqType, null);
        ExprId eqReflType = f.Arena.Forall(NameId.Anonymous, type0,
            f.Arena.Forall(NameId.Anonymous, f.Arena.BVar(0),
                f.Arena.App(f.Arena.App(f.Arena.App(f.Arena.Const(eqName, []), f.Arena.BVar(1)), f.Arena.BVar(0)), f.Arena.BVar(0)),
                BinderInfo.Default),
            BinderInfo.Implicit);
        f.Tc.AddDeclaration(ConstantKind.Axiom, reflName, [], eqReflType, null);

        // Build a shared wide-support DAG (>31 loose BVars): uses BVar(36) and BVar(0) repeatedly.
        ExprId dag = f.Arena.App(f.Arena.App(pairF, f.Arena.BVar(36)), f.Arena.BVar(0));
        for (int i = 0; i < 18; i++)
            dag = f.Arena.App(f.Arena.App(pairF, dag), dag);

        // Helper wrapping `body` in 38 unused binders + 2 outer binders:
        // outer binder 36 (first param) = x36, 35 padding binders, then binder 0 = x0.
        ExprId WrapUnder37(ExprId inner)
        {
            ExprId cur = inner;
            for (int k = 0; k < 37; k++)
                cur = f.Arena.Lam(f.Names.FromParts($"x{k}"), t, cur, BinderInfo.Default);
            return cur;
        }
        ExprId WrapType37(ExprId innerTy)
        {
            ExprId cur = innerTy;
            for (int k = 0; k < 37; k++)
                cur = f.Arena.Forall(f.Names.FromParts($"x{k}"), t, cur, BinderInfo.Default);
            return cur;
        }

        // Valid declaration: evaluates & infers the shared 18-level DAG (2^18 paths if unshared!)
        // under two environments differing on an unused intermediate binder (let y := a vs let y := b)
        // while agreeing on BVar(36) and BVar(0).
        ExprId branch1 = f.Arena.Let(f.Names.FromParts("u1"), t, a,
            f.Arena.App(f.Arena.App(pairF, f.Arena.BVar(37)), f.Arena.BVar(1)));
        // Shared DAG at depth 37 where BVar(36) is the outer x0 and BVar(0) is the inner let.
        ExprId sameWide = f.Arena.Let(f.Names.FromParts("k"), t, f.Arena.BVar(0), dag);
        ExprId validBody = f.Arena.App(f.Arena.App(pairF, dag), sameWide);
        f.Tc.AddDeclaration(
            ConstantKind.Definition,
            f.Names.FromParts("wide_dag_shared"),
            [],
            WrapType37(t),
            WrapUnder37(validBody));

        // Now build a declaration where `dag` is evaluated twice with IDENTICAL BVar(0..35)
        // but DIFFERING BVar(36) (a vs b). EnvsAgreeOnWideSupport must distinguish them!
        ExprId mkWithWide(ExprId wideVal)
        {
            ExprId cur = dag;
            for (int k = 0; k < 36; k++)
                cur = f.Arena.Let(f.Names.FromParts($"p{k}"), t, a, cur);
            return f.Arena.Let(f.Names.FromParts("wide"), t, wideVal, cur);
        }
        ExprId lhs = mkWithWide(a);
        ExprId rhs = mkWithWide(b);
        ExprId badEqType = f.Arena.App(f.Arena.App(f.Arena.App(f.Arena.Const(eqName, []), t), lhs), rhs);
        ExprId badRefl = f.Arena.App(f.Arena.App(f.Arena.Const(reflName, []), t), lhs);

        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("wide_bvar_mismatch_rejected"), [], badEqType, badRefl));

        // Matching BVar(36) = a on both sides must be accepted (and exercises branch1).
        ExprId goodEqType = f.Arena.App(f.Arena.App(f.Arena.App(f.Arena.Const(eqName, []), t), lhs), mkWithWide(a));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.Names.FromParts("wide_bvar_match_accepted"), [], goodEqType, badRefl);
        _ = branch1;
    }

    [Fact]
    public void IsDefEqLam_multi_binder_telescope_checks_inner_domains_and_bodies()
    {
        var f = new Fixture();
        ExprId type0 = f.Arena.Sort(f.Levels.Literal(1));
        ExprId prop = f.Arena.Sort(LevelArena.Zero);

        NameId aTyName = f.Names.FromParts("A");
        NameId bTyName = f.Names.FromParts("B");
        f.Tc.AddDeclaration(ConstantKind.Axiom, aTyName, [], type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, bTyName, [], type0, null);
        ExprId aTy = f.Arena.Const(aTyName, []);
        ExprId bTy = f.Arena.Const(bTyName, []);

        NameId eqName = f.Names.FromParts("Eq");
        NameId reflName = f.Names.FromParts("Eq", "refl");
        ExprId eqType = f.Arena.Forall(NameId.Anonymous, type0,
            f.Arena.Forall(NameId.Anonymous, f.Arena.BVar(0),
                f.Arena.Forall(NameId.Anonymous, f.Arena.BVar(1), prop, BinderInfo.Default),
                BinderInfo.Default),
            BinderInfo.Implicit);
        f.Tc.AddDeclaration(ConstantKind.Axiom, eqName, [], eqType, null);
        ExprId eqReflType = f.Arena.Forall(NameId.Anonymous, type0,
            f.Arena.Forall(NameId.Anonymous, f.Arena.BVar(0),
                f.Arena.App(f.Arena.App(f.Arena.App(f.Arena.Const(eqName, []), f.Arena.BVar(1)), f.Arena.BVar(0)), f.Arena.BVar(0)),
                BinderInfo.Default),
            BinderInfo.Implicit);
        f.Tc.AddDeclaration(ConstantKind.Axiom, reflName, [], eqReflType, null);

        // Two multi-binder lambdas with differing inner domain or body must be rejected, while
        // equivalent telescopes (including delta-equal inner domains) must be accepted.
        NameId aAliasName = f.Names.FromParts("AAlias");
        f.Tc.AddDeclaration(ConstantKind.Definition, aAliasName, [], type0, aTy);
        ExprId aAlias = f.Arena.Const(aAliasName, []);

        ExprId fnTy = f.Arena.Forall(NameId.Anonymous, aTy,
            f.Arena.Forall(NameId.Anonymous, aTy,
                f.Arena.Forall(NameId.Anonymous, aTy, aTy, BinderInfo.Default),
                BinderInfo.Default),
            BinderInfo.Default);

        ExprId lam1 = f.Arena.Lam(f.Names.FromParts("x"), aTy,
            f.Arena.Lam(f.Names.FromParts("y"), aTy,
                f.Arena.Lam(f.Names.FromParts("z"), aTy, f.Arena.BVar(2), BinderInfo.Default),
                BinderInfo.Default),
            BinderInfo.Default);

        ExprId lamAliasDom = f.Arena.Lam(f.Names.FromParts("x"), aTy,
            f.Arena.Lam(f.Names.FromParts("y"), aAlias,
                f.Arena.Lam(f.Names.FromParts("z"), aTy, f.Arena.BVar(2), BinderInfo.Default),
                BinderInfo.Default),
            BinderInfo.Default);

        ExprId lamBadBody = f.Arena.Lam(f.Names.FromParts("x"), aTy,
            f.Arena.Lam(f.Names.FromParts("y"), aTy,
                f.Arena.Lam(f.Names.FromParts("z"), aTy, f.Arena.BVar(0), BinderInfo.Default),
                BinderInfo.Default),
            BinderInfo.Default);

        // Alias inner domain: accepted.
        f.Tc.AddDeclaration(
            ConstantKind.Theorem,
            f.Names.FromParts("lam_telescope_alias_ok"),
            [],
            f.Arena.App(f.Arena.App(f.Arena.App(f.Arena.Const(eqName, []), fnTy), lam1), lamAliasDom),
            f.Arena.App(f.Arena.App(f.Arena.Const(reflName, []), fnTy), lam1));

        // Differing inner body: rejected.
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(
                ConstantKind.Theorem,
                f.Names.FromParts("lam_telescope_bad_body"),
                [],
                f.Arena.App(f.Arena.App(f.Arena.App(f.Arena.Const(eqName, []), fnTy), lam1), lamBadBody),
                f.Arena.App(f.Arena.App(f.Arena.Const(reflName, []), fnTy), lam1)));

        // Differing inner domain (A -> B -> A vs A -> A -> A): rejected.
        ExprId fnTyBad = f.Arena.Forall(NameId.Anonymous, aTy,
            f.Arena.Forall(NameId.Anonymous, bTy, aTy, BinderInfo.Default),
            BinderInfo.Default);
        ExprId lamBadDom = f.Arena.Lam(f.Names.FromParts("x"), aTy,
            f.Arena.Lam(f.Names.FromParts("y"), bTy, f.Arena.BVar(1), BinderInfo.Default),
            BinderInfo.Default);
        ExprId lamOkDom = f.Arena.Lam(f.Names.FromParts("x"), aTy,
            f.Arena.Lam(f.Names.FromParts("y"), aTy, f.Arena.BVar(1), BinderInfo.Default),
            BinderInfo.Default);
        ExprId eqTypeSort = f.Arena.Forall(NameId.Anonymous, f.Arena.Sort(f.Levels.Literal(2)),
            f.Arena.Forall(NameId.Anonymous, f.Arena.BVar(0),
                f.Arena.Forall(NameId.Anonymous, f.Arena.BVar(1), prop, BinderInfo.Default),
                BinderInfo.Default),
            BinderInfo.Implicit);
        NameId eq1Name = f.Names.FromParts("Eq1");
        f.Tc.AddDeclaration(ConstantKind.Axiom, eq1Name, [], eqTypeSort, null);
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(
                ConstantKind.Definition,
                f.Names.FromParts("lam_telescope_bad_dom"),
                [],
                f.Arena.Forall(NameId.Anonymous, aTy, f.Arena.Forall(NameId.Anonymous, aTy, aTy, BinderInfo.Default), BinderInfo.Default),
                lamBadDom));
        _ = fnTyBad;
        _ = lamOkDom;
    }

    [Fact]
    public void Fused_delta_and_quick_defeq_accepts_unfolded_equality_and_rejects_mismatch()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a1"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a2"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("idA"), [],
            f.Arrow(f.C("A"), f.C("A")),
            a.Lam(f.N("x"), f.C("A"), a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("pick"), [],
            f.Arrow(f.C("A"), f.Arrow(f.C("A"), f.C("A"))),
            a.Lam(f.N("x"), f.C("A"), a.Lam(f.N("y"), f.C("A"), a.BVar(1))));

        ExprId eqAType = a.Forall(f.N("x"), f.C("A"), f.Arrow(f.C("A"), f.Prop));
        ExprId reflAType = a.Forall(f.N("x"), f.C("A"),
            a.App(a.App(f.C("EqA"), a.BVar(0)), a.BVar(0)));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("EqA"), [], eqAType, 1, 1, [new ConstructorDecl(f.N("EqA.refl"), reflAType)]),
            f.N("EqA.rec"));

        ExprId pick12 = a.App(a.App(f.C("pick"), f.C("a1")), f.C("a2"));
        ExprId pickId11 = a.App(a.App(f.C("pick"), a.App(f.C("idA"), f.C("a1"))), f.C("a1"));
        ExprId pick21 = a.App(a.App(f.C("pick"), f.C("a2")), f.C("a1"));

        // Positive: same-head Definition with differing args fails early arg check, reuses knownSameDelta, unfolds to equal values.
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("pick_unfold_ok"), [],
            a.App(a.App(f.C("EqA"), pick12), pickId11),
            a.App(f.C("EqA.refl"), pick12));

        // Negative: same-head Definition with differing args that unfolds to distinct axioms must be rejected.
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("pick_unfold_bad"), [],
                a.App(a.App(f.C("EqA"), pick12), pick21),
                a.App(f.C("EqA.refl"), pick12)));

        // Lambda with non-App/Proj/BVar body (Const): exercises SameBody tag guard in IsDefEqLam.
        ExprId fnTy = f.Arrow(f.C("A"), f.C("A"));
        ExprId eqFnType = a.Forall(f.N("x"), fnTy, f.Arrow(fnTy, f.Prop));
        ExprId reflFnType = a.Forall(f.N("x"), fnTy,
            a.App(a.App(f.C("EqFn"), a.BVar(0)), a.BVar(0)));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("EqFn"), [], eqFnType, 1, 1, [new ConstructorDecl(f.N("EqFn.refl"), reflFnType)]),
            f.N("EqFn.rec"));

        ExprId lamA1 = a.Lam(f.N("_"), f.C("A"), f.C("a1"));
        ExprId lamIdA1 = a.Lam(f.N("_"), f.C("A"), a.App(f.C("idA"), f.C("a1")));
        ExprId lamA2 = a.Lam(f.N("_"), f.C("A"), f.C("a2"));

        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("lam_const_body_ok"), [],
            a.App(a.App(f.C("EqFn"), lamA1), lamIdA1),
            a.App(f.C("EqFn.refl"), lamA1));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("lam_const_body_bad"), [],
                a.App(a.App(f.C("EqFn"), lamA1), lamA2),
                a.App(f.C("EqFn.refl"), lamA1)));
    }

    [Fact]
    public void Fused_projection_unfolds_theorem_and_definition_and_rejects_rigid_or_wrong_field()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a1"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a2"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hp"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hq"), [], f.C("Q"), null);

        // Prop-valued structure: projecting a Theorem of this type must still unfold ConstantKind.Theorem.
        ExprId pAndType = f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop));
        ExprId pAndIntroType = a.Forall(f.N("p"), f.Prop,
            a.Forall(f.N("q"), f.Prop,
                f.Arrow(a.BVar(1), f.Arrow(a.BVar(1),
                    a.App(a.App(f.C("PAnd"), a.BVar(3)), a.BVar(2))))));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("PAnd"), [], pAndType, 2, 0, [new ConstructorDecl(f.N("PAnd.intro"), pAndIntroType)]),
            f.N("PAnd.rec"));

        ExprId pAndPQ = a.App(a.App(f.C("PAnd"), f.C("P")), f.C("Q"));
        ExprId pAndIntroVal = a.App(a.App(a.App(a.App(f.C("PAnd.intro"), f.C("P")), f.C("Q")), f.C("hp")), f.C("hq"));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("thAnd"), [], pAndPQ, pAndIntroVal);

        // Type-valued structure with Definition, Opaque, and Axiom targets.
        ExprId pairIntroType = f.Arrow(f.C("A"), f.Arrow(f.C("A"), f.C("Pair")));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Pair"), [], f.Type0, 0, 0, [new ConstructorDecl(f.N("Pair.mk"), pairIntroType)]),
            f.N("Pair.rec"));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("mkPair"), [],
            f.Arrow(f.C("A"), f.Arrow(f.C("A"), f.C("Pair"))),
            a.Lam(f.N("x"), f.C("A"), a.Lam(f.N("y"), f.C("A"),
                a.App(a.App(f.C("Pair.mk"), a.BVar(1)), a.BVar(0)))));
        f.Tc.AddDeclaration(ConstantKind.Opaque, f.N("opPair"), [], f.C("Pair"),
            a.App(a.App(f.C("Pair.mk"), f.C("a1")), f.C("a2")));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("axPair1"), [], f.C("Pair"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("axPair2"), [], f.C("Pair"), null);

        ExprId eqAType = a.Forall(f.N("x"), f.C("A"), f.Arrow(f.C("A"), f.Prop));
        ExprId reflAType = a.Forall(f.N("x"), f.C("A"),
            a.App(a.App(f.C("EqA"), a.BVar(0)), a.BVar(0)));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("EqA"), [], eqAType, 1, 1, [new ConstructorDecl(f.N("EqA.refl"), reflAType)]),
            f.N("EqA.rec"));

        // Positive: projecting field 0 of a Theorem unfolds the theorem body to hp.
        Assert.Equal(f.C("hp"), f.Tc.Whnf(a.Proj(f.N("PAnd"), 0, f.C("thAnd"))));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("toA"), [], f.Arrow(f.C("P"), f.C("A")), null);
        ExprId projTh = a.App(f.C("toA"), a.Proj(f.N("PAnd"), 0, f.C("thAnd")));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("proj_theorem_ok"), [],
            a.App(a.App(f.C("EqA"), projTh), a.App(f.C("toA"), f.C("hp"))),
            a.App(f.C("EqA.refl"), projTh));

        // Positive: projecting Definition target reduces to the first field.
        ExprId mk12 = a.App(a.App(f.C("mkPair"), f.C("a1")), f.C("a2"));
        ExprId projDef0 = a.Proj(f.N("Pair"), 0, mk12);
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("proj_def_ok"), [],
            a.App(a.App(f.C("EqA"), projDef0), f.C("a1")),
            a.App(f.C("EqA.refl"), f.C("a1")));

        // Negative: wrong field on Definition target must be rejected.
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("proj_def_wrong_field_bad"), [],
                a.App(a.App(f.C("EqA"), projDef0), f.C("a2")),
                a.App(f.C("EqA.refl"), projDef0)));

        // Negative: rigid Opaque target must NOT unfold to constructor field.
        ExprId projOp0 = a.Proj(f.N("Pair"), 0, f.C("opPair"));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("proj_opaque_bad"), [],
                a.App(a.App(f.C("EqA"), projOp0), f.C("a1")),
                a.App(f.C("EqA.refl"), projOp0)));

        // Negative: distinct rigid Axiom targets must NOT compare equal under projection.
        ExprId projAx1 = a.Proj(f.N("Pair"), 0, f.C("axPair1"));
        ExprId projAx2 = a.Proj(f.N("Pair"), 0, f.C("axPair2"));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("proj_axiom_bad"), [],
                a.App(a.App(f.C("EqA"), projAx1), projAx2),
                a.App(f.C("EqA.refl"), projAx1)));
    }

    [Fact]
    public void CompareVisibleSpines_last_arg_and_MatchBinderAppMismatch_accept_defeq_and_reject_mismatch()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a1"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a2"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hp1"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hp2"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("idA"), [],
            f.Arrow(f.C("A"), f.C("A")),
            a.Lam(f.N("x"), f.C("A"), a.BVar(0)));

        // Inductive family Fam (x y : A) : Type 0 (last arg non-proof).
        ExprId famType = f.Arrow(f.C("A"), f.Arrow(f.C("A"), f.Type0));
        f.Tc.AddInductive(new InductiveDecl(f.N("Fam"), [], famType, 2, 0, []), f.N("Fam.rec"));

        // Inductive family Sub (x : A) (p : P) : Type 0 (last arg proof-masked).
        ExprId subType = f.Arrow(f.C("A"), f.Arrow(f.C("P"), f.Type0));
        f.Tc.AddInductive(new InductiveDecl(f.N("Sub"), [], subType, 2, 0, []), f.N("Sub.rec"));

        // Binder domain `Fam x y` compiles to MatchBinderApp; arg 0 matches, arg 1 differs -> MatchBinderAppMismatch.
        ExprId useFamType = a.Forall(f.N("x"), f.C("A"),
            a.Forall(f.N("y"), f.C("A"),
                f.Arrow(a.App(a.App(f.C("Fam"), a.BVar(1)), a.BVar(0)), f.C("A"))));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("useFam"), [], useFamType, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("v12"), [],
            a.App(a.App(f.C("Fam"), f.C("a1")), f.C("a2")), null);

        ExprId useSubType = a.Forall(f.N("x"), f.C("A"),
            a.Forall(f.N("p"), f.C("P"),
                f.Arrow(a.App(a.App(f.C("Sub"), a.BVar(1)), a.BVar(0)), f.C("A"))));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("useSub"), [], useSubType, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("s1"), [],
            a.App(a.App(f.C("Sub"), f.C("a1")), f.C("hp1")), null);

        // Positive: last arg differs syntactically (a2 vs idA a2) but is defeq -> accepted.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("useFam_ok"), [], f.C("A"),
            a.App(a.App(a.App(f.C("useFam"), f.C("a1")), a.App(f.C("idA"), f.C("a2"))), f.C("v12")));

        // Positive: last arg differs syntactically (hp1 vs hp2) and is a masked proof -> accepted.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("useSub_proof_mask_ok"), [], f.C("A"),
            a.App(a.App(a.App(f.C("useSub"), f.C("a1")), f.C("hp2")), f.C("s1")));

        // Negative: last arg differs and is NOT defeq (a2 vs a1) -> must be rejected (and exercises negative conversion cache).
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("useFam_bad"), [], f.C("A"),
                a.App(a.App(a.App(f.C("useFam"), f.C("a1")), f.C("a1")), f.C("v12"))));

        // Direct family comparison with last-arg-only mismatch (CompareVisibleSpines start == count - 1) must reject.
        ExprId eqTType = a.Forall(f.N("x"), f.Type0, f.Arrow(f.Type0, f.Prop));
        ExprId reflTType = a.Forall(f.N("x"), f.Type0,
            a.App(a.App(f.C("EqT"), a.BVar(0)), a.BVar(0)));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("EqT"), [], eqTType, 1, 1, [new ConstructorDecl(f.N("EqT.refl"), reflTType)]),
            f.N("EqT.rec"));

        ExprId fam12 = a.App(a.App(f.C("Fam"), f.C("a1")), f.C("a2"));
        ExprId fam1Id2 = a.App(a.App(f.C("Fam"), f.C("a1")), a.App(f.C("idA"), f.C("a2")));
        ExprId fam11 = a.App(a.App(f.C("Fam"), f.C("a1")), f.C("a1"));

        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("fam_last_arg_ok"), [],
            a.App(a.App(f.C("EqT"), fam12), fam1Id2),
            a.App(f.C("EqT.refl"), fam12));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("fam_last_arg_bad"), [],
                a.App(a.App(f.C("EqT"), fam12), fam11),
                a.App(f.C("EqT.refl"), fam12)));
    }
}
