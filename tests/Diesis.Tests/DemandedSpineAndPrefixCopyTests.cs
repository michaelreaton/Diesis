// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Covers demanded spine materialization under an empty level substitution, bounded slice
/// copying of closed application prefixes, environment binding copy guards, and environment
/// lookup sync/sparse slow paths.
/// </summary>
public sealed class DemandedSpineAndPrefixCopyTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId Prop { get; }
        public ExprId Type0 { get; }

        public World()
        {
            A = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, A) { UseValueChecker = true, MotiveUniverse = N("u_m") };
            Prop = A.Sort(LevelArena.Zero);
            Type0 = A.Sort(Levels.Literal(1));
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId[] Ns(string words) => [.. words.Split(' ', StringSplitOptions.RemoveEmptyEntries).Select(N)];
        public LevelId L(string s) => Levels.Param(N(s));
        public ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        public ExprId V(uint i) => A.BVar(i);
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

        public void Theorem(string name, ExprId type, ExprId value, string parameters = "")
            => Tc.AddDeclaration(ConstantKind.Theorem, N(name), Ns(parameters), type, value);
    }

    // Every word of a known prefix is the type of a later argument. Other prefixes of the same
    // length come between, so a word that is not written holds the type of another one.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Every_word_of_a_known_prefix_is_read_again(int length)
    {
        const int Types = 6, Rounds = 4;
        var w = new World();
        ExprId[] types = [.. Enumerable.Range(0, Types).Select(i => w.Axiom("T" + i, w.Type0))];
        ExprId round = w.Axiom("Round", w.Type0);
        ExprId both = w.Axiom("both", w.Pi(w.Prop, w.Pi(w.Prop, w.Prop)));

        // g : (A1 ... An : Type) -> A1 -> ... -> An -> Round -> Prop
        ExprId type = w.Pi(round, w.Prop);
        for (int i = 0; i < length; i++) type = w.Pi(w.V((uint)length - 1), type);
        for (int i = 0; i < length; i++) type = w.Pi(w.Type0, type);
        ExprId g = w.Axiom("g", type);

        ExprId Use(int first, int turn, int wrong = -1)
        {
            ExprId use = g;
            for (int i = 0; i < length; i++) use = w.App(use, types[(first + i) % Types]);
            for (int i = 0; i < length; i++)
                use = w.App(use, w.V((uint)(Rounds + Types - 1 - (first + i + (i == wrong ? Types - 1 : 0)) % Types)));
            return w.App(use, w.V((uint)(Rounds - 1 - turn)));
        }

        void Check(string name, ExprId last)
        {
            ExprId body = last;
            for (int turn = Rounds - 2; turn >= 0; turn--)
                for (int first = Types - 1; first >= 0; first--)
                    body = w.App(both, Use(first, turn), body);
            ExprId full = w.Prop;
            for (int i = 0; i < Rounds; i++) (full, body) = (w.Pi(round, full), w.Lam(round, body));
            for (int i = Types - 1; i >= 0; i--) (full, body) = (w.Pi(types[i], full), w.Lam(types[i], body));
            w.Define(name, full, body);
        }

        for (int first = 0; first < Types; first++)
        {
            Check("good" + first, Use(first, Rounds - 1));
            for (int wrong = 0; wrong < length; wrong++)
                Assert.Throws<TypeCheckException>(() => Check($"bad{first}_{wrong}", Use(first, Rounds - 1, wrong)));
        }
    }

    [Fact]
    public void Demanded_spine_materialization_handles_mono_poly_partial_exact_and_extra_args()
    {
        var w = new World();
        ExprId t = w.Axiom("T", w.Type0);
        ExprId u = w.Axiom("U", w.Type0);
        ExprId a = w.Axiom("a", t);
        ExprId b = w.Axiom("b", u);

        // Dependent consumer P : T -> Type 0, and EqT : (x y : T) -> Prop with refl : (x : T) -> EqT x x.
        ExprId dep = w.Axiom("Dep", w.Pi(t, w.Type0));
        ExprId eqT = w.Axiom("EqT", w.Pi(t, w.Pi(t, w.Prop)));
        ExprId reflT = w.Axiom("reflT", w.Pi(t, w.App(eqT, w.V(0), w.V(0))));

        // Monomorphic non-unfolding head returning T -> T, applied partially, exactly, and with extra arg.
        ExprId fMono = w.Axiom("fMono", w.Pi(t, w.Pi(u, w.Pi(t, t))));
        ExprId useFn = w.Axiom("useFn", w.Pi(w.Pi(t, t), w.Type0));
        ExprId mkDep = w.Axiom("mkDep", w.Pi(t, w.App(dep, w.V(0))));

        // Polymorphic non-unfolding head returning Sort u -> a -> a.
        LevelId lu = w.L("u");
        ExprId su = w.A.Sort(lu);
        w.Axiom("fPoly", w.Pi(su, w.Pi(w.V(0), w.Pi(w.V(1), w.V(2)))), "u");

        // Extra-arg head: g : (x : T) -> (T -> T), applied to two T arguments.
        ExprId gHead = w.Axiom("gHead", w.Pi(t, w.Pi(t, t)));

        // Inside a lambda so every sub-application is open (exercising MaterializeMode + MaterializeDemandedSpineEmpty).
        ExprId partialCall = w.App(fMono, w.V(0), b);
        ExprId exactCall = w.App(fMono, w.V(0), b, a);
        ExprId polyCall = w.App(w.C("fPoly", w.Levels.Literal(1)), t, w.V(0), a);
        ExprId extraCall = w.App(gHead, w.V(0), a);

        // Demanded partial application (value passed to useFn, non-dependent).
        w.Define("okPartial", w.Pi(t, w.Type0), w.Lam(t, w.App(useFn, partialCall)));

        // Demanded exact monomorphic application (value demanded by dependent mkDep and reflT).
        w.Define("okExact",
            w.Pi(t, w.App(dep, exactCall)),
            w.Lam(t, w.App(mkDep, exactCall)));
        w.Theorem("okExactRefl",
            w.Pi(t, w.App(eqT, exactCall, exactCall)),
            w.Lam(t, w.App(reflT, exactCall)));

        // Demanded polymorphic application (both uncached first hit and cached second hit).
        w.Theorem("okPolyRefl",
            w.Pi(t, w.App(eqT, polyCall, polyCall)),
            w.Lam(t, w.App(reflT, polyCall)));

        // Extra-arg application demanded by dependent type.
        w.Theorem("okExtraRefl",
            w.Pi(t, w.App(eqT, extraCall, extraCall)),
            w.Lam(t, w.App(reflT, extraCall)));

        // Wrong argument type in demanded spine must still fail.
        ExprId badMono = w.App(fMono, w.V(0), a, a);
        Assert.Throws<TypeCheckException>(() =>
            w.Theorem("badMono", w.Pi(t, w.App(eqT, badMono, badMono)), w.Lam(t, w.App(reflT, badMono))));

        // Wrong demanded value (different argument in expected type) must still fail.
        ExprId otherExact = w.App(fMono, a, b, w.V(0));
        Assert.Throws<TypeCheckException>(() =>
            w.Theorem("badMismatch",
                w.Pi(t, w.App(eqT, exactCall, otherExact)),
                w.Lam(t, w.App(reflT, exactCall))));

        // Too many arguments past non-function result must fail.
        ExprId tooMany = w.App(fMono, w.V(0), b, a, a);
        Assert.Throws<TypeCheckException>(() =>
            w.Define("badTooMany", w.Pi(t, t), w.Lam(t, tooMany)));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(7)]
    [InlineData(8)]
    [InlineData(9)]
    [InlineData(15)]
    [InlineData(16)]
    [InlineData(31)]
    [InlineData(33)]
    public void Closed_prefix_copy_preserves_every_argument_position_and_rejects_swaps(int prefixLen)
    {
        var w = new World();
        // Distinct types T_0 .. T_{prefixLen} so swapping any two arguments is a type error.
        ExprId[] types = new ExprId[prefixLen + 1];
        ExprId[] vals = new ExprId[prefixLen + 1];
        for (int i = 0; i <= prefixLen; i++)
        {
            types[i] = w.Axiom($"T{i}", w.Type0);
            vals[i] = w.Axiom($"v{i}", types[i]);
        }

        // f : T_0 -> T_1 -> ... -> T_{prefixLen} -> T_0
        ExprId fnType = types[0];
        for (int i = prefixLen; i >= 0; i--)
            fnType = w.Pi(types[i], fnType);
        ExprId f = w.Axiom("f", fnType);

        // Build closed prefix f v_0 ... v_{prefixLen - 1} and apply to open BVar(0) : T_{prefixLen}.
        ExprId closedPrefix = f;
        for (int i = 0; i < prefixLen; i++)
            closedPrefix = w.A.App(closedPrefix, vals[i]);

        // Check twice under different lambdas so the first checks & caches the closed prefix
        // and the second hits ResolveClosedPrefix's cached prefix copy path.
        ExprId openApp = w.A.App(closedPrefix, w.V(0));
        w.Define("firstUse", w.Pi(types[prefixLen], types[0]), w.Lam(types[prefixLen], openApp));
        w.Define("secondUse",
            w.Pi(types[0], w.Pi(types[prefixLen], types[0])),
            w.Lam(types[0], w.Lam(types[prefixLen], openApp)));

        // Wrong final argument type must be rejected even after prefix is cached.
        if (prefixLen >= 1)
        {
            ExprId badOpen = w.A.App(closedPrefix, vals[0]);
            Assert.Throws<TypeCheckException>(() =>
                w.Define("badFinalArg", w.Pi(types[prefixLen], types[0]), w.Lam(types[prefixLen], badOpen)));
        }

        // Swapping two prefix arguments (0 and prefixLen-1) must be rejected.
        if (prefixLen >= 2)
        {
            ExprId badPrefix = f;
            for (int i = 0; i < prefixLen; i++)
            {
                int pick = i == 0 ? prefixLen - 1 : (i == prefixLen - 1 ? 0 : i);
                badPrefix = w.A.App(badPrefix, vals[pick]);
            }
            Assert.Throws<TypeCheckException>(() =>
                w.Define("badSwappedPrefix", w.Pi(types[prefixLen], types[0]),
                    w.Lam(types[prefixLen], w.A.App(badPrefix, w.V(0)))));
        }
    }

    [Fact]
    public void Environment_binding_copy_and_lookups_preserve_exact_order_across_flat_frame_and_sparse_paths()
    {
        if (!ProcessorParts.FramesByBlocks) return;
        var store = new ValueStore(initialCapacity: 2048);
        uint[] atoms = new uint[40];
        for (int i = 0; i < atoms.Length; i++)
            atoms[i] = store.MkConstMono(new NameId(100 + i));

        // 1. Pure push chain (rest == 0): lengths 1..20, checking TryEnvLookup, EnvLookup, and TryEnvLookup2.
        uint env = ValueStore.EmptyEnv;
        for (int depth = 1; depth <= 20; depth++)
        {
            env = store.EnvPush(env, atoms[depth - 1]);
            for (uint b = 0; b < (uint)depth; b++)
            {
                uint expected = atoms[depth - 1 - (int)b];
                Assert.True(store.TryEnvLookup(env, b, out uint got));
                Assert.Equal(expected, got);
                Assert.Equal(expected, store.EnvLookup(env, b));
            }
            Assert.False(store.TryEnvLookup(env, (uint)depth, out _));

            if (depth >= 2)
            {
                Assert.True(store.TryEnvLookup2(env, 0, (uint)(depth - 1), out uint v0, out uint vLast));
                Assert.Equal(atoms[depth - 1], v0);
                Assert.Equal(atoms[0], vLast);
            }
        }

        // 2. Materialize dense frames at low EnvPool offset (start < 8 scalar path) and higher offset (start >= 8 block path),
        // then push 0..10 extra bindings on top and force SyncFlatEnv + TryCopyBindings + TryFrame.
        uint baseFrameSmall = store.TryFrame(env, 0b1111UL, 0b1111UL, wide: false);
        Assert.NotEqual(ValueStore.EmptyEnv, baseFrameSmall);
        uint fillerEnv = env;
        for (int k = 0; k < 12; k++)
            fillerEnv = store.EnvPush(fillerEnv, atoms[20 + k]);
        uint baseFrameLarge = store.TryFrame(fillerEnv, 0xFFFFUL, 0xFFFFUL, wide: false);
        Assert.NotEqual(ValueStore.EmptyEnv, baseFrameLarge);

        foreach (uint frameEnv in new[] { baseFrameSmall, baseFrameLarge })
        {
            store.SyncFlatEnv(env);
            int frameLen = frameEnv == baseFrameSmall ? 4 : 16;
            uint[] expectedStack = new uint[frameLen];
            for (int i = 0; i < frameLen; i++)
                Assert.True(store.TryEnvLookup(frameEnv, (uint)i, out expectedStack[i]));

            // Copy with pushed == 0 (rest > 0) and then with pushed == 1..10 (rest > 0 && pushed > 0).
            uint cur = frameEnv;
            for (int extra = 0; extra <= 10; extra++)
            {
                if (extra > 0)
                    cur = store.EnvPush(cur, atoms[29 + extra]);

                store.SyncFlatEnv(env);
                int total = frameLen + extra;
                ulong support = total >= 64 ? ulong.MaxValue : (1UL << total) - 1;
                uint snap = store.TryFrame(cur, support, support, wide: false);
                Assert.NotEqual(ValueStore.EmptyEnv, snap);

                for (int b = 0; b < total; b++)
                {
                    uint exp = b < extra ? atoms[29 + extra - b] : expectedStack[b - extra];
                    Assert.True(store.TryEnvLookup(cur, (uint)b, out uint gotCur));
                    Assert.Equal(exp, gotCur);
                    Assert.Equal(exp, store.EnvLookup(cur, (uint)b));
                    Assert.True(store.TryEnvLookup(snap, (uint)b, out uint gotSnap));
                    Assert.Equal(exp, gotSnap);
                }

                if (total >= 3)
                {
                    store.SyncFlatEnv(env);
                    uint b0 = 0, b1 = (uint)(total - 1);
                    uint exp0 = extra > 0 ? atoms[29 + extra] : expectedStack[0];
                    uint exp1 = expectedStack[frameLen - 1];
                    Assert.True(store.TryEnvLookup2(cur, b0, b1, out uint v0, out uint v1));
                    Assert.Equal(exp0, v0);
                    Assert.Equal(exp1, v1);
                }
            }
        }

        // 3. Sparse frame lookup (both direct and parent-sparse under a single push).
        ulong sparseMask = (1UL << 1) | (1UL << 5) | (1UL << 11);
        uint sparse = store.TryFrame(env, sparseMask, sparseMask, wide: false);
        Assert.NotEqual(ValueStore.EmptyEnv, sparse);
        uint underSparse = store.EnvPush(sparse, atoms[39]);

        Assert.True(store.TryEnvLookup(sparse, 1, out uint s1));
        Assert.Equal(atoms[18], s1);
        Assert.True(store.TryEnvLookup(sparse, 5, out uint s5));
        Assert.Equal(atoms[14], s5);
        Assert.True(store.TryEnvLookup(sparse, 11, out uint s11));
        Assert.Equal(atoms[8], s11);
        Assert.False(store.TryEnvLookup(sparse, 2, out _));

        Assert.True(store.TryEnvLookup2(sparse, 1, 11, out uint sp0, out uint sp1));
        Assert.Equal(atoms[18], sp0);
        Assert.Equal(atoms[8], sp1);
        Assert.False(store.TryEnvLookup2(sparse, 1, 2, out _, out _));

        // Single push over sparse parent exercises EnvLookupParentSparse.
        Assert.Equal(atoms[39], store.EnvLookup(underSparse, 0));
        Assert.Equal(atoms[18], store.EnvLookup(underSparse, 2));
        Assert.Equal(atoms[14], store.EnvLookup(underSparse, 6));
        Assert.Equal(atoms[8], store.EnvLookup(underSparse, 12));
    }

    // A frame keeps a bit for each of its first places only. Two bindings of which one lies past them are found one by one.
    [Fact]
    public void Two_bindings_of_a_sparse_frame_are_read_past_the_places_it_has_bits_for()
    {
        if (!ProcessorParts.FramesByBlocks) return;
        var store = new ValueStore(initialCapacity: 2048);
        uint env = ValueStore.EmptyEnv;
        for (int i = 0; i < 48; i++) env = store.EnvPush(env, store.MkConstMono(new NameId(100 + i)));
        int[] places = [1, EnvNode.SparseWidth - 1, EnvNode.SparseWidth, EnvNode.SparseWidth + 9];
        ulong mask = places.Aggregate(0UL, (all, place) => all | (1UL << place));
        uint sparse = store.TryFrame(env, mask, mask, wide: false);
        Assert.NotEqual(ValueStore.EmptyEnv, sparse);
        Assert.True(store.Envs[sparse].IsSparse);

        for (int i = 0; i < places.Length; i++)
            for (int j = i + 1; j < places.Length; j++)
            {
                Assert.True(store.TryEnvLookup2(sparse, (uint)places[i], (uint)places[j], out uint first, out uint last));
                Assert.Equal(store.EnvLookup(env, (uint)places[i]), first);
                Assert.Equal(store.EnvLookup(env, (uint)places[j]), last);
                Assert.NotEqual(first, last);
            }
        Assert.False(store.TryEnvLookup2(sparse, 1, (uint)EnvNode.SparseWidth + 1, out _, out _));
        Assert.False(store.TryEnvLookup2(sparse, 2, (uint)EnvNode.SparseWidth, out _, out _));
    }
}
