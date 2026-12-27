// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

public sealed class Round24ValueStoreTests
{
#if DIESIS_V5
    [Fact]
    public void Fixed_arity_insertions_survive_node_and_spine_growth_without_aliasing()
    {
        var store = new ValueStore(initialCapacity: 2048);
        uint head = store.MkConstMono(new NameId(1));
        uint open = store.MkMVar(1);
        var ids = new uint[2400];
        System.Span<uint> args = stackalloc uint[8];
        for (int i = 0; i < ids.Length; i++)
        {
            int arity = i % 8 + 1;
            args[0] = store.MkNatSmall((ulong)i);
            for (int j = 1; j < arity; j++) args[j] = j == arity - 1 ? open : head;
            ids[i] = store.ConstantApplication(head, args[..arity]);
        }
        for (int i = 0; i < ids.Length; i++)
        {
            int arity = i % 8 + 1;
            args[0] = store.MkNatSmall((ulong)i);
            for (int j = 1; j < arity; j++) args[j] = j == arity - 1 ? open : head;
            Assert.Equal(ids[i], store.MkApp(head, args[..arity]));
            Assert.Equal(arity > 1, store.Nodes[ids[i]].IsOpen);
            args[arity - 1] = head;
            Assert.NotEqual(ids[i], store.MkApp(head, args[..arity]));
        }
    }

    [Fact]
    public void PushSlots_overflow_interning_growth_reset_and_retention_are_exact()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint parentA = store.EnvPush(ValueStore.EmptyEnv, store.MkNatSmall(1));
        uint parentB = store.EnvPush(ValueStore.EmptyEnv, store.MkNatSmall(2));

        // Push > 1,200 distinct children under parentA (past 50% load of initial 2,048 _pushSlots)
        // and distinct children under parentB to exercise first-child, overflow probe, and table growth.
        var vals = new uint[1_300];
        var envA = new uint[vals.Length];
        var envB = new uint[vals.Length];
        for (int i = 0; i < vals.Length; i++)
        {
            vals[i] = i == 777 ? store.MkMVar(777) : store.MkNatSmall((ulong)(10 + i));
            envA[i] = store.EnvPush(parentA, vals[i]);
            envB[i] = store.EnvPush(parentB, vals[i]);
            Assert.NotEqual(envA[i], envB[i]);
        }

        // Re-interning must return exact IDs and preserve openness.
        for (int i = 0; i < vals.Length; i++)
        {
            Assert.Equal(envA[i], store.EnvPush(parentA, vals[i]));
            Assert.Equal(envB[i], store.EnvPush(parentB, vals[i]));
            Assert.Equal(vals[i], store.EnvLookup(envA[i], 0));
            Assert.Equal(vals[i], store.EnvLookup(envB[i], 0));
            Assert.Equal(i == 777, store.Envs[envA[i]].IsOpen);
            Assert.Equal(i == 777, store.Envs[envB[i]].IsOpen);
        }

        // Negative case: ResetSession clears the index so old _pushSlots entries are never returned
        // as stale IDs in the new session, and ExceedsRetention reflects trimmed state.
        store.ResetSession(maxRetainedValues: 4_096, compactNow: false);
        Assert.False(store.ExceedsRetention(4_096));
        uint freshVal = store.MkNatSmall(999);
        uint freshParent = store.EnvPush(ValueStore.EmptyEnv, freshVal);
        uint freshChild = store.EnvPush(freshParent, freshVal);
        Assert.Equal(freshVal, store.EnvLookup(freshChild, 0));
        Assert.Equal(freshVal, store.EnvLookup(freshChild, 1));
    }

    [Fact]
    public void FlatPool_swapping_deep_growth_and_packed_lookups_preserve_both_views_and_reject_oob()
    {
        var store = new ValueStore();
        // Build two independent 80-deep push chains (> initial _flatStride == 64) to force GrowFlatBuf.
        const int depth = 80;
        var valsA = new uint[depth];
        var valsB = new uint[depth];
        uint envA = ValueStore.EmptyEnv;
        uint envB = ValueStore.EmptyEnv;
        for (int i = depth - 1; i >= 0; i--)
        {
            valsA[i] = store.MkNatSmall((ulong)(1_000 + i));
            envA = store.EnvPush(envA, valsA[i]);
        }
        for (int i = depth - 1; i >= 0; i--)
        {
            valsB[i] = store.MkNatSmall((ulong)(2_000 + i));
            envB = store.EnvPush(envB, valsB[i]);
        }

        // Sync envA into primary, envB into secondary, and alternate lookups across TryEnvLookup,
        // EnvLookup, TryEnvLookup2, TryEnvLookupPacked, TryEnvLookup2Packed, and TryProjectFrame.
        Assert.Equal(valsA[79], store.EnvLookup(envA, 79));
        Assert.Equal(valsB[79], store.EnvLookup(envB, 79));

        for (uint k = 0; k < depth; k += 7)
        {
            Assert.True(store.TryEnvLookup(envA, k, out uint va));
            Assert.Equal(valsA[k], va);
            Assert.Equal((long)valsA[k], store.TryEnvLookupPacked(envA, k));

            Assert.True(store.TryEnvLookup(envB, k, out uint vb));
            Assert.Equal(valsB[k], vb);
            Assert.Equal((long)valsB[k], store.TryEnvLookupPacked(envB, k));
        }

        // Exercise TryEnvLookup2 and TryEnvLookup2Packed across _flatEnvId <-> _altEnvId swaps.
        Assert.True(store.TryEnvLookup2(envA, 3, 71, out uint a0, out uint a1));
        Assert.Equal(valsA[3], a0);
        Assert.Equal(valsA[71], a1);
        long packedB = store.TryEnvLookup2Packed(envB, 5, 74);
        Assert.True(packedB >= 0);
        Assert.Equal(valsB[5], (uint)packedB);
        Assert.Equal(valsB[74], (uint)(packedB >> 32));

        // Exercise TryProjectFrame on both primary and secondary (_altEnvId) views, plus full-mask TryRegisterFrame.
        uint projA = store.TryProjectFrame(envA, 8, 0xFFu);
        uint projB = store.TryProjectFrame(envB, 8, 0xFFu);
        Assert.NotEqual(ValueStore.EmptyEnv, projA);
        Assert.NotEqual(ValueStore.EmptyEnv, projB);
        Assert.NotEqual(projA, projB);
        for (uint k = 0; k < 8; k++)
        {
            Assert.Equal(valsA[k], store.EnvLookup(projA, k));
            Assert.Equal(valsB[k], store.EnvLookup(projB, k));
        }

        // Exercise popping via _flatEnvParent on both TryEnvLookup and TryEnvLookup2.
        uint parentB = store.Envs[envB].A;
        Assert.True(store.TryEnvLookup2(parentB, 0, 10, out uint pb0, out uint pb1));
        Assert.Equal(valsB[1], pb0);
        Assert.Equal(valsB[11], pb1);

        // Negative cases: out-of-range bvar indices must return false / -1L on all lookup variants.
        Assert.False(store.TryEnvLookup(envA, depth, out _));
        Assert.Equal(-1L, store.TryEnvLookupPacked(envA, depth));
        Assert.False(store.TryEnvLookup2(envA, 0, depth, out _, out _));
        Assert.Equal(-1L, store.TryEnvLookup2Packed(envA, 0, depth));
        Assert.False(store.TryEnvLookup(projA, 8, out _));
        Assert.Equal(-1L, store.TryEnvLookupPacked(projA, 8));
        Assert.Equal(-1L, store.TryEnvLookup2Packed(projA, 1, 8));
    }

    [Fact]
    public void ExactClosureSlot_FindOrAddClosure_and_AgreeOnCaptures_respect_keys_and_epoch_resets()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint v0 = store.MkNatSmall(11);
        uint v1 = store.MkNatSmall(22);
        uint v2 = store.MkNatSmall(33);
        uint v3 = store.MkNatSmall(44);

        // Build push chain, dense frame, and sparse frame for agreement checks.
        uint frameA = store.EnvFrame([v0, v1, v2, v3]);
        uint frameB = store.EnvFrame([v0, v1, v3, v3]);
        uint pushA = store.EnvPush(store.EnvPush(store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, v3), v2), v1), v0);
        uint sparseA = store.EnvFrameSparse([0u, v0, 1u, v1, 3u, v3]);

        // Positive and negative EnvsAgreeOnSupport across push-vs-frame, frame-vs-frame, and sparse-vs-frame.
        Assert.True(store.EnvsAgreeOnSupport(pushA, frameA, 0b1111u));
        Assert.True(store.EnvsAgreeOnSupport(pushA, frameB, 0b1011u));
        Assert.False(store.EnvsAgreeOnSupport(pushA, frameB, 0b0100u));
        Assert.True(store.EnvsAgreeOnSupport(frameA, frameB, 0b1011u));
        Assert.False(store.EnvsAgreeOnSupport(frameA, frameB, 0b0100u));
        Assert.True(store.EnvsAgreeOnSupport(sparseA, frameA, 0b1011u));
        Assert.False(store.EnvsAgreeOnSupport(sparseA, frameA, 0b0100u));

        // AgreeOnCaptures fast-hit (knownEq / knownDiff) and miss paths.
        Assert.True(store.AgreeOnCaptures(pushA, frameB, 0b1011UL));
        Assert.True(store.AgreeOnCaptures(pushA, frameB, 0b0011UL)); // hits knownEq fast leaf
        Assert.False(store.AgreeOnCaptures(pushA, frameB, 0b0100UL)); // records knownDiff
        Assert.False(store.AgreeOnCaptures(pushA, frameB, 0b1100UL)); // hits knownDiff fast leaf

        // FindOrAddClosureNoRecent / FindOrAddClosure deduplication + growth past initial Graph.Length (2048).
        var expr = Nth(42);
        int c1 = store.FindOrAddClosureNoRecent(expr, v0 | ValueStore.CaptureTag, v1);
        int c2 = store.FindOrAddClosureNoRecent(expr, v0 | ValueStore.CaptureTag, v1);
        int c3 = store.FindOrAddClosureNoRecent(expr, v0 | ValueStore.CaptureTag, v2);
        Assert.Equal(c1, c2);
        Assert.NotEqual(c1, c3);

        ref int recent = ref store.RecentClosure(expr, ValueStore.EmptySub);
        int r1 = store.FindOrAddClosure(expr, pushA, ValueStore.EmptySub, ref recent);
        Assert.Equal(r1, recent);
        Assert.Equal(r1, store.FindOrAddClosure(expr, pushA, ValueStore.EmptySub, ref recent));

        // ExactClosureSlot store, hit, and invalidation on ResetSession.
        ref ValueStore.ExactClosure slot = ref store.ExactClosureSlot(expr, pushA);
        store.RememberExactClosure(expr, pushA, r1);
        Assert.Equal(r1, slot.Closure);
        Assert.Equal(r1, store.ExactClosureFor(expr, pushA));
        Assert.Equal(0, store.ExactClosureFor(expr, frameB)); // negative: distinct env

        // Force Graph growth in FindOrAddClosureNoRecent.
        for (int i = 0; i < 2_100; i++)
            Assert.True(store.FindOrAddClosureNoRecent(Nth(100 + i), v0 | ValueStore.CaptureTag, v1) > 0);
        Assert.Equal(c1, store.FindOrAddClosureNoRecent(expr, v0 | ValueStore.CaptureTag, v1));

        store.ResetSession();
        Assert.Equal(0, store.ExactClosureFor(expr, pushA)); // negative: stale epoch
    }

    [Fact]
    public void FirstDiffCongruent_and_InternApp1_to_8_handle_exact_hits_misses_and_limits()
    {
        var store = new ValueStore();
        uint head = store.MkConstMono(new NameId(1));
        uint a = store.MkNatSmall(1);
        uint b = store.MkNatSmall(2);
        uint c = store.MkNatSmall(3);
        uint d = store.MkNatSmall(4);
        uint e = store.MkNatSmall(5);
        uint f = store.MkNatSmall(6);
        uint g = store.MkNatSmall(7);
        uint h = store.MkNatSmall(8);
        uint open = store.MkMVar(10);

        // Exercise InternApp1..8, MkApp, and ExtendApp1 consistency and openness propagation.
        uint app3 = store.InternApp3(head, a, b, c, headClosed: true);
        Assert.Equal(app3, store.MkApp(head, [a, b, c]));
        Assert.False(store.Nodes[app3].IsOpen);

        uint app4 = store.InternApp4(head, a, b, c, d, headClosed: true);
        Assert.Equal(app4, store.MkApp1(app3, d)); // ExtendApp1 shares exact identity
        uint app5 = store.InternApp5(head, a, b, c, d, e, headClosed: true);
        uint app6 = store.InternApp6(head, a, b, c, d, e, f, headClosed: true);
        uint app7 = store.InternApp7(head, a, b, c, d, e, f, g, headClosed: true);
        uint app8 = store.InternApp8(head, a, b, c, d, e, f, g, h, headClosed: true);
        Assert.Equal(app5, store.MkApp(head, [a, b, c, d, e]));
        Assert.Equal(app6, store.MkApp(head, [a, b, c, d, e, f]));
        Assert.Equal(app7, store.MkApp(head, [a, b, c, d, e, f, g]));
        Assert.Equal(app8, store.MkApp(head, [a, b, c, d, e, f, g, h]));

        uint app8Open = store.InternApp8(head, a, b, c, d, e, f, g, open, headClosed: true);
        Assert.True(store.Nodes[app8Open].IsOpen);
        Assert.NotEqual(app8, app8Open);

        // FirstDiffCongruent: identical -> -1, unknown diff -> exact index, known DefEqPos -> -1, ResetSession clears.
        uint right = store.InternApp4(head, a, c, c, d, headClosed: true);
        Assert.Equal(-1, store.FirstDiffCongruent(in store.Nodes[app4], in store.Nodes[app4]));
        Assert.Equal(1, store.FirstDiffCongruent(in store.Nodes[app4], in store.Nodes[right]));
        store.PutDefEqPos(b, c);
        Assert.Equal(-1, store.FirstDiffCongruent(in store.Nodes[app4], in store.Nodes[right]));

        // Negative case: differing argument at index 3 still detected when index 1 is known congruent.
        uint right2 = store.InternApp4(head, a, c, c, e, headClosed: true);
        Assert.Equal(3, store.FirstDiffCongruent(in store.Nodes[app4], in store.Nodes[right2]));

        // Negative case: InternLocal distinguishes canonical local, loose bvar, and external fvar at same index.
        uint loc0 = store.GetOrCreateCanonicalLocal(0, head);
        uint loose0 = store.GetOrCreateLooseBVar(0);
        uint ext0 = store.GetOrCreateExternalFVar(0, head);
        Assert.NotEqual(loc0, loose0);
        Assert.NotEqual(loc0, ext0);
        Assert.NotEqual(loose0, ext0);
        Assert.Equal(loc0, store.GetOrCreateCanonicalLocal(0, head));

        // Negative case: small maxValues store still enforces StoreFull via _nodesLimit.
        var tiny = new ValueStore(initialCapacity: 2_048, maxValues: 8);
        Assert.Throws<BudgetExceededException>(() =>
        {
            for (int i = 0; i < 16; i++)
                tiny.MkConstMono(new NameId(i + 1));
        });
    }
#endif

    [Fact]
    public void Shifted_open_application_reuse_typechecks_equivalent_terms_and_rejects_mismatched_args()
    {
        var lv = new LevelArena();
        var a = new ExprArena(lv);
        var names = new NameTable();
        var env = new Env();

        ExprId prop = a.Sort(LevelArena.Zero);
        ExprId type0 = a.Sort(lv.Succ(LevelArena.Zero));

        NameId tName = names.FromParts("R24T");
        NameId uName = names.FromParts("R24U");
        NameId fName = names.FromParts("R24F");
        NameId gName = names.FromParts("R24G");
        NameId pName = names.FromParts("R24P");
        NameId mkPName = names.FromParts("R24MkP");
        NameId aName = names.FromParts("R24A");
        NameId bName = names.FromParts("R24B");
        NameId xName = names.FromParts("x");

        ExprId tConst = a.Const(tName, []);
        ExprId uConst = a.Const(uName, []);
        ExprId fConst = a.Const(fName, []);
        ExprId gConst = a.Const(gName, []);
        ExprId pConst = a.Const(pName, []);
        ExprId mkPConst = a.Const(mkPName, []);
        ExprId aConst = a.Const(aName, []);
        ExprId bConst = a.Const(bName, []);

        var tc = new TypeChecker(env, a) { UseValueChecker = true };
        tc.AddDeclaration(ConstantKind.Axiom, tName, [], type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, uName, [], type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, aName, [], tConst, null);
        tc.AddDeclaration(ConstantKind.Axiom, bName, [], uConst, null);
        // f : T -> T -> T -> T (arity 3, exercises 2nd-to-last arg signature in ReuseRenamedApplication)
        tc.AddDeclaration(ConstantKind.Axiom, fName, [],
            a.Forall(xName, tConst, a.Forall(xName, tConst, a.Forall(xName, tConst, tConst))), null);
        // g : T -> T -> T
        tc.AddDeclaration(ConstantKind.Axiom, gName, [],
            a.Forall(xName, tConst, a.Forall(xName, tConst, tConst)), null);
        tc.AddDeclaration(ConstantKind.Axiom, pName, [], a.Forall(xName, tConst, prop), null);
        tc.AddDeclaration(ConstantKind.Axiom, mkPName, [],
            a.Forall(xName, tConst, a.App(pConst, a.BVar(0))), null);

        // Positive case: shifted 2-capture arity-3 applications under additional binders reuse judgments soundly.
        ExprId outerApp = a.App(a.App(a.App(fConst, a.BVar(1)), a.App(a.App(gConst, a.BVar(1)), a.BVar(0))), a.BVar(0));
        ExprId innerApp = a.App(a.App(a.App(fConst, a.BVar(2)), a.App(a.App(gConst, a.BVar(2)), a.BVar(1))), a.BVar(1));
        ExprId goodTyp = a.Forall(xName, tConst,
            a.Forall(xName, tConst,
                a.Forall(xName, a.App(pConst, outerApp), a.App(pConst, innerApp))));
        ExprId goodVal = a.Lam(xName, tConst,
            a.Lam(xName, tConst,
                a.Lam(xName, a.App(pConst, outerApp), a.App(mkPConst, innerApp))));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("R24GoodShifted"), [], goodTyp, goodVal);

        // Negative case 1: same outermost arg (#1) and same head (f) and same captures (#2, #1),
        // but 2nd-to-last argument has wrong type (bConst : U instead of T). Must NOT falsely reuse good judgment!
        ExprId badInnerApp = a.App(a.App(a.App(fConst, a.BVar(2)), bConst), a.BVar(1));
        ExprId badTyp1 = a.Forall(xName, tConst,
            a.Forall(xName, tConst,
                a.Forall(xName, a.App(pConst, outerApp), a.App(pConst, innerApp))));
        ExprId badVal1 = a.Lam(xName, tConst,
            a.Lam(xName, tConst,
                a.Lam(xName, a.App(pConst, outerApp), a.App(mkPConst, badInnerApp))));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("R24BadShiftedMidArg"), [], badTyp1, badVal1));

        // Negative case 2: same head, captures, and outermost arg, but different valid middle arg (aConst vs g #2 #1)
        // produces a non-defeq result type P (f #2 a #1) != P (f #2 (g #2 #1) #1); must be rejected.
        ExprId diffInnerApp = a.App(a.App(a.App(fConst, a.BVar(2)), aConst), a.BVar(1));
        ExprId badVal2 = a.Lam(xName, tConst,
            a.Lam(xName, tConst,
                a.Lam(xName, a.App(pConst, outerApp), a.App(mkPConst, diffInnerApp))));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("R24BadShiftedTypeMismatch"), [], badTyp1, badVal2));
    }
}
