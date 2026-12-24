// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The environment of a remembered run of arguments helps choose its slot, so a run under
/// other bindings meets it only when two environments fall on one slot. These cases force that.
/// </summary>
public sealed class ArgumentPrefixCollisionTests
{
    private const int Parameters = 12;
    // A multiple of the number of slots, so environments this far apart share one.
    private const int Apart = 1 << 14;

    [Fact]
    public void A_run_remembered_under_other_bindings_is_not_reused_on_a_slot_collision()
    {
        // The two calls differ only in the type of their one local. The first is under one of the
        // few environments made before the padding. The sweep puts the second under each in turn,
        // moved on by the distance that shares a slot.
        for (int shift = 0; shift <= Parameters + 2; shift++)
        {
            var names = new NameTable();
            var arena = new ExprArena(new LevelArena());
            var tc = new TypeChecker(new Env(), arena) { UseValueChecker = true };
            tc.MotiveUniverse = names.FromParts("motive_u");
            ExprId C(string name) => arena.Const(names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
            void Axiom(string name, ExprId type)
                => tc.AddDeclaration(ConstantKind.Axiom, names.FromParts(name), [], type, null);

            ExprId sort = arena.Sort(arena.Levels.Literal(1));
            Axiom("A", sort);
            Axiom("B", sort);
            ExprId type = C("A");
            for (int i = 0; i < Parameters; i++) type = arena.Forall(names.FromParts("x"), C("A"), type);
            Axiom("g", type);
            ExprId call = C("g");
            for (int i = 0; i < Parameters; i++) call = arena.App(call, arena.BVar(0));

            void Define(string name, string domain) => tc.AddDeclaration(
                ConstantKind.Definition, names.FromParts(name), [],
                arena.Forall(names.FromParts("x"), C(domain), C("A")),
                arena.Lam(names.FromParts("x"), C(domain), call));

            Define("good", "A");
            ValueStore store = tc.ValueCheckerForTesting!.StoreForTesting;
            // The function's own parameters and this call made every environment so far.
            Assert.InRange(store.EnvCount, 2, Parameters + 2);

            int target = Apart + shift;
            uint env = ValueStore.EmptyEnv;
            while (store.EnvCount < target) env = store.EnvPush(env, ValueStore.DummyVal);
            Assert.Equal(target, store.EnvCount);

            Assert.Throws<TypeCheckException>(() => Define("bad", "B"));
            // Without the padded environments still in place nothing above could collide.
            Assert.Same(store, tc.ValueCheckerForTesting!.StoreForTesting);
            Assert.True(store.EnvCount > target);
        }
    }
}
#endif
