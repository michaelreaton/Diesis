// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// V5 lets the JIT see that its throw helpers never return, and moves the growth of the
/// environment pools out of every inlined push. The compiled hot paths change shape; the
/// checks on those paths must not. Each test reaches a cold path from the hot code that
/// guards it and asserts the exact failure or the exact data that comes back.
/// </summary>
/// <remarks>
/// The tests fail when an arena read past its count returns a node instead of throwing, when
/// a read on the loaded prefix, the partial block, a fork or a rolled-back range takes the
/// wrong path, when a field read on the wrong kind returns, when environment or frame growth
/// loses or misplaces a slot, and when a declined declaration leaves the checker unusable.
/// </remarks>
public sealed class ColdPathTests
{
    private static void AssertNotInArena(Func<object> read, uint id)
    {
        var ex = Assert.Throws<ArgumentOutOfRangeException>(read);
        Assert.Equal("id", ex.ParamName);
        Assert.Equal(id, ex.ActualValue);
        Assert.StartsWith("ExprId is not in this arena.", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Arena_reads_past_the_count_throw_on_every_path()
    {
        var levels = new LevelArena();
        var a = new ExprArena(levels, blockShift: 8);
        a.BeginBulkLoad();
        for (uint i = 0; i < 600; i++) a.BVar(i % 13);
        a.EndBulkLoad();
        Assert.True(a.CompactLoadedBlocks());

        // 512 ids sit in the loaded array; 512..599 in the partial block.
        for (uint i = 0; i < 600; i += 37)
            Assert.Equal(i % 13, a.BVarIndex(new ExprId(i)));
        Assert.Equal(599u % 13, a.BVarIndex(new ExprId(599)));
        AssertNotInArena(() => a.Kind(new ExprId(600)), 600);
        AssertNotInArena(() => a.Kind(new ExprId(767)), 767);
        AssertNotInArena(() => a.Kind(new ExprId(uint.MaxValue)), uint.MaxValue);

        // Nodes created after loading, then rolled back, are unreadable again.
        var mark = a.Mark();
        ExprId app = a.App(new ExprId(3), new ExprId(599));
        Assert.Equal(ExprKind.App, a.Kind(app));
        a.RollbackTo(mark);
        AssertNotInArena(() => a.Kind(app), app.Value);

        // A fork shares the loaded prefix and owns only what it appends.
        a.Freeze();
        var fork = a.Fork(levels.Fork());
        Assert.Equal(5u, fork.BVarIndex(new ExprId(5)));
        Assert.Equal(599u % 13, fork.BVarIndex(new ExprId(599)));
        uint next = (uint)fork.Count;
        AssertNotInArena(() => fork.Kind(new ExprId(next)), next);
        ExprId own = fork.App(new ExprId(1), new ExprId(2));
        Assert.Equal(new ExprId(1), fork.AppFn(own));
        AssertNotInArena(() => a.Kind(own), own.Value);
    }

    [Fact]
    public void A_field_read_on_the_wrong_kind_throws_with_both_kinds()
    {
        var a = new ExprArena(new LevelArena());
        ExprId sort = a.Sort(LevelArena.Zero);
        var ex = Assert.Throws<InvalidOperationException>(() => a.AppFn(sort));
        Assert.Equal("Expected App, found Sort.", ex.Message);
        ex = Assert.Throws<InvalidOperationException>(() => a.BVarIndex(sort));
        Assert.Equal("Expected BVar, found Sort.", ex.Message);
        Assert.Equal(ExprKind.Sort, a.Kind(sort));
    }

    [Fact]
    public void Environment_pushes_and_frames_survive_many_doublings()
    {
        var store = new ValueStore(initialCapacity: 16);
        int initialEnvs = store.Envs.Length;
        int initialPool = store.EnvPool.Length;
        const int count = 50_000;
        uint[] values = new uint[count];
        uint[] pushes = new uint[count];
        uint[] frames = new uint[count / 5];
        uint env = ValueStore.EmptyEnv;
        for (int i = 0; i < count; i++)
        {
            values[i] = store.MkNatSmall((ulong)i + 7);
            env = store.EnvPush(env, values[i]);
            pushes[i] = env;
            if (i % 5 == 4)
            {
                // Frames of width 1..9 land in the pool at every alignment.
                int width = 1 + (i / 5) % 9;
                uint[] slots = new uint[width];
                for (int k = 0; k < width; k++) slots[k] = values[i - k % 5];
                frames[i / 5] = store.EnvFrame(slots);
            }
        }

        Assert.True(store.Envs.Length >= 16 * initialEnvs);
        Assert.True(store.EnvPool.Length > initialPool);
        for (int i = 0; i < count; i++)
        {
            Assert.Equal(values[i], store.EnvLookup(pushes[i], 0));
            if (i >= 3) Assert.Equal(values[i - 3], store.EnvLookup(pushes[i], 3));
            Assert.Equal(pushes[i], store.EnvPush(i == 0 ? ValueStore.EmptyEnv : pushes[i - 1], values[i]));
            if (i % 5 == 4)
            {
                int width = 1 + (i / 5) % 9;
                for (int k = 0; k < width; k++)
                    Assert.Equal(values[i - k % 5], store.EnvLookup(frames[i / 5], (uint)k));
            }
        }
    }

    [Fact]
    public void A_declared_value_mismatch_names_the_declaration_that_failed()
    {
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = true };
        ExprId prop = a.Sort(LevelArena.Zero);
        NameId p = names.FromParts("P");
        NameId q = names.FromParts("Q");
        tc.AddDeclaration(ConstantKind.Axiom, p, [], prop, null);
        tc.AddDeclaration(ConstantKind.Axiom, q, [], prop, null);
        ExprId pc = a.Const(p, ReadOnlySpan<LevelId>.Empty);
        ExprId qc = a.Const(q, ReadOnlySpan<LevelId>.Empty);
        NameId pw = names.FromParts("pw");
        tc.AddDeclaration(ConstantKind.Axiom, pw, [], pc, null);
        ExprId pwc = a.Const(pw, ReadOnlySpan<LevelId>.Empty);

        // `pw : P` declared as `Q`: the message carries the name of each failing declaration.
        foreach (string label in new[] { "first", "second" })
        {
            NameId bad = names.FromParts("bad", label);
            var ex = Assert.Throws<TypeCheckException>(() =>
                tc.AddDeclaration(ConstantKind.Definition, bad, [], qc, pwc));
            Assert.Equal($"The value of #{bad.Value} does not have its declared type.", ex.Message);
        }

        NameId good = names.FromParts("good");
        tc.AddDeclaration(ConstantKind.Definition, good, [], pc, pwc);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(3)]
    public void A_declined_traversal_leaves_the_value_checker_usable(long ceiling)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), a) { MotiveUniverse = names.FromParts("u"), UseValueChecker = true };
        ExprId prop = a.Sort(LevelArena.Zero);
        NameId p = names.FromParts("P");
        tc.AddDeclaration(ConstantKind.Axiom, p, [], prop, null);
        ExprId pc = a.Const(p, ReadOnlySpan<LevelId>.Empty);
        NameId f = names.FromParts("f");
        tc.AddDeclaration(ConstantKind.Axiom, f, [], a.Forall(names.FromParts("_"), pc, a.Forall(names.FromParts("_"), pc, pc)), null);
        ExprId fc = a.Const(f, ReadOnlySpan<LevelId>.Empty);
        // fun x : P => f (f x x) (f x x)
        ExprId inner = a.App(a.App(fc, a.BVar(0)), a.BVar(0));
        ExprId body = a.App(a.App(fc, inner), inner);
        ExprId type = a.Forall(names.FromParts("_"), pc, pc);
        ExprId value = a.Lam(names.FromParts("x"), pc, body);

        tc.MaxTraverseStepsPerDeclaration = ceiling;
        var declined = Assert.Throws<BudgetExceededException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("g", ceiling.ToString()), [], type, value));
        Assert.Contains("traversal ceiling", declined.Message, StringComparison.Ordinal);
        Assert.Contains($"{ceiling:N0} nodes", declined.Message, StringComparison.Ordinal);

        tc.MaxTraverseStepsPerDeclaration = TypeChecker.NoLimit;
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("h", ceiling.ToString()), [], type, value);

        // A wrong argument type is still refused after the decline.
        ExprId bad = a.Lam(names.FromParts("x"), pc, a.App(a.App(fc, a.BVar(0)), prop));
        var mismatch = Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("k", ceiling.ToString()), [], type, bad));
        Assert.Contains("wrong type", mismatch.Message, StringComparison.Ordinal);
    }
}
#endif
