// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Linq;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

public sealed class Round39Slot313LookupTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    [Theory]
    [InlineData(2048)]
    [InlineData(65536)]
    public void Each_half_of_an_exact_key_is_checked_even_if_the_other_half_matches(int size)
    {
        var store = new ValueStore(initialCapacity: size);
        var slots = (ValueStore.ExactClosure[])typeof(ValueStore).GetField("_exactClosures", Hidden)!.GetValue(store)!;
        uint stride = (uint)slots.Length;
        var original = Nth(13);
        const uint Env = 21;
        // Both have the place of the original: what the second one writes takes it away.
        foreach (var (expr, env) in new[] { (new ExprId(original.Value + 2 * stride), Env), (original, Env + 2 * stride) })
        {
            store.RememberExactClosure(original, Env, 5);
            Assert.Equal(5, store.ExactClosureFor(original, Env));
            Assert.Equal(0, store.ExactClosureFor(expr, env));
            store.RememberExactClosure(expr, env, 6);
            Assert.Equal(6, store.ExactClosureFor(expr, env));
            Assert.Equal(0, store.ExactClosureFor(original, Env));
            store.ResetSession();
            Assert.Equal(0, store.ExactClosureFor(expr, env));
        }
    }

    [Theory]
    [InlineData(0)]
    [InlineData(62)]
    [InlineData(80)]
    public void Empty_equal_and_different_sets_agree_with_name_inclusion(int first)
    {
        var levels = new LevelArena();
        var env = new Env();
        var arena = new ExprArena(levels);
        var checker = new ValueChecker(new TypeChecker(env, arena), env, arena, levels);
        var intern = typeof(ValueChecker).GetMethod("InternUParamSet", Hidden)!.CreateDelegate<Func<NameId[], uint>>(checker);
        var subset = typeof(ValueChecker).GetMethod("UParamSetIsSubset", Hidden)!.CreateDelegate<Func<uint, uint, bool>>(checker);
        for (int i = 1; i <= first; i++) intern([new NameId(i)]);
        NameId[] names = [.. Enumerable.Range(first + 1, 4).Select(i => new NameId(i))];
        NameId[][] sets = [.. Enumerable.Range(0, 16).Select(mask => names.Where((_, j) => (mask & (1 << j)) != 0).ToArray())];
        uint[] ids = [.. sets.Select(intern)];
        for (int i = 0; i < sets.Length; i++)
            for (int j = 0; j < sets.Length; j++)
                Assert.Equal(!sets[i].Except(sets[j]).Any(), subset(ids[i], ids[j]));
    }
}
#endif
