// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>The pooled sets of loose variables answer as a map of separate arrays would.</summary>
public sealed class Round35Slot268SupportTests
{
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Sets_are_found_under_their_own_term_and_session_only(int seed)
    {
        var random = new Random(seed);
        var retired = new RetiredArrays();
        var sets = new WideSupports(retired);
        for (int session = 0; session < 6; session++)
        {
            var model = new Dictionary<uint, ulong[]>();
            int count = session == 2 ? 40_000 : 300;
            for (int i = 0; i < count; i++)
            {
                // Terms close together, far apart and at both ends of the range.
                uint expr = (i & 3) switch
                {
                    0 => (uint)i,
                    1 => uint.MaxValue - (uint)i,
                    2 => (uint)i << 16,
                    _ => (uint)random.Next(),
                };
                if (model.ContainsKey(expr)) continue;
                Assert.False(sets.TryGet(expr, out _));
                int length = random.Next(2, 9);
                int start = sets.Reserve(length);
                Assert.Equal(-1, sets.Room(start, length).IndexOfAnyExcept(0UL));
                var bits = new ulong[length];
                for (int k = 0; k < length; k++) sets.Room(start, length)[k] = bits[k] = (ulong)random.NextInt64();
                Assert.False(sets.TryGet(expr, out _));
                Assert.True(sets.Publish(expr, start, length).SequenceEqual(bits));
                model.Add(expr, bits);
            }
            Assert.Equal(model.Count, sets.Count);
            foreach ((uint expr, ulong[] bits) in model)
            {
                Assert.True(sets.TryGet(expr, out ReadOnlySpan<ulong> found));
                Assert.True(found.SequenceEqual(bits));
            }
            sets.Reset();
            foreach (uint expr in model.Keys) Assert.False(sets.TryGet(expr, out _));
            retired.Release();
        }
    }

    /// <summary>A parent is filled while its children are made, each of which may move the pool.</summary>
    [Fact]
    public void A_set_begun_before_the_pool_moved_is_finished_in_the_new_one_and_old_spans_stay_readable()
    {
        var sets = new WideSupports(new RetiredArrays());
        int first = sets.Reserve(4);
        sets.Room(first, 4).Fill(7);
        ReadOnlySpan<ulong> early = sets.Publish(1, first, 4);
        int parent = sets.Reserve(4);
        sets.Room(parent, 4)[0] = 5;
        for (uint i = 0; i < 100_000; i++)
        {
            int child = sets.Reserve(3);
            sets.Room(child, 3).Fill(i);
            sets.Publish(i + 10, child, 3);
        }
        sets.Room(parent, 4)[3] = 9;
        Assert.True(sets.Publish(2, parent, 4).SequenceEqual((ReadOnlySpan<ulong>)[5, 0, 0, 9]));
        Assert.True(early.SequenceEqual((ReadOnlySpan<ulong>)[7, 7, 7, 7]));
        Assert.True(sets.TryGet(1, out ReadOnlySpan<ulong> again));
        Assert.True(again.SequenceEqual(early));
    }

    /// <summary>Room given up by an exception is not an entry, and the next session starts clean.</summary>
    [Fact]
    public void Room_that_was_never_published_is_no_answer_and_is_zero_when_given_again()
    {
        var sets = new WideSupports(new RetiredArrays());
        int start = sets.Reserve(5);
        sets.Room(start, 5).Fill(ulong.MaxValue);
        Assert.Equal(0, sets.Count);
        Assert.False(sets.TryGet(0, out _));
        sets.Reset();
        int next = sets.Reserve(5);
        Assert.Equal(start, next);
        Assert.Equal(-1, sets.Room(next, 5).IndexOfAnyExcept(0UL));
    }

    // The loose variables of a term, worked out from its parts and kept for each term.
    private static HashSet<uint> Loose(ExprArena arena, ExprId term, Dictionary<uint, HashSet<uint>> known)
    {
        if (known.TryGetValue(term.Value, out HashSet<uint>? loose)) return loose;
        loose = [];
        void Part(ExprId part, bool bound)
        {
            foreach (uint v in Loose(arena, part, known))
                if (!bound) loose.Add(v);
                else if (v != 0) loose.Add(v - 1);
        }
        Node node = arena[term];
        switch (arena.Kind(term))
        {
            case ExprKind.BVar:
                loose.Add(node.A);
                break;
            case ExprKind.App:
                Part(arena.AppFn(term), false);
                Part(arena.AppArg(term), false);
                break;
            case ExprKind.Lam or ExprKind.ForallE:
                Part(new ExprId(node.A), false);
                Part(new ExprId(node.B), true);
                break;
            case ExprKind.LetE:
                Part(arena.LetType(term), false);
                Part(arena.LetValue(term), false);
                Part(arena.LetBody(term), true);
                break;
            case ExprKind.Proj:
                Part(arena.ProjExpr(term), false);
                break;
        }
        return known[term.Value] = loose;
    }

    /// <summary>
    /// Every variable of random open terms, those far past the 64th included, against sets worked out
    /// another way. A variable missing here would let two different environments pass for the same one.
    /// </summary>
    [Theory]
    [InlineData(11)]
    [InlineData(12)]
    [InlineData(13)]
    [InlineData(14)]
    public void The_set_of_a_term_is_exactly_its_loose_variables(int seed)
    {
        var random = new Random(seed);
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var checker = new ValueChecker(new TypeChecker(env, arena) { UseValueChecker = true }, env, arena, levels);
        Func<ExprId, uint, bool> uses = typeof(ValueChecker)
            .GetMethod("ExprUsesBVar", BindingFlags.Instance | BindingFlags.NonPublic)!
            .CreateDelegate<Func<ExprId, uint, bool>>(checker);
        var terms = new List<ExprId>();
        foreach (uint index in (uint[])[0, 1, 30, 31, 32, 62, 63, 64, 65, 126, 127, 128, 129, 191, 192, 200])
            terms.Add(arena.BVar(index));
        for (int i = 0; i < 400; i++)
        {
            ExprId a = terms[random.Next(terms.Count)], c = terms[random.Next(terms.Count)];
            ExprId b = terms[Math.Max(0, terms.Count - 1 - random.Next(12))];
            terms.Add(random.Next(5) switch
            {
                0 => arena.App(a, b),
                1 => arena.Lam(new NameId(1), a, b),
                2 => arena.Forall(new NameId(1), a, b),
                3 => arena.Let(new NameId(1), a, c, b),
                _ => arena.Proj(new NameId(1), 0, b),
            });
        }
        var known = new Dictionary<uint, HashSet<uint>>();
        int far = 0;
        // Newest first, so that the parts of a term are made while it is.
        for (int i = terms.Count - 1; i >= 0; i--)
        {
            HashSet<uint> loose = Loose(arena, terms[i], known);
            if (loose.Contains(128)) far++;
            for (uint v = 0; v < 260; v++) Assert.Equal(loose.Contains(v), uses(terms[i], v));
        }
        Assert.True(far > 20);
    }
}
#endif
