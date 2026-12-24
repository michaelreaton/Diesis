// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// How a round is handed out: every declaration once, each thread upwards within a piece, no
/// thread idle while the last round has a piece to halve, and the earliest invalid declaration
/// always reached.
/// </summary>
public sealed class Round34RoundPiecesTests
{
    private static void OnThreads(int threads, Action<int> work)
    {
        Exception? failure = null;
        Thread[] all = [.. Enumerable.Range(0, threads).Select(t => new Thread(() =>
        {
            try { work(t); }
            catch (Exception ex) { Interlocked.CompareExchange(ref failure, ex, null); }
        }) { IsBackground = true })];
        foreach (Thread t in all) t.Start();
        foreach (Thread t in all) Assert.True(t.Join(TimeSpan.FromSeconds(60)), "A thread did not end.");
        Assert.Null(failure);
    }

    [Theory]
    [InlineData(0, 8, true, true)]
    [InlineData(1, 8, true, true)]
    [InlineData(9, 8, true, true)]
    [InlineData(20_011, 8, true, true)]
    [InlineData(20_011, 8, true, false)]
    [InlineData(20_011, 8, false, false)]
    [InlineData(20_011, 3, true, true)]
    [InlineData(20_011, 1, true, true)]
    public void Every_index_is_handed_out_once(int count, int threads, bool wholeShares, bool halve)
    {
        for (int seed = 0; seed < 5; seed++)
        {
            var pieces = new RoundPieces(count, threads, int.MaxValue, wholeShares, halve);
            var visits = new int[count];
            OnThreads(threads, t =>
            {
                var random = new Random(seed * 100 + t);
                while (pieces.TryTake(t, out int i))
                {
                    Interlocked.Increment(ref visits[i]);
                    // Some threads are far slower than others, so pieces are halved often.
                    if (random.Next(64) == 0) Thread.SpinWait(random.Next(1 + 4_000 * (t % 3)));
                }
                Assert.False(pieces.TryTake(t, out _));
            });
            Assert.All(visits, n => Assert.Equal(1, n));
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Only_a_round_that_halves_gives_a_late_piece_to_the_others(bool halve)
    {
        var pieces = new RoundPieces(800, 2, int.MaxValue, wholeShares: true, halve);
        Assert.True(pieces.TryTake(0, out int first));
        Assert.Equal(0, first);
        var second = new List<int>();
        while (pieces.TryTake(1, out int i)) second.Add(i);
        if (!halve)
        {
            // The first piece is a whole share, 400, and stays with its thread.
            Assert.Equal(Enumerable.Range(400, 400), second);
            for (int i = 1; i < 400; i++)
            {
                Assert.True(pieces.TryTake(0, out int next));
                Assert.Equal(i, next);
            }
        }
        else
        {
            Assert.Equal(Enumerable.Range(1, 799), second.Order());
            Assert.Equal(Enumerable.Range(400, 400), second.Take(400));
            Assert.Equal(200, second[400]);
        }
        Assert.False(pieces.TryTake(0, out _));
        Assert.False(pieces.TryTake(1, out _));
    }

    [Theory]
    [InlineData(true, true)]
    [InlineData(true, false)]
    [InlineData(false, false)]
    public void The_earliest_invalid_declaration_is_reached_though_no_later_check_ends(bool wholeShares, bool halve)
    {
        const int count = 3_000, threads = 8;
        var random = new Random(34);
        for (int round = 0; round < 60; round++)
        {
            int invalid = random.Next(count);
            var pieces = new RoundPieces(count, threads, int.MaxValue, wholeShares, halve);
            using var stop = new ManualResetEventSlim();
            OnThreads(threads, t =>
            {
                while (!stop.IsSet && pieces.TryTake(t, out int i))
                {
                    if (i == invalid) stop.Set();
                    // A later check may run on without end until another thread stops it.
                    else if (i > invalid) Assert.True(stop.Wait(TimeSpan.FromSeconds(30)), $"Never reached {invalid}.");
                    else if ((i & 63) == 0) Thread.Yield();
                }
            });
            Assert.True(stop.IsSet);
        }
    }

    [Fact]
    public void A_limit_on_a_piece_is_kept()
    {
        var pieces = new RoundPieces(1_000, 2, 16, wholeShares: false, halve: false);
        Assert.True(pieces.TryTake(0, out int a));
        Assert.True(pieces.TryTake(1, out int b));
        Assert.Equal(0, a);
        Assert.Equal(16, b);
    }
}
