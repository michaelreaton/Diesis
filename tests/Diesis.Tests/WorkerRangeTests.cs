// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

public sealed class WorkerRangeTests
{
    [Theory]
    [InlineData(1)]
    [InlineData(16)]
    [InlineData(int.MaxValue)]
    public void Workers_claim_every_declaration_once_in_increasing_ranges(int maxChunk)
    {
        const int jobs = 8;
        var visits = new int[65_537];
        int next = 0;
        Parallel.For(0, jobs, worker =>
        {
            int lastEnd = 0;
            while (CheckExport.TryClaimRange(ref next, visits.Length, jobs, maxChunk, out int start, out int end))
            {
                Assert.InRange(start, lastEnd, visits.Length - 1);
                Assert.InRange(end, start + 1, visits.Length);
                Assert.InRange(end - start, 1, maxChunk);
                for (int i = start; i < end; i++)
                    Interlocked.Increment(ref visits[i]);
                lastEnd = end;
            }
        });

        Assert.Equal(visits.Length, next);
        Assert.All(visits, count => Assert.Equal(1, count));
    }

    [Fact]
    public void A_large_round_tapers_to_single_claims_without_passing_the_end()
    {
        const int count = int.MaxValue;
        int next = 0;
        Assert.True(CheckExport.TryClaimRange(ref next, count, 8, int.MaxValue, out int first, out int end));
        Assert.Equal(0, first);
        Assert.Equal(count / 32, end);
        Assert.Equal(end, next);

        next = count - 1;
        Assert.True(CheckExport.TryClaimRange(ref next, count, int.MaxValue, int.MaxValue, out int last, out end));
        Assert.Equal(count - 1, last);
        Assert.Equal(count, end);
        Assert.False(CheckExport.TryClaimRange(ref next, count, 8, int.MaxValue, out _, out _));
        Assert.Equal(count, next);
    }
}
