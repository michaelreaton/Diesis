// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis;
using Xunit;

namespace Diesis.Tests;

public sealed class LargePagesTests
{
    [Theory]
    [InlineData(1)]
    [InlineData(4_096)]
    [InlineData(1 << 20)]
    [InlineData((1 << 22) + 3)]
    public void Arrays_are_zeroed_and_exactly_as_long_as_asked_even_after_reuse(int length)
    {
        // The intern table relies on a new array reading zero everywhere: a nonzero slot is a
        // term id, and a stale one would make the arena answer with a term it never built.
        // Filled arrays are dropped and collected first, so that memory the pinned heap hands
        // out again is what the next allocation would get if it were not cleared.
        for (int round = 0; round < 3; round++)
        {
            uint[] filled = LargePages.Allocate<uint>(length);
            Array.Fill(filled, 0xDEADBEEFu);
            filled = null!;
            GC.Collect();
            GC.WaitForPendingFinalizers();

            uint[] fresh = LargePages.Allocate<uint>(length);
            Assert.Equal(length, fresh.Length);
            Assert.True(Array.TrueForAll(fresh, v => v == 0));
        }
    }
}
