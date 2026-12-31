// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

public sealed class DelayedSupportTests
{
    [Fact]
    public void Ordinary_append_then_cursor_preserves_previous_blocks_wide_mask()
    {
        const int block = 1 << 18;
        var arena = new ExprArena(new LevelArena(), blockShift: 18);
        arena.BeginBulkLoad(expectedNodes: 17 * block);
        ExprId wide = arena.BVar(31);
        for (int i = 1; i <= block; i++) arena.BVar(0);
        // The ordinary append entered block one before the reader acquired
        // its cursor. Reacquiring must not change block zero's packed size.
        Assert.NotNull(arena.GetBulkCursor().CurNodes);
        for (int i = block + 1; i <= 16 * block; i++) arena.BVar(0);
        arena.EndBulkLoad();
        Assert.Equal(1u << 31, arena.SupportMask(wide));
        Assert.Equal(1u, arena.SupportMask(Nth(block)));
    }
}
