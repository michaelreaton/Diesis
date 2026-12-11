using Diesis;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The substitution memo is emptied by advancing a stamp rather than by erasing slots, so the
/// ways to get it wrong are an entry that is still visible after <see cref="TraversalMemo.Clear"/>
/// and an entry from before the clear that growing the table brings back.
/// </summary>
public sealed class TraversalMemoTests
{
    private static ExprId Id(uint v) => new(v);

    [Fact]
    public void Entries_are_found_under_their_node_and_depth_only()
    {
        var memo = new TraversalMemo();
        memo.Set(Id(7), 0, Id(70));
        memo.Set(Id(7), 1, Id(71));

        Assert.True(memo.TryGetValue(Id(7), 0, out ExprId at0));
        Assert.Equal(Id(70), at0);
        Assert.True(memo.TryGetValue(Id(7), 1, out ExprId at1));
        Assert.Equal(Id(71), at1);
        Assert.False(memo.TryGetValue(Id(7), 2, out _));
        Assert.False(memo.TryGetValue(Id(8), 0, out _));

        memo.Set(Id(7), 0, Id(99));
        Assert.True(memo.TryGetValue(Id(7), 0, out ExprId replaced));
        Assert.Equal(Id(99), replaced);
        Assert.Equal(2, memo.Count);
    }

    [Fact]
    public void Clear_forgets_every_entry()
    {
        var memo = new TraversalMemo();
        for (uint i = 0; i < 5; i++) memo.Set(Id(i), 0, Id(i + 100));

        memo.Clear();

        Assert.Equal(0, memo.Count);
        for (uint i = 0; i < 5; i++) Assert.False(memo.TryGetValue(Id(i), 0, out _));

        memo.Set(Id(3), 0, Id(300));
        Assert.True(memo.TryGetValue(Id(3), 0, out ExprId v));
        Assert.Equal(Id(300), v);
        Assert.False(memo.TryGetValue(Id(2), 0, out _));
    }

    [Fact]
    public void Growing_keeps_live_entries_and_does_not_revive_cleared_ones()
    {
        var memo = new TraversalMemo();
        int slots = memo.Slots;
        for (uint i = 0; i < 4; i++) memo.Set(Id(i), 0, Id(i + 100));
        memo.Clear();

        // Enough entries to force several doublings.
        for (uint i = 1000; i < 1000 + (uint)slots * 8; i++) memo.Set(Id(i), 1, Id(i + 1));

        Assert.True(memo.Slots > slots);
        for (uint i = 0; i < 4; i++) Assert.False(memo.TryGetValue(Id(i), 0, out _));
        for (uint i = 1000; i < 1000 + (uint)slots * 8; i++)
        {
            Assert.True(memo.TryGetValue(Id(i), 1, out ExprId v));
            Assert.Equal(Id(i + 1), v);
        }
    }

    [Fact]
    public void Clearing_a_grown_table_does_not_shrink_it_and_leaves_it_usable()
    {
        var memo = new TraversalMemo();
        for (uint i = 0; i < 10_000; i++) memo.Set(Id(i), 0, Id(i));
        int grown = memo.Slots;

        for (int round = 0; round < 1_000; round++)
        {
            memo.Clear();
            memo.Set(Id((uint)round), 0, Id(5));
            Assert.True(memo.TryGetValue(Id((uint)round), 0, out ExprId v));
            Assert.Equal(Id(5), v);
            Assert.False(memo.TryGetValue(Id((uint)round + 1), 0, out _));
            Assert.Equal(1, memo.Count);
        }

        Assert.Equal(grown, memo.Slots);
    }
}
