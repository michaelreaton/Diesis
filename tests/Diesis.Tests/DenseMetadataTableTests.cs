// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The tables of constructors, recursors and structures answer the same for a name whatever
/// the order the names were entered in.
/// </summary>
/// <remarks>
/// Each table is an array indexed by name, for the names it reaches, beside a dictionary that
/// holds every name. A name beyond the array when it is entered is in the dictionary alone;
/// when the array later grows past it, a lookup reads the array and must find it there.
/// </remarks>
public sealed class DenseMetadataTableTests
{
    [Fact]
    public void A_structure_entered_beyond_the_table_is_still_found_after_the_table_grows_past_it()
    {
        var env = new Env();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var tc = new TypeChecker(env, arena);

        tc.RegisterStructure(new NameId(100_000), new NameId(100_001), supportsEta: true);
        Assert.True(tc.TryStructureConstructor(new NameId(100_000), out _));
        tc.RegisterStructure(new NameId(60_000), new NameId(60_001), supportsEta: false);
        tc.RegisterStructure(new NameId(200_000), new NameId(200_001), supportsEta: true);

        Assert.True(tc.TryStructureConstructor(new NameId(200_000), out NameId last));
        Assert.Equal(new NameId(200_001), last);
        Assert.True(tc.TryStructureConstructor(new NameId(100_000), out NameId first));
        Assert.Equal(new NameId(100_001), first);
        Assert.True(tc.TryEtaStructureConstructor(new NameId(100_000), out NameId eta));
        Assert.Equal(new NameId(100_001), eta);
        Assert.True(tc.TryStructureConstructor(new NameId(60_000), out _));
        Assert.False(tc.TryEtaStructureConstructor(new NameId(60_000), out _));
        Assert.False(tc.TryStructureConstructor(new NameId(100_002), out _));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_family_entered_beyond_the_tables_keeps_its_constructor_and_recursor_after_they_grow(bool useValueChecker)
    {
        var env = new Env();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var tc = new TypeChecker(env, arena) { UseValueChecker = useValueChecker };
        tc.MotiveUniverse = new NameId(7);
        ExprId type = arena.Sort(levels.Literal(1));

        void Admit(int id)
        {
            var family = new NameId(id);
            tc.AddInductive(
                new InductiveDecl(family, [], type, 0, 0,
                    [new ConstructorDecl(new NameId(id + 1), arena.Const(family, []))]),
                new NameId(id + 2));
        }

        Admit(100_000);
        Assert.NotNull(tc.FindConstructor(new NameId(100_001)));
        Assert.NotNull(tc.FindRecursor(new NameId(100_002)));
        Admit(60_000);
        Admit(200_000);

        Assert.NotNull(tc.FindConstructor(new NameId(200_001)));
        Assert.NotNull(tc.FindRecursor(new NameId(200_002)));
        Assert.NotNull(tc.FindConstructor(new NameId(60_001)));
        Assert.NotNull(tc.FindRecursor(new NameId(60_002)));
        Assert.NotNull(tc.FindConstructor(new NameId(100_001)));
        Assert.NotNull(tc.FindRecursor(new NameId(100_002)));
        Assert.Null(tc.FindConstructor(new NameId(100_002)));
        Assert.Null(tc.FindRecursor(new NameId(100_001)));
    }

    /// <summary>
    /// A lookup below a table's length reads the table alone, so a table must take every name
    /// below its length, at every length it can have. Four times the longest length does not
    /// fit in 32 bits.
    /// </summary>
    [Fact]
    public void A_table_takes_every_name_below_its_length_at_every_length()
    {
        for (int length = 1024; length > 0 && length <= 1 << 29; length <<= 1)
        {
            Assert.True(TypeChecker.DenseTableTakes(0, length), $"name 0, length {length}");
            Assert.True(TypeChecker.DenseTableTakes(70_000 < length ? 70_000 : length - 1, length), $"length {length}");
            Assert.True(TypeChecker.DenseTableTakes(length - 1, length), $"last name, length {length}");
        }

        // What a table does not take: a name at or past 2^29, a negative one, and one beyond
        // both 65,536 and four times the length.
        Assert.False(TypeChecker.DenseTableTakes(1 << 29, 1 << 29));
        Assert.False(TypeChecker.DenseTableTakes(-1, 1024));
        Assert.True(TypeChecker.DenseTableTakes(65_535, 1024));
        Assert.False(TypeChecker.DenseTableTakes(65_536, 1024));
        Assert.True(TypeChecker.DenseTableTakes(131_071, 32_768));
        Assert.False(TypeChecker.DenseTableTakes(131_072, 32_768));
    }
}
