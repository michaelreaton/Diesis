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
}
