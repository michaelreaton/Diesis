using Xunit;

namespace Diesis.Tests;

public sealed class NameFormattingTests
{
    [Theory]
    [InlineData(new[] { "Nat" }, "Nat")]
    [InlineData(new[] { "Nat", "add", "_sunfold" }, "Nat.add._sunfold")]
    public void Format_joins_string_components_with_dots(string[] parts, string expected)
    {
        var names = new NameTable();
        Assert.Equal(expected, names.Format(names.FromParts(parts)));
    }

    [Fact]
    public void Format_writes_numeric_components_in_full()
    {
        var names = new NameTable();
        NameId n = names.Num(names.Str(default, "_private"), 0);
        n = names.Str(n, "Init");
        n = names.Num(n, 1234567890123L);
        n = names.Num(n, 9);
        Assert.Equal("_private.0.Init.1234567890123.9", names.Format(n));
        Assert.Equal("-9223372036854775808",
            names.Format(names.Num(default, long.MinValue)));
        Assert.Equal("7", names.Format(names.Num(default, 7)));
        Assert.Equal("[anonymous]", names.Format(default));
    }

#if DIESIS_V5
    [Fact]
    public void Numeric_components_are_independent_of_the_callers_negative_sign()
    {
        var previous = System.Globalization.CultureInfo.CurrentCulture;
        var custom = (System.Globalization.CultureInfo)previous.Clone();
        custom.NumberFormat.NegativeSign = "minus";
        try
        {
            System.Globalization.CultureInfo.CurrentCulture = custom;
            var names = new NameTable();
            Assert.Equal("n.-42", names.Format(names.Num(names.FromParts("n"), -42)));
        }
        finally
        {
            System.Globalization.CultureInfo.CurrentCulture = previous;
        }
    }
#endif
}
