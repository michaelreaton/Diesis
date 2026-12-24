// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

public sealed class NameFormattingTests
{
    [Fact]
    public void Interning_preserves_full_components_and_ids_through_growth()
    {
        var table = new NameTable();
        NameId prefix = table.Str(default, "n");
        // The V5 numeric hash mixes the prefix seed into the low word.
        // These two distinct keys therefore start in the same bucket.
        NameId root = table.Num(default, 0);
        NameId nested = table.Num(prefix, 0x9E3779B1L);
        Assert.NotEqual(root, nested);
        var keys = new List<(NameId Prefix, string? Text, long Number)>();
        var ids = new List<NameId>();
        for (int i = 0; i < 4096; i++)
        {
            NameId parent = (i & 1) == 0 ? default : prefix;
            string text = (i / 2).ToString(System.Globalization.CultureInfo.InvariantCulture);
            long number = (i / 2L) << 32;
            keys.Add((parent, text, 0));
            ids.Add(table.Str(parent, text));
            keys.Add((parent, null, number));
            ids.Add(table.Num(parent, number));
        }

        Assert.Equal(ids.Count, new HashSet<NameId>(ids).Count);
        Assert.Equal(ids.Count + 3, table.Count);
        for (int i = keys.Count - 1; i >= 0; i--)
        {
            var (parent, text, number) = keys[i];
            Assert.True(table.TryDecompose(ids[i], out var p, out var s, out var n));
            Assert.Equal((parent, text, number), (p, s, n));
            Assert.Equal(ids[i], text is null ? table.Num(parent, number) : table.Str(parent, new string(text.AsSpan())));
        }
        Assert.Equal(root, table.Num(default, 0));
        Assert.Equal(nested, table.Num(prefix, 0x9E3779B1L));
        Assert.Equal(ids.Count + 3, table.Count);
    }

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
