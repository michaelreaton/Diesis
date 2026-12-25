// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Numerics;
using Diesis.Cli;
using Diesis.Load;
using Diesis.Tests.Rulebook;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A numeric component of a name is any natural number in Lean. One of 2^63 or more is told from
/// every other number, and from a string of the same digits, wherever names are compared.
/// </summary>
public sealed class LargeNameNumberTests(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    protected override bool UseValueChecker => true;

    private const string Two63 = "9223372036854775808", Two64 = "18446744073709551616";

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-large-names-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    private string Theorems(string file, params string[] names)
    {
        var book = new Book(LeanProfile.Version);
        TLocal p = T.Local("p", T.Prop), h = T.Local("h", p);
        foreach (string name in names) book.Thm(name, T.Pi(p, T.Arrow(p, p)), T.Lam([p, h], h));
        string path = Path.Combine(_dir, file);
        File.WriteAllText(path, book.Text);
        return path;
    }

    [Fact]
    public void A_large_number_is_one_name_and_reads_back_from_its_text()
    {
        var names = new NameTable();
        NameId a = names.Str(default, "a");
        NameId large = names.Num(a, BigInteger.Parse(Two63));

        Assert.Equal(large, names.Num(a, BigInteger.Parse(Two63)));
        Assert.Equal(6, new[]
        {
            large, names.Num(a, BigInteger.Parse(Two64)), names.Num(a, 0), names.Num(a, -1), names.Num(a, long.MinValue), names.Str(a, Two63),
        }.Distinct().Count());
        Assert.Equal(names.Num(a, long.MaxValue), names.Num(a, new BigInteger(long.MaxValue)));
        Assert.Throws<ArgumentOutOfRangeException>(() => names.Num(a, BigInteger.MinusOne));

        Assert.Equal("a." + Two63, names.Format(large));
        Assert.Equal("a." + Two63, LeanName.Format(names, large));
        Assert.Equal("a.«" + Two63 + "»", LeanName.Format(names, names.Str(a, Two63)));
        Assert.True(LeanName.TryParse(names, "a." + Two63, out NameId read));
        Assert.Equal(large, read);

        Assert.True(names.TryDecompose(large, out NameId prefix, out string? text, out long number));
        Assert.Equal((a, null, -1L), (prefix, text, number));
        Assert.True(names.TryGetLargeNumber(large, out string digits));
        Assert.Equal(Two63, digits);
        Assert.False(names.TryGetLargeNumber(names.Str(a, Two63), out _));
        Assert.False(names.TryGetLargeNumber(names.Num(a, 1), out _));
    }

    [Fact]
    public void Every_such_name_has_its_own_fingerprint()
    {
        string path = Theorems("names.ndjson", "a.#" + Two63, "a.#" + Two64, "a." + Two63, "a.#0", "a.#1", "a.#9223372036854775807");
        ExportFile file = ExportReader.ReadFile(path);
        var fingerprinter = new Fingerprinter(file);

        Assert.Equal(6, file.Declarations.Select(fingerprinter.OfDeclaration).Distinct().Count());
    }

    [Fact]
    public void A_comparison_of_two_exports_tells_them_apart()
    {
        string old = Theorems("old.ndjson", "a.#" + Two63, "a.#" + Two64), changed = Theorems("new.ndjson", "a.#" + Two63, "a." + Two64);

        // Names with a number are Lean's own helpers, which a comparison leaves out unless asked for all.
        Assert.Equal(CheckExport.ExitAccepted, Cli.RunWithKernel(UseValueChecker, "--compare", old, old, "--all-theorems").Exit);
        (int exit, string output, _) = Cli.RunWithKernel(UseValueChecker, "--compare", old, changed, "--all-theorems");
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("a." + Two64, output, StringComparison.Ordinal);
    }
}
