// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// With several threads, one numbers the terms while the file is read, in a table made for as many terms as the file is thought
/// to have. A file whose last 64 KB have no term is only guessed at, by its size. If that was too many, the table had places to spare, all
/// with one and the same mark, and the last terms of the file, which get no number, were looked up there. So all of them were one term
/// to the checker, and it took the proof of one statement for a proof of another.
/// </summary>
public sealed class PlacesWithoutATermTests : IDisposable
{
    // Eight blocks of terms have numbers. Up to an eighth more places were kept, so with fewer blocks there were none.
    private const int Numbered = 1_398_102;

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-spare-").FullName;

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    /// <summary>
    /// <c>first x … = (x → x)</c> and <c>second x … = x</c>, for so many variables, and a proof of <c>first x … → second x …</c>
    /// that hands on what it is given. With it comes a proof of <c>∀ X, X</c>. In the file that is right, both say the same.
    /// </summary>
    private string Write(int variables, bool right)
    {
        var e = new ExportBuilder();
        e.BareVariables(Numbered);
        int prop = e.Sort(0), kind = prop, itself = e.Pi(e.Var(variables - 1), e.Var(variables)), first = itself, second = right ? itself : e.Var(variables - 1);
        for (int i = 0; i < variables; i++) (kind, first, second) = (e.Pi(prop, kind), e.Lam(prop, first), e.Lam(prop, second));
        e.Definition("first", kind, first).Definition("second", kind, second);

        int Said(string name, int binders) => e.App(e.Const(name), [.. Enumerable.Range(0, variables).Select(i => e.Var(variables - 1 - i + binders))]);
        int given = Said("first", 0), type = e.Pi(given, Said("second", 1)), proof = e.Lam(given, e.Var(0));
        for (int i = 0; i < variables; i++) (type, proof) = (e.Pi(prop, type), e.Lam(prop, proof));
        e.Theorem("bad", type, proof);
        if (!right)
        {
            int all = e.Pi(prop, e.Var(0));
            e.Theorem("boom", all, e.App(e.App(e.Const("bad"), [.. Enumerable.Repeat(all, variables)]), e.Lam(all, e.Var(0))));
        }

        // Names that nothing uses. They make the file as large as one of nine blocks, for which it is taken then.
        int next = e.Name("next");
        string path = Path.Combine(_dir, "spare.ndjson");
        using var file = new StreamWriter(path) { NewLine = "\n" };
        file.Write(e.Text);
        string longName = new('n', 1 << 20);
        for (int i = 0; i < 60; i++) file.WriteLine($$$"""{"in":{{{next + 1 + i}}},"str":{"pre":{{{next + i}}},"str":"{{{longName}}}"}}""");
        return path;
    }

    // One and two variables are looked up in two ways, and more in a third.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Terms_after_the_numbered_ones_are_not_taken_for_each_other(int variables)
    {
        (int exit, string text, _) = Cli.Run("--check-export", Write(variables, right: false), "--second", "off", "--jobs", "2");
        Assert.True(exit == 1, text);
        (exit, text, _) = Cli.Run("--check-export", Write(variables, right: true), "--second", "off", "--jobs", "2");
        Assert.True(exit == 0, text);
        Assert.DoesNotContain("Checking again on one thread.", text, StringComparison.Ordinal);
    }
}
