// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A term notes which of its first 63 variables it reads, and with one bit that it reads a later one. Binders bring such a
/// variable near, and the bit stays: the term may read variable 1 then, and only that bit says that it reads anything.
/// Whoever takes the first bits for the whole truth loses the variable.
/// </summary>
public sealed class VariablesFromFarAwayTests : IDisposable
{
    // From so many terms on, a checker looks for copies of a loaded term with other variables. The function under test is asked for
    // only then. From three times as many on, the loaded terms have numbers, by which copies are found.
    private const int Described = 174_763, Numbered = 3 * Described;

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-far-").FullName;

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    /// <summary>
    /// <c>E</c> depends on a function of so many arguments. <c>r x y : E (fun _ … _ => x)</c>, and <c>h x y</c> takes one of these.
    /// So <c>h a b (r a b)</c> is right, and <c>h a b (r c b)</c> is not: the functions give a and c.
    /// </summary>
    private string Write(int binders, bool right, int terms)
    {
        var e = new ExportBuilder();
        int type = e.Sort(e.One), b = e.Const("B");
        e.Axiom("B", type).Axiom("a", b).Axiom("b", b).Axiom("c", b);
        int function = b, body = e.Var(binders + 1);
        for (int i = 0; i < binders; i++) (function, body) = (e.Pi(b, function), e.Lam(b, body));
        e.Axiom("E", e.Pi(function, type));
        int fact = e.App(e.Const("E"), body);
        e.Axiom("r", e.Pi(b, e.Pi(b, fact))).Axiom("h", e.Pi(b, e.Pi(b, e.Pi(fact, b))));
        int given = e.App(e.Const("r"), e.Const(right ? "a" : "c"), e.Const("b"));
        e.Definition("d", b, e.App(e.Const("h"), e.Const("a"), e.Const("b"), given));

        e.BareVariables(terms - e.Var(0));
        string path = Path.Combine(_dir, "far.ndjson");
        File.WriteAllText(path, e.Text);
        return path;
    }

    // On both sides of every number of variables at which a set is kept in another way.
    [Theory]
    [InlineData(1)]
    [InlineData(29)]
    [InlineData(30)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(60)]
    [InlineData(61)]
    [InlineData(62)]
    [InlineData(63)]
    [InlineData(64)]
    [InlineData(65)]
    [InlineData(100)]
    [InlineData(126)]
    [InlineData(127)]
    [InlineData(128)]
    [InlineData(129)]
    [InlineData(200)]
    public void A_function_keeps_a_variable_that_binders_brought_near(int binders)
    {
        foreach ((int terms, string jobs) in new[] { (Described, "1"), (Described, "3"), (Numbered, "3") })
        {
            Assert.Equal(0, Cli.Run("--check-export", Write(binders, right: true, terms), "--second", "off", "--jobs", jobs).Exit);
            Assert.Equal(1, Cli.Run("--check-export", Write(binders, right: false, terms), "--second", "off", "--jobs", jobs).Exit);
        }
    }
}
