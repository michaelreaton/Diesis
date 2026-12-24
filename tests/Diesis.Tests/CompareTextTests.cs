// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Cli.Compare;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>The parts of <c>--compare</c> that read and write terms, on terms built here.</summary>
public sealed class CompareTextTests
{
    private readonly NameTable _names = new();
    private readonly LevelArena _levels = new();
    private readonly ExprArena _a;

    public CompareTextTests() => _a = new ExprArena(_levels);

    private ExprId Prop => _a.Sort(LevelArena.Zero);

    private ExprId Const(params string[] parts) => _a.Const(_names.FromParts(parts), []);

    private ExprId Apply(ExprId f, params ExprId[] args)
    {
        foreach (ExprId x in args) f = _a.App(f, x);
        return f;
    }

    private ExportSide Side(params ExportedDeclaration[] declarations)
        => new(new ExportFile(new ExportMetadata("", "", "", "", ""), _names, _levels, _a, [.. declarations]), new StructuralNumbers());

    private string Text(ExprId e, int width = 200, bool full = false) => new TermText(Side(), width).Write(e, new Scope(), full).Text;

    [Fact]
    public void Two_variables_of_one_name_are_told_apart()
    {
        NameId x = _names.FromParts("x");
        ExprId outer = _a.Lam(x, Prop, _a.Lam(x, Prop, _a.BVar(1))), inner = _a.Lam(x, Prop, _a.Lam(x, Prop, _a.BVar(0)));

        Assert.Equal("fun x x_1 => x", Text(outer));
        Assert.Equal("fun x x_1 => x_1", Text(inner));
        Assert.Equal("fun (x : Prop) (x_1 : Prop) => x_1", Text(inner, full: true));
    }

    [Fact]
    public void Operators_are_grouped_as_they_bind()
    {
        ExprId p = Const("p"), q = Const("q"), and = Const("And"), or = Const("Or"), not = Const("Not");

        Assert.Equal("p ∧ q ∨ p", Text(Apply(or, Apply(and, p, q), p)));
        Assert.Equal("p ∧ (q ∨ p)", Text(Apply(and, p, Apply(or, q, p))));
        Assert.Equal("(p ∧ q) ∧ p", Text(Apply(and, Apply(and, p, q), p)));
        Assert.Equal("¬(p ∧ q)", Text(Apply(not, Apply(and, p, q))));
        Assert.Equal("(p → q) → p", Text(_a.Forall(NameId.Anonymous, _a.Forall(NameId.Anonymous, p, q), p)));
        Assert.Equal("∃ x, x", Text(Apply(Const("Exists"), Prop, _a.Lam(_names.FromParts("x"), Prop, _a.BVar(0)))));
        // Too few arguments for the operator, so it is a function like any other.
        Assert.Equal("And p", Text(Apply(and, p)));
    }

    [Fact]
    public void Universes_and_literals_read_as_in_Lean()
    {
        LevelId u = _levels.Param(_names.FromParts("u"));
        Assert.Equal("Prop", Text(Prop));
        Assert.Equal("Type", Text(_a.Sort(_levels.Succ(LevelArena.Zero))));
        Assert.Equal("Type u", Text(_a.Sort(_levels.Succ(u))));
        Assert.Equal("Sort (max u 2)", Text(_a.Sort(_levels.Max(u, _levels.Succ(_levels.Succ(LevelArena.Zero))))));
        Assert.Equal("\"a\\\"b\\n\\u{1B}\"", Text(_a.StrLit("a\"b\n\u001b")));
        Assert.Equal("<a number of 100001 bits>", Text(_a.NatLit(System.Numerics.BigInteger.One << 100_000)));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Deep_terms_of_every_shape_are_numbered_and_cut(bool full)
    {
        const int Depth = 300_000;
        NameId x = _names.FromParts("x");
        ExprId c = Const("c"), left = c, right = c, lam = c, pi = c, domain = c, let = c, proj = c;
        LevelId level = _levels.Param(x);
        for (int i = 0; i < Depth; i++)
        {
            left = _a.App(left, c);
            right = _a.App(c, right);
            lam = _a.Lam(x, Prop, lam);
            pi = _a.Forall(x, Prop, pi);
            domain = _a.Forall(x, domain, Prop);
            let = _a.Let(x, Prop, c, let);
            proj = _a.Proj(x, 0, proj);
        }
        var numbers = new HashSet<int>();
        ExportSide side = Side();
        foreach (ExprId e in (ExprId[])[left, right, lam, pi, domain, let, proj])
        {
            Assert.True(numbers.Add(side.TermNumber(e)));
            Assert.InRange(new TermText(side, 50).Write(e, new Scope(), full).Text.Length, 1, 51);
            // Far more than the stack of a test thread holds.
            Assert.NotEmpty(new TermText(side, int.MaxValue / 8).Write(e, new Scope(), full).Text);
        }
    }

    [Fact]
    public void Numbers_agree_across_exports_exactly_when_the_terms_do()
    {
        var numbers = new StructuralNumbers();
        (ExportSide Side, ExprId[] Terms) Build(bool reversed)
        {
            NameTable names = new();
            LevelArena levels = new();
            var a = new ExprArena(levels);
            // Other names first, so that the two files number everything differently.
            if (reversed) { names.FromParts("z", "y"); a.NatLit(7); }
            ExprId Named(params string[] parts) => a.Const(names.FromParts(parts), []);
            ExprId sort = a.Sort(levels.Succ(LevelArena.Zero));
            ExprId[] terms =
            [
                Named("a", "b"), Named("a.b"), a.Const(names.Num(names.FromParts("a"), 1), []), Named("a", "1"),
                a.NatLit(5), a.NatLit(new System.Numerics.BigInteger(5) << 80), a.StrLit("5"), sort, a.BVar(0), a.BVar(5),
                a.Lam(names.FromParts(reversed ? "p" : "q"), sort, a.BVar(0)),
                a.Forall(names.FromParts(reversed ? "p" : "q"), sort, a.BVar(0)),
                a.Let(NameId.Anonymous, sort, sort, a.BVar(0)),
                a.Proj(names.FromParts("a"), 0, a.BVar(0)), a.Proj(names.FromParts("a"), 1, a.BVar(0)),
                a.App(a.App(sort, a.BVar(0)), sort), a.App(sort, a.App(a.BVar(0), sort)),
            ];
            return (new ExportSide(new ExportFile(new ExportMetadata("", "", "", "", ""), names, levels, a, []), numbers), terms);
        }
        (ExportSide one, ExprId[] first) = Build(false);
        (ExportSide two, ExprId[] second) = Build(true);

        for (int i = 0; i < first.Length; i++)
            for (int j = 0; j < second.Length; j++)
                Assert.Equal(i == j, one.TermNumber(first[i]) == two.TermNumber(second[j]));
    }

    [Theory]
    [InlineData(true, "foo", "_proof_1")]
    [InlineData(true, "_private", "M", "foo")]
    [InlineData(true, "foo", "eq_12")]
    [InlineData(true, "foo", "match_1")]
    [InlineData(false, "foo", "eq_of_match")]
    [InlineData(false, "foo", "eq_")]
    [InlineData(false, "eq_1", "foo")]
    [InlineData(false, "foo")]
    public void Generated_names_are_told_from_written_ones(bool helper, params string[] parts)
        => Assert.Equal(helper, ComparisonReport.IsHelper(_names, _names.FromParts(parts)));

    [Theory]
    [InlineData("a ∀ α ≤ «b» 𝔸", "a ∀ α ≤ «b» 𝔸")]
    [InlineData("a\tb\r\n", "a\\u{9}b\\u{D}\\u{A}")]
    [InlineData("\u009b31m", "\\u{9B}31m")]
    [InlineData("\u200bx\u2028", "\\u{200B}x\\u{2028}")]
    public void Text_that_could_disturb_a_terminal_is_escaped(string text, string expected)
        => Assert.Equal(expected, SafeText.Of(text));

    // An attribute cannot carry half a character, so this is no case of the theory above.
    [Fact]
    public void Half_a_character_is_escaped() => Assert.Equal("\\u{D800}x", SafeText.Of("\ud800x"));

    [Fact]
    public void Cutting_does_not_split_a_character()
    {
        Assert.Equal("a…", SafeText.Cut("a𝔸b", 2));
        Assert.Equal("a𝔸b", SafeText.Cut("a𝔸b", 4));
    }
}
