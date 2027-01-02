// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

public sealed class ReaderTests
{
    internal const string Header =
        """{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"abc","version":"4.33.0-rc1"}}}""";

    /// <summary>The header of the format in which an inductive type states what it allows.</summary>
    internal const string Header32 =
        """{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"githash":"abc","version":"4.38.0-rc1"}}}""";

    internal static ExportFile Read(params string[] lines)
    {
        string text = string.Join('\n', lines);
        using var ms = new MemoryStream(Encoding.UTF8.GetBytes(text));
        return new ExportReader().Read(ms);
    }

    internal static ExportFormatException ReadExpectingError(params string[] lines)
    {
        string text = string.Join('\n', lines);
        using var ms = new MemoryStream(Encoding.UTF8.GetBytes(text));
        return Assert.Throws<ExportFormatException>(() => new ExportReader().Read(ms));
    }

    [Fact]
    public void Reads_the_metadata_header()
    {
        ExportFile f = Read(Header);
        Assert.Equal("lean4export", f.Metadata.ExporterName);
        Assert.Equal("3.1.0", f.Metadata.FormatVersion);
        Assert.Equal("4.33.0-rc1", f.Metadata.LeanVersion);
        Assert.Equal("abc", f.Metadata.LeanGitHash);
    }

    [Fact]
    public void Names_build_hierarchically_with_index_zero_implicitly_anonymous()
    {
        ExportFile f = Read(
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":2,"str":{"pre":1,"str":"succ"}}""",
            """{"in":3,"num":{"pre":1,"i":7}}""");

        // Index 0 is the anonymous root and is never declared by a record.
        Assert.Equal("Nat.succ", f.Names.Format(new NameId(f.Names.Count - 2)));
        Assert.Equal("Nat.7", f.Names.Format(new NameId(f.Names.Count - 1)));
    }

    [Fact]
    public void Levels_build_with_index_zero_implicitly_zero()
    {
        ExportFile f = Read(
            Header,
            """{"in":1,"str":{"pre":0,"str":"u"}}""",
            """{"il":1,"succ":0}""",
            """{"il":2,"param":1}""",
            """{"il":3,"max":[1,2]}""",
            """{"il":4,"imax":[2,1]}""");

        // Zero is implicit at index 0; succ 0 is the literal 1.
        Assert.True(f.Levels.Leq(LevelArena.Zero, f.Levels.Literal(1)));
        Assert.True(f.Levels.Count > 4);
    }

    [Fact]
    public void Expressions_of_every_kind_round_trip()
    {
        ExportFile f = Read(
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":2,"str":{"pre":0,"str":"x"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",                                                        // Type 0
            """{"ie":1,"const":{"name":1,"us":[]}}""",                                      // Nat
            """{"ie":2,"bvar":0}""",
            """{"ie":3,"app":{"fn":1,"arg":2}}""",
            """{"ie":4,"lam":{"binderInfo":"default","body":3,"name":2,"type":1}}""",
            """{"ie":5,"forallE":{"binderInfo":"implicit","body":3,"name":2,"type":1}}""",
            """{"ie":6,"letE":{"body":3,"name":2,"nondep":false,"type":1,"value":1}}""",
            """{"ie":7,"proj":{"idx":0,"struct":1,"typeName":1}}""",
            """{"ie":8,"natVal":"123"}""",
            """{"ie":9,"strVal":"hi"}""");

        ExprArena a = f.Exprs;
        Assert.Equal(ExprKind.Sort, a.Kind(Nth(0)));
        Assert.Equal(ExprKind.Const, a.Kind(Nth(1)));
        Assert.Equal(ExprKind.BVar, a.Kind(Nth(2)));
        Assert.Equal(ExprKind.App, a.Kind(Nth(3)));
        Assert.Equal(ExprKind.Lam, a.Kind(Nth(4)));
        Assert.Equal(ExprKind.ForallE, a.Kind(Nth(5)));
        Assert.Equal(BinderInfo.Implicit, a.Binder(Nth(5)));
        Assert.Equal(ExprKind.LetE, a.Kind(Nth(6)));
        Assert.Equal(ExprKind.Proj, a.Kind(Nth(7)));
        Assert.Equal(ExprKind.Lit, a.Kind(Nth(8)));
        Assert.Equal(123ul, a.Literal(Nth(8)).Small);
        Assert.Equal("hi", a.Literal(Nth(9)).Str);
    }

    [Fact]
    public void Compact_and_reordered_application_records_build_the_same_term()
    {
        ExportFile f = Read(
            Header,
            """{"ie":0,"sort":0}""",
            """{"ie":1,"bvar":0}""",
            """{"app":{"arg":1,"fn":0},"ie":2}""",
            """{ "ie": 3, "app": { "fn": 0, "arg": 1 } }""",
            """{"app":{"arg":3,"fn":2},"ie":4}""");

        ExprArena a = f.Exprs;
        ExprId expected = Nth(2);
        Assert.Equal(Nth(0), a.AppFn(expected));
        Assert.Equal(Nth(1), a.AppArg(expected));
        Assert.Equal(expected, a.AppFn(Nth(3)));
        Assert.Equal(expected, a.AppArg(Nth(3)));
    }

    [Theory]
    [InlineData("""{"app":{"arg":00,"fn":0},"ie":1}""", ExportErrorCode.MalformedJson)]
    [InlineData("""{"app":{"arg":0,"fn":+0},"ie":1}""", ExportErrorCode.MalformedJson)]
    [InlineData("""{"app":{"arg":0,"fn":0},"ie":2147483648}""", ExportErrorCode.IndexOutOfRange)]
    [InlineData("""{"app":{"arg":1,"fn":0},"ie":1}""", ExportErrorCode.ForwardReference)]
    [InlineData("""{"app":{"arg":0,"fn":0},"ie":0}""", ExportErrorCode.DuplicateIndex)]
    [InlineData("""{"app":{"arg":0,"fn":0},"ie":1} x""", ExportErrorCode.MalformedJson)]
    [InlineData("""{"app":{"arg":0,"fn":0},"ie":1}{"ie":2,"sort":0}""", ExportErrorCode.MalformedJson)]
    public void Compact_application_errors_keep_the_readers_validation(string record, object expected)
    {
        ExportFormatException ex = ReadExpectingError(Header, """{"ie":0,"sort":0}""", record);
        Assert.Equal((ExportErrorCode)expected, ex.Code);
    }

    [Theory]
    [InlineData("""{"in":1,"str":{"pre":0,"str":"A"}} x""")]
    [InlineData("""{"il":1,"succ":0} x""")]
    [InlineData("""{"ie":0,"sort":0} x""")]
    [InlineData("""{"ie":0,"sort":0}{"ie":1,"sort":0}""")]
    [InlineData("""{"ie":0,"sort":0},""")]
    [InlineData("""{"ie":0,"sort":0}}""")]
    public void Bytes_after_a_complete_record_are_refused(string record)
    {
        ExportFormatException ex = ReadExpectingError(Header, record);
        Assert.Equal(ExportErrorCode.MalformedJson, ex.Code);
    }

    [Fact]
    public void Bytes_after_a_complete_declaration_are_refused()
    {
        ExportFormatException ex = ReadExpectingError(
            Header,
            """{"in":1,"str":{"pre":0,"str":"A"}}""",
            """{"ie":0,"sort":0}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}} trailing""");
        Assert.Equal(ExportErrorCode.MalformedJson, ex.Code);
    }

    [Fact]
    public void Bytes_after_the_meta_record_are_refused()
    {
        ExportFormatException ex = ReadExpectingError(Header + " x");
        Assert.Equal(ExportErrorCode.MalformedJson, ex.Code);
    }

    [Fact]
    public void White_space_after_a_complete_record_is_accepted()
    {
        ExportFile f = Read(Header + " ", """{"ie":0,"sort":0}  """, "{\"ie\":1,\"bvar\":0}\t\r");
        Assert.Equal(ExprKind.Sort, f.Exprs.Kind(Nth(0)));
        Assert.Equal(ExprKind.BVar, f.Exprs.Kind(Nth(1)));
    }

    [Fact]
    public void Nat_literals_beyond_a_machine_word_survive()
    {
        // Nat literals are strings in the format precisely because they are unbounded.
        string huge = System.Numerics.BigInteger.Pow(2, 300).ToString();
        ExportFile f = Read(Header, $$"""{"ie":0,"natVal":"{{huge}}"}""");

        LiteralValue lit = f.Exprs.Literal(Nth(0));
        Assert.True(lit.IsBig);
        Assert.Equal(System.Numerics.BigInteger.Parse(huge), lit.AsBigInteger());
    }

    [Fact]
    public void Mdata_is_stripped_rather_than_represented()
    {
        // Metadata has no kernel meaning, so the wrapper collapses to its payload.
        ExportFile f = Read(
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"ie":0,"const":{"name":1,"us":[]}}""",
            """{"ie":1,"mdata":{"data":{"foo":"bar"},"expr":0}}""");

        Assert.Equal(Nth(0), f.Exprs.Const(new NameId(1), ReadOnlySpan<LevelId>.Empty));
        Assert.Equal(ExprKind.Const, f.Exprs.Kind(Nth(0)));
    }

    /// <summary>
    /// The reader decodes each distinct property name once and keeps it in a small table
    /// indexed by a hash of its bytes. "pre" and "name" share a slot, and "app" and
    /// "inductive" another, so alternating them shows that a slot is trusted only when its
    /// bytes match; an escaped name is the same name.
    /// </summary>
    [Fact]
    public void Property_names_that_share_a_decoding_slot_stay_distinct()
    {
        ExportFile f = Read(
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"ie":0,"const":{"name":1,"us":[]}}""",
            """{"in":2,"str":{"pre":1,"str":"succ"}}""",
            """{"ie":1,"const":{"name":2,"us":[]}}""",
            """{"ie":2,"\u0061pp":{"fn":1,"arg":0}}""",
            """{"ie":3,"app":{"fn":1,"arg":2}}""");

        ExprArena a = f.Exprs;
        Assert.Equal("Nat.succ", f.Names.Format(a.ConstName(Nth(1))));
        Assert.Equal(a.App(Nth(1), Nth(0)), Nth(2));
        Assert.Equal(a.App(Nth(1), Nth(2)), Nth(3));
    }

    [Fact]
    public void Declarations_of_every_kind_are_read()
    {
        ExportFile f = Read(
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":2,"str":{"pre":0,"str":"u"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"def":{"all":[1],"hints":"abbrev","levelParams":[2],"name":1,"safety":"safe","type":0,"value":1}}""",
            """{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}""",
            """{"opaque":{"all":[1],"isUnsafe":false,"levelParams":[],"name":1,"type":0,"value":1}}""",
            """{"quot":{"kind":"lift","levelParams":[2],"name":1,"type":0}}""");

        Assert.Equal(5, f.Declarations.Count);
        Assert.IsType<ExportedAxiom>(f.Declarations[0]);

        var def = Assert.IsType<ExportedDefinition>(f.Declarations[1]);
        Assert.Equal(ReducibilityHintKind.Abbrev, def.Hints.Kind);
        Assert.Equal(DefinitionSafety.Safe, def.Safety);

        Assert.IsType<ExportedTheorem>(f.Declarations[2]);
        Assert.IsType<ExportedOpaque>(f.Declarations[3]);

        var quot = Assert.IsType<ExportedQuot>(f.Declarations[4]);
        Assert.Equal(QuotKind.Lift, quot.Kind);
    }

    [Fact]
    public void Regular_reducibility_hints_carry_their_height()
    {
        ExportFile f = Read(
            Header,
            """{"in":1,"str":{"pre":0,"str":"f"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"def":{"all":[1],"hints":{"regular":42},"levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}""");

        var def = Assert.IsType<ExportedDefinition>(f.Declarations[0]);
        Assert.Equal(ReducibilityHintKind.Regular, def.Hints.Kind);
        Assert.Equal(42u, def.Hints.Height);
    }

    [Fact]
    public void Inductive_declarations_carry_their_constructors_and_recursors()
    {
        // The recursors are the valuable part: because generation is deterministic, they
        // give a free exact-match test for the hardest code in the kernel.
        ExportFile f = Read(
            Header,
            """{"in":1,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":2,"str":{"pre":1,"str":"zero"}}""",
            """{"in":3,"str":{"pre":1,"str":"succ"}}""",
            """{"in":4,"str":{"pre":1,"str":"rec"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":1},{"cidx":1,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":1,"numParams":0,"type":1}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[],"name":4,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":2,"nfields":0,"rhs":1},{"ctor":3,"nfields":1,"rhs":1}],"type":0}],"types":[{"all":[1],"ctors":[2,3],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}""");

        var ind = Assert.IsType<ExportedInductive>(Assert.Single(f.Declarations));
        Assert.Single(ind.Types);
        Assert.Equal(2, ind.Ctors.Length);
        Assert.Single(ind.Recs);

        Assert.True(ind.Types[0].IsRec);
        Assert.Equal(2, ind.Types[0].Ctors.Length);
        Assert.Equal(1u, ind.Ctors[1].NumFields);
        Assert.Equal(2, ind.Recs[0].Rules.Length);
        Assert.Equal(1u, ind.Recs[0].Rules[1].NFields);
        Assert.False(ind.Recs[0].K);
    }

    [Fact]
    public void Property_order_is_not_assumed()
    {
        // The exporter emits alphabetically, which puts the index before the payload for
        // some record kinds and after it for others. Neither may be relied upon.
        ExportFile a = Read(Header, """{"in":1,"str":{"pre":0,"str":"Nat"}}""");
        ExportFile b = Read(Header, """{"str":{"pre":0,"str":"Nat"},"in":1}""");

        Assert.Equal(a.Names.Count, b.Names.Count);
    }

    [Fact]
    public void Blank_lines_and_crlf_are_tolerated()
    {
        string text = Header + "\r\n\r\n" + """{"in":1,"str":{"pre":0,"str":"Nat"}}""" + "\r\n";
        using var ms = new MemoryStream(Encoding.UTF8.GetBytes(text));
        ExportFile f = new ExportReader().Read(ms);
        Assert.Equal(2, f.Names.Count);
    }

    /// <summary>
    /// Round-trips a real export. Skipped unless DIESIS_EXPORT points at one, because
    /// exports are large and reproducible from pinned inputs rather than committed.
    /// </summary>
    /// <remarks>
    /// Produce one with:
    ///   lake env ./.lake/build/bin/lean4export Init.Core &gt; export.ndjson
    /// from a built lean4export checkout.
    /// </remarks>
    [Fact]
    public void A_real_export_round_trips()
    {
        string? path = Environment.GetEnvironmentVariable("DIESIS_EXPORT");
        if (string.IsNullOrWhiteSpace(path) || !File.Exists(path))
            return;   // no export available in this environment

        ExportFile f = ExportReader.ReadFile(path);

        Assert.Equal("lean4export", f.Metadata.ExporterName);
        Assert.NotEmpty(f.Declarations);
        Assert.True(f.Exprs.Count > 1000, $"expected a substantial term table, got {f.Exprs.Count}");
        Assert.True(f.Names.Count > 100, $"expected a substantial name table, got {f.Names.Count}");
    }
}
