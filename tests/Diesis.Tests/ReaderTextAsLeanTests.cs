// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Texts that Lean's own reader of the export format takes or refuses, and this one with it: a key
/// twice in one object, a member left out, a blank line, numbers with gaps, out of order or with an
/// exponent, and what may stand inside an annotation. Each answer is that of
/// <c>leanchecker --from-export</c> of Lean 4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1. The first three
/// agree on everything but the depth. Only the reading is meant: the definition, the theorem and
/// the opaque constant here are ill-typed, and the kernel refuses them afterwards.
/// </summary>
public sealed class ReaderTextAsLeanTests
{
    internal const string Name = """{"in":1,"str":{"pre":0,"str":"A"}}""", Sort = """{"ie":0,"sort":0}""", Level = """{"il":1,"succ":0}""",
        Axiom = """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""", Def = """{"def":{"all":[1],"hints":{"regular":0},"levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}""",
        Term = """{"ie":1,"sort":0}""", Theorem = """{"thm":{"all":[1],"levelParams":[],"name":1,"type":1,"value":0}}""",
        Opaque = """{"opaque":{"all":[1],"isUnsafe":false,"levelParams":[],"name":1,"type":1,"value":0}}""",
        Let = """{"ie":1,"letE":{"body":0,"name":1,"nondep":false,"type":0,"value":0}}""";

    internal static readonly string Own = """{"meta":{"exporter":{"name":"lean4export","version":"FORMAT"},"format":{"version":"FORMAT"},"lean":{"githash":"HASH","version":"VERSION"}}}"""
        .Replace("FORMAT", LeanProfile.ExportVersion).Replace("HASH", LeanProfile.GitHash).Replace("VERSION", LeanProfile.Version);

    // What it is, the text after the header, and whether the readers of 4.36 and 4.37, and of 4.38, take it.
    private static readonly (string What, string Text, bool Old, bool New)[] Texts =
    [
        ("plain", Lines(Name, Sort, Axiom), true, true),
        ("no last newline", Lines(Name, Sort, Axiom)[..^1], true, true),
        ("CR LF", Lines(Name, Sort, Axiom).Replace("\n", "\r\n"), true, true),
        ("two carriage returns", Lines(Name + "\r\r", Sort, Axiom), true, true),
        ("spaces around", Lines(" " + Name + " ", "\t" + Sort + "\t", Axiom), true, true),
        ("carriage return inside", Lines(Name.Replace(",", ",\r"), Sort, Axiom), true, true),

        ("blank last line", Lines(Name, Sort, Axiom, ""), false, false),
        ("blank line inside", Lines(Name, "", Sort, Axiom), false, false),
        ("blank line after the header", Lines("", Name, Sort, Axiom), false, false),
        ("blank line, CR LF", Lines(Name, "", Sort, Axiom).Replace("\n", "\r\n"), false, false),
        ("line of spaces", Lines(Name, "  ", Sort, Axiom), false, false),
        ("last line of spaces", Lines(Name, Sort, Axiom) + "  ", false, false),
        ("last line a carriage return", Lines(Name, Sort, Axiom) + "\r", false, false),

        ("key twice, same value", Lines(Name.Replace("\"in\":1", "\"in\":1,\"in\":1"), Sort, Axiom), false, false),
        ("key twice, other value", Lines(Name.Replace("\"in\":1", "\"in\":2,\"in\":1"), Sort, Axiom), false, false),
        ("key twice, one escaped", Lines(Name.Replace("\"in\":1", "\"in\":1,\"\\u0069n\":1"), Sort, Axiom), false, false),
        ("key once, escaped", Lines(Name.Replace("\"in\"", "\"\\u0069n\""), Sort, Axiom), true, true),
        ("key twice, inner", Lines(Name.Replace("\"pre\":0", "\"pre\":0,\"pre\":0"), Sort, Axiom), false, false),
        ("key twice in an axiom", Lines(Name, Sort, Axiom.Replace("\"type\":0", "\"type\":0,\"type\":0")), false, false),
        ("payload twice", Lines(Name, """{"ie":0,"sort":0,"sort":0}""", Axiom), false, false),
        ("hints twice", Lines(Name, Sort, """{"ie":1,"sort":0}""", Def.Replace("\"regular\":0", "\"regular\":0,\"regular\":0")), false, false),
        ("hints once", Lines(Name, Sort, """{"ie":1,"sort":0}""", Def), true, true),

        ("annotation", Annotated("""{"data":{},"expr":0}"""), true, true),
        ("annotation, expr twice", Annotated("""{"data":{},"expr":0,"expr":0}"""), false, false),
        ("annotation, data twice", Annotated("""{"data":{},"data":{},"expr":0}"""), false, false),
        ("annotation, key twice in the data", Annotated("""{"data":{"x":1,"x":2},"expr":0}"""), false, true),
        ("annotation, key twice deep in the data", Annotated("""{"data":{"x":[{"y":1,"y":1}]},"expr":0}"""), false, true),
        ("annotation, one key in two objects", Annotated("""{"data":{"x":[{"y":1},{"y":1}],"y":{"x":1}},"expr":0}"""), true, true),

        ("gap in the names", Lines(Name.Replace("\"in\":1", "\"in\":5"), Sort, Axiom.Replace("\"name\":1", "\"name\":5")), true, false),
        ("gap in the levels", Lines(Name, Level.Replace("\"il\":1", "\"il\":7"), Sort, Axiom), true, false),
        ("gap in the terms", Lines(Name, Sort.Replace("\"ie\":0", "\"ie\":3"), Axiom.Replace("\"type\":0", "\"type\":3")), true, false),
        ("names out of order", Lines(Name.Replace("\"in\":1", "\"in\":2"), Name.Replace("\"A\"", "\"B\""), Sort, Axiom), true, false),
        ("terms out of order", Lines(Name, """{"ie":1,"sort":0}""", Sort, Axiom), true, false),

        // What a record leaves out.
        ("axiom without isUnsafe", Lines(Name, Sort, Axiom.Replace("\"isUnsafe\":false,", "")), false, false),
        ("axiom without levelParams", Lines(Name, Sort, Axiom.Replace("\"levelParams\":[],", "")), false, false),
        ("definition without all", Lines(Name, Sort, Term, Def.Replace("\"all\":[1],", "")), false, false),
        ("definition without levelParams", Lines(Name, Sort, Term, Def.Replace("\"levelParams\":[],", "")), false, false),
        ("theorem", Lines(Name, Sort, Term, Theorem), true, true),
        ("theorem without all", Lines(Name, Sort, Term, Theorem.Replace("\"all\":[1],", "")), false, false),
        ("theorem without levelParams", Lines(Name, Sort, Term, Theorem.Replace("\"levelParams\":[],", "")), false, false),
        ("opaque", Lines(Name, Sort, Term, Opaque), true, true),
        ("opaque without all", Lines(Name, Sort, Term, Opaque.Replace("\"all\":[1],", "")), false, false),
        ("opaque without levelParams", Lines(Name, Sort, Term, Opaque.Replace("\"levelParams\":[],", "")), false, false),
        ("opaque without isUnsafe", Lines(Name, Sort, Term, Opaque.Replace("\"isUnsafe\":false,", "")), true, false),
        ("constant", Lines(Name, Sort, """{"const":{"name":1,"us":[]},"ie":1}""", Axiom), true, true),
        ("constant without us", Lines(Name, Sort, """{"const":{"name":1},"ie":1}""", Axiom), false, false),
        ("let", Lines(Name, Sort, Let, Axiom), true, true),
        ("let without nondep", Lines(Name, Sort, Let.Replace(",\"nondep\":false", ""), Axiom), false, false),
        ("annotation without data", Annotated("""{"expr":0}"""), false, false),
        ("group with nothing in it", Lines(Name, Sort, Axiom, """{"inductive":{"ctors":[],"recs":[],"types":[]}}"""), true, true),
        ("group without ctors", Lines(Name, Sort, Axiom, """{"inductive":{"recs":[],"types":[]}}"""), false, false),
        ("group without recs", Lines(Name, Sort, Axiom, """{"inductive":{"ctors":[],"types":[]}}"""), false, false),
        ("group without types", Lines(Name, Sort, Axiom, """{"inductive":{"ctors":[],"recs":[]}}"""), false, false),

        // Numbers.
        ("prefix -0", Lines(Name.Replace("\"pre\":0", "\"pre\":-0"), Sort, Axiom), true, true),
        ("prefix 0e0", Lines(Name.Replace("\"pre\":0", "\"pre\":0e0"), Sort, Axiom), true, false),
        ("prefix 0E+0", Lines(Name.Replace("\"pre\":0", "\"pre\":0E+0"), Sort, Axiom), true, false),
        ("prefix 0e-0", Lines(Name.Replace("\"pre\":0", "\"pre\":0e-0"), Sort, Axiom), true, false),
        ("prefix 0.0", Lines(Name.Replace("\"pre\":0", "\"pre\":0.0"), Sort, Axiom), false, false),
        ("prefix 0.0e1", Lines(Name.Replace("\"pre\":0", "\"pre\":0.0e1"), Sort, Axiom), true, false),
        ("prefix 0e-1", Lines(Name.Replace("\"pre\":0", "\"pre\":0e-1"), Sort, Axiom), false, false),
        ("prefix 0.00e1", Lines(Name.Replace("\"pre\":0", "\"pre\":0.00e1"), Sort, Axiom), false, false),
        ("prefix 0e5", Lines(Name.Replace("\"pre\":0", "\"pre\":0e5"), Sort, Axiom), true, false),
        ("prefix -0e0", Lines(Name.Replace("\"pre\":0", "\"pre\":-0e0"), Sort, Axiom), true, false),
        ("prefix 0e100000", Lines(Name.Replace("\"pre\":0", "\"pre\":0e100000"), Sort, Axiom), true, false),
        ("prefix 0e100001", Lines(Name.Replace("\"pre\":0", "\"pre\":0e100001"), Sort, Axiom), false, false),
        ("prefix 0e00", Lines(Name.Replace("\"pre\":0", "\"pre\":0e00"), Sort, Axiom), true, false),
        ("prefix 0e+01", Lines(Name.Replace("\"pre\":0", "\"pre\":0e+01"), Sort, Axiom), true, false),
        ("own number 1e0", Numbered("1e0", "1"), true, false),
        ("own number 1.0", Numbered("1.0", "1"), false, false),
        ("own number 1.0e1", Numbered("1.0e1", "1"), false, false),
        ("own number 0.1e1", Numbered("0.1e1", "1"), true, false),
        ("own number 10e-1", Numbered("10e-1", "1"), false, false),
        ("own number 0.01e2", Numbered("0.01e2", "1"), true, false),
        ("own number 1.5e1", Numbered("1.5e1", "1"), false, false),
        ("own number 1e00", Numbered("1e00", "1"), true, false),
        ("own number 1e1, used as 10", Numbered("1e1", "10"), true, false),
        ("own number 1.5e1, used as 15", Numbered("1.5e1", "15"), true, false),
        ("own number 2^31-1, used", Numbered("2147483647", "2147483647"), true, false),

        ("field 2147483647", Lines(Name, Sort, """{"ie":1,"proj":{"idx":2147483647,"struct":0,"typeName":1}}""", Axiom), true, true),
        ("field 2147483648", Lines(Name, Sort, """{"ie":1,"proj":{"idx":2147483648,"struct":0,"typeName":1}}""", Axiom), true, true),
        ("field 4294967296", Lines(Name, Sort, """{"ie":1,"proj":{"idx":4294967296,"struct":0,"typeName":1}}""", Axiom), true, true),
        ("field 10^60", Lines(Name, Sort, """{"ie":1,"proj":{"idx":1000000000000000000000000000000000000000000000000000000000000,"struct":0,"typeName":1}}""", Axiom), true, true),
        ("field 1e30", Lines(Name, Sort, """{"ie":1,"proj":{"idx":1e30,"struct":0,"typeName":1}}""", Axiom), true, false),
        ("field -1", Lines(Name, Sort, """{"ie":1,"proj":{"idx":-1,"struct":0,"typeName":1}}""", Axiom), false, false),
        ("variable 1048574", Lines(Name, Sort, """{"bvar":1048574,"ie":1}""", Axiom), true, true),
        ("variable 1048575", Lines(Name, Sort, """{"bvar":1048575,"ie":1}""", Axiom), false, false),
        ("variable 1048575, other order", Lines(Name, Sort, """{"ie":1,"bvar":1048575}""", Axiom), false, false),
        ("variable 2147483647", Lines(Name, Sort, """{"bvar":2147483647,"ie":1}""", Axiom), false, false),

        // Number literals.
        ("literal 5", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"5\"}", Axiom), true, true),
        ("literal 5_0", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"5_0\"}", Axiom), true, false),
        ("literal _5", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"_5\"}", Axiom), false, false),
        ("literal 5_", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"5_\"}", Axiom), false, false),
        ("literal 5__0", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"5__0\"}", Axiom), false, false),
        ("literal ", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"\"}", Axiom), false, false),
        ("literal 005", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"005\"}", Axiom), true, true),
        ("literal +5", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"+5\"}", Axiom), false, false),
        ("literal  5", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\" 5\"}", Axiom), false, false),
        ("literal 5 ", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"5 \"}", Axiom), false, false),
        ("literal 5\\u0000", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"5\\u0000\"}", Axiom), false, false),
        ("literal \\u0035", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"\\u0035\"}", Axiom), true, true),
        ("literal -0", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"-0\"}", Axiom), false, false),
        ("literal ٣", Lines(Name, Sort, "{\"ie\":1,\"natVal\":\"٣\"}", Axiom), false, false),

        // The data of an annotation.
        ("data {\"x\":1.5}", Data("{\"x\":1.5}"), true, false),
        ("data {\"x\":1e0}", Data("{\"x\":1e0}"), true, false),
        ("data {\"x\":-1}", Data("{\"x\":-1}"), true, true),
        ("data {\"x\":-0}", Data("{\"x\":-0}"), true, true),
        ("data {\"x\":01}", Data("{\"x\":01}"), false, false),
        ("data {\"x\":\"\\ud800\"}", Data("{\"x\":\"\\ud800\"}"), true, false),
        ("data {\"x\":\"\\udc00\\ud800\"}", Data("{\"x\":\"\\udc00\\ud800\"}"), true, false),
        ("data {\"\\ud800\":1}", Data("{\"\\ud800\":1}"), true, false),
        ("data {\"\\ud800\":1,\"\\ud801\":2}", Data("{\"\\ud800\":1,\"\\ud801\":2}"), false, false),
        ("data {\"\\ud800\":1,\"\\ufffd\":2}", Data("{\"\\ud800\":1,\"\\ufffd\":2}"), false, false),
        ("data {\"\\ud800a\":1,\"\\ud800b\":2}", Data("{\"\\ud800a\":1,\"\\ud800b\":2}"), true, false),
        ("data {\"x\":\"\\ud83d\\ude00\"}", Data("{\"x\":\"\\ud83d\\ude00\"}"), true, true),
        ("data {\"x\":nul}", Data("{\"x\":nul}"), false, false),
        ("data {\"x\":null,\"y\":[true,false,[]]}", Data("{\"x\":null,\"y\":[true,false,[]]}"), true, true),
        ("data {\"x\":\"a<tab>b\"}", Data("{\"x\":\"a\tb\"}"), false, false),
        ("data {\"\":0}", Data("{\"\":0}"), true, true),
        ("data []", Data("[]"), false, false),
        ("data null", Data("null"), false, false),

        ("number twice", Lines(Name, Sort, Sort, Axiom), false, false),
        ("name 0", Lines(Name.Replace("\"in\":1", "\"in\":0"), Sort, Axiom), false, false),
    ];

    public static TheoryData<string> Cases => [.. Texts.Select(t => t.What)];

    internal static string Lines(params string[] lines) => string.Concat(lines.Select(l => l + "\n"));

    private static string Annotated(string payload) => Lines(Name, Sort, $$"""{"ie":1,"mdata":{{payload}}}""", Axiom);

    private static string Data(string data) => Annotated("{\"data\":" + data + ",\"expr\":0}");

    // A second term with this number of its own, used under another way to write it.
    private static string Numbered(string own, string use) => Lines(Name, Sort, "{\"ie\":" + own + ",\"sort\":0}", Axiom.Replace("\"type\":0", "\"type\":" + use));

    // Every way the reader goes through a text.
    private static IEnumerable<(string Mode, ExportReaderOptions Options)> Modes()
    {
        foreach (bool plain in new[] { true, false })
            foreach (bool intern in new[] { true, false })
                foreach (int workers in new[] { 0, 1, 2 })
                    foreach (int chunk in new[] { 64, ExportReaderOptions.DefaultReadChunkBytes })
                        yield return ($"plain {plain}, intern {intern}, workers {workers}, chunk {chunk}", new ExportReaderOptions
                        {
                            RequireMatchingToolchain = true, RequireSequentialIndices = false, ReadPlainRecords = plain,
                            InternLoadedNodes = intern, DecodeAhead = workers > 0, DecodeWorkers = Math.Max(1, workers), ReadChunkBytes = chunk,
                        });
    }

    private static void Expect(bool taken, string text)
    {
        byte[] bytes = Encoding.UTF8.GetBytes(text);
        foreach ((string mode, ExportReaderOptions options) in Modes())
        {
            string outcome = "taken";
            try { new ExportReader(options).Read(new MemoryStream(bytes)); }
            catch (ExportFormatException ex) { outcome = ex.Message; }
            Assert.True(taken == (outcome == "taken"), $"{mode}: {outcome}");
        }
    }

    [Theory]
    [MemberData(nameof(Cases))]
    public void A_text_is_taken_or_refused_as_by_Lean(string what)
    {
        (_, string text, bool old, bool renovated) = Texts.Single(t => t.What == what);
        bool taken = LeanProfile.Renovated ? renovated : old;
        Expect(taken, Own + "\n" + text);

        // With more text behind, the loops that read many lines at once see it too.
        if (text.EndsWith("}\n")) Expect(taken, Own + "\n" + text + string.Concat(Enumerable.Repeat(text[(text.LastIndexOf('\n', text.Length - 2) + 1)..], 8)));
    }

    [Fact]
    public void Each_reason_has_its_own_code()
    {
        ExportErrorCode CodeOf(string text) => Assert.Throws<ExportFormatException>(
            () => new ExportReader(new ExportReaderOptions { RequireMatchingToolchain = true, RequireSequentialIndices = false }).Read(new MemoryStream(Encoding.UTF8.GetBytes(Own + "\n" + text)))).Code;

        Assert.Equal(ExportErrorCode.DuplicateProperty, CodeOf(Lines(Name.Replace("\"in\":1", "\"in\":2,\"in\":1"))));
        Assert.Equal(ExportErrorCode.MalformedJson, CodeOf(Lines(Name, "", Sort)));
        if (LeanProfile.Renovated) Assert.Equal(ExportErrorCode.NonSequentialIndex, CodeOf(Lines(Name, Sort.Replace("\"ie\":0", "\"ie\":3"))));
    }

    [Theory]
    [InlineData("2147483648")]
    [InlineData("1e400")]
    public void A_number_that_the_tables_cannot_hold_leaves_the_file_undecided(string number)
    {
        // Lean 4.36 and 4.37 take the file, 4.38 refuses it because the numbers have a gap.
        ExportFormatException error = Assert.Throws<ExportFormatException>(
            () => new ExportReader(new ExportReaderOptions { RequireMatchingToolchain = true, RequireSequentialIndices = false }).Read(new MemoryStream(Encoding.UTF8.GetBytes(Own + "\n" + Numbered(number, number)))));
        Assert.Equal(LeanProfile.Renovated ? CheckExport.ExitRejected : CheckExport.ExitDeclined, CheckExport.ReportUnreadable(error, TextWriter.Null));
    }

    [Theory]
    [InlineData("\n")]
    [InlineData("\r\n")]
    public void Without_a_header_the_file_is_left_undecided(string text)
    {
        // Lean 4.36 and 4.37 do not look at the first line at all, and take a file with no other.
        foreach ((_, ExportReaderOptions options) in Modes())
            Assert.Equal(ExportErrorCode.BadHeader, Assert.Throws<ExportFormatException>(() => new ExportReader(options).Read(new MemoryStream(Encoding.UTF8.GetBytes(text)))).Code);
    }

    [Theory]
    [InlineData(60)]
    [InlineData(100)]
    [InlineData(9997)]
    [InlineData(9998)]
    [InlineData(20000)]
    public void The_data_of_an_annotation_may_be_deep(int depth)
        => Expect(depth < 9998 || !LeanProfile.Version.StartsWith("4.37", StringComparison.Ordinal),
            Own + "\n" + Data("{\"a\":" + new string('[', depth) + new string(']', depth) + "}"));

    [Fact]
    public void A_large_object_and_many_small_ones_are_read()
    {
        string large = string.Join(',', Enumerable.Range(0, 60_000).Select(i => $"\"k{i}\":0")), small = string.Join(',', Enumerable.Repeat("{\"a\":0}", 60_000));
        string text = Annotated($$$$"""{"data":{"a":{{{{{large}}}}},"b":[{{{{small}}}}]},"expr":0}""");
        var options = new ExportReaderOptions { RequireMatchingToolchain = true, RequireSequentialIndices = false };
        Assert.Single(new ExportReader(options).Read(new MemoryStream(Encoding.UTF8.GetBytes(Own + "\n" + text))).Declarations);
    }
}

/// <summary>The same through the command line, where a refused text ends with status 1.</summary>
public sealed class ReaderTextAsLeanDriverTests(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    protected override bool UseValueChecker => true;

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-text-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    private string Write(string file, params string[] lines)
    {
        string path = Path.Combine(_dir, file);
        File.WriteAllText(path, ReaderTextAsLeanTests.Own + "\n" + ReaderTextAsLeanTests.Lines(lines));
        return path;
    }

    [Theory]
    [InlineData("0")]
    [InlineData("2147483648")]
    [InlineData("4294967296")]
    [InlineData("1000000000000000000000000000000")]
    public void A_projection_out_of_range_is_taken_where_nothing_uses_it_and_refused_where_it_is_used(string field)
    {
        string projection = "{\"ie\":1,\"proj\":{\"idx\":" + field + ",\"struct\":0,\"typeName\":1}}";
        string unused = Write("unused.ndjson", ReaderTextAsLeanTests.Name, ReaderTextAsLeanTests.Sort, projection, ReaderTextAsLeanTests.Axiom);
        string used = Write("used.ndjson", ReaderTextAsLeanTests.Name, ReaderTextAsLeanTests.Sort, projection, ReaderTextAsLeanTests.Axiom.Replace("\"type\":0", "\"type\":1"));
        Assert.Equal(CheckExport.ExitAccepted, Cli.RunWithKernel(UseValueChecker, "--check-export", unused, "--jobs", "1").Exit);
        Assert.Equal(CheckExport.ExitRejected, Cli.RunWithKernel(UseValueChecker, "--check-export", used, "--jobs", "1").Exit);
    }

    [Fact]
    public void The_command_line_refuses_two_values_for_one_key_and_a_blank_line()
    {
        const string Name = ReaderTextAsLeanTests.Name, Sort = """{"ie":0,"sort":0}""", Definition = """{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}""", Type = """{"ie":1,"sort":1}""", Level = """{"il":1,"succ":0}""";
        string good = Write("good.ndjson", Level, Name, Sort, Type, Definition);
        // One reader takes 2 for the number of the name, another 1.
        string twice = Write("twice.ndjson", Level, Name.Replace("\"in\":1", "\"in\":2,\"in\":1"), Sort, Type, Definition), blank = Write("blank.ndjson", Level, Name, "", Sort, Type, Definition);

        foreach (string jobs in new[] { "1", "2" })
        {
            Assert.Equal(CheckExport.ExitAccepted, Cli.RunWithKernel(UseValueChecker, "--check-export", good, "--jobs", jobs).Exit);
            foreach ((string path, string code) in new[] { (twice, "DuplicateProperty"), (blank, "MalformedJson") })
            {
                (int exit, string output, _) = Cli.RunWithKernel(UseValueChecker, "--check-export", path, "--jobs", jobs);
                Assert.Equal(1, exit);
                Assert.Contains(code, output, StringComparison.Ordinal);
            }
        }
    }
}
