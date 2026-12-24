// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The direct reading of name, declaration and application lines gives what the general reader
/// gives, or the same error on the same line. The declarations are compared field by field.
/// </summary>
/// <remarks>
/// Each test fails under one way of the direct reading differing: a parameter list taken from
/// another text that shares its slot, a declaration accepted with a byte changed, two names with
/// the same text and prefix entered apart, a name cut or lengthened at a word or a vector end,
/// a number of a name read with a wrong width, a support mask lost with a closed child, a carry
/// of the index at the end of a run or in the middle of one.
/// </remarks>
public sealed class Round30Slot230ReaderTests
{
    private const string Header = ReaderTests.Header;

    private sealed record Outcome(ExportFile? File, long Lines, string? Error);

    private static Outcome Run(byte[] bytes, bool plain, int chunk)
    {
        var reader = new ExportReader(new ExportReaderOptions
        {
            ReadPlainRecords = plain,
            DecodeAhead = false,
            InternLoadedNodes = false,
            ReadChunkBytes = chunk,
        });
        try
        {
            return new Outcome(reader.Read(new MemoryStream(bytes)), reader.Lines, null);
        }
        catch (ExportFormatException e)
        {
            return new Outcome(null, reader.Lines, $"{e.Code} at {e.Line}: {e.Message}");
        }
    }

    private static string Show(object? value) => value switch
    {
        null => "null",
        string text => text,
        IEnumerable items => "[" + string.Join(",", items.Cast<object?>().Select(Show)) + "]",
        ExportedDeclaration or Load.InductiveType or Load.ConstructorInfo or Load.RecursorInfo
            => value.GetType().Name + "{" + string.Join(";", value.GetType()
                .GetProperties(BindingFlags.Public | BindingFlags.Instance)
                .Where(p => p.GetIndexParameters().Length == 0)
                .Select(p => p.Name + "=" + Show(p.GetValue(value)))) + "}",
        _ => value.ToString()!,
    };

    /// <summary>Reads the lines with the direct reading and without, and asserts the same outcome.</summary>
    private static ExportFile? Same(IEnumerable<string> lines, int chunk = 1 << 20)
        => Same(Encoding.UTF8.GetBytes(string.Join('\n', lines) + "\n"), chunk);

    private static ExportFile? Same(byte[] bytes, int chunk = 1 << 20)
    {
        Outcome general = Run(bytes, plain: false, chunk);
        Outcome direct = Run(bytes, plain: true, chunk);
        Assert.Equal(general.Error, direct.Error);
        Assert.Equal(general.Lines, direct.Lines);
        if (general.File is not { } one) return null;
        ExportFile two = direct.File!;
        Assert.Equal(one.Names.Count, two.Names.Count);
        for (int i = 0; i < one.Names.Count; i++)
            Assert.Equal(one.Names.Format(new NameId(i)), two.Names.Format(new NameId(i)));
        Assert.Equal(one.Exprs.Count, two.Exprs.Count);
        for (uint i = 0; i < (uint)one.Exprs.Count; i++)
        {
            Assert.Equal(one.Exprs[new ExprId(i)], two.Exprs[new ExprId(i)]);
            Assert.Equal(one.Exprs.SupportMask(new ExprId(i)), two.Exprs.SupportMask(new ExprId(i)));
        }
        Assert.Equal(one.Declarations.Select(Show), two.Declarations.Select(Show));
        return two;
    }

    /// <summary>The file both readings give, for lines that are all well formed.</summary>
    private static ExportFile Accepted(IEnumerable<string> lines, int chunk = 1 << 20)
    {
        string[] all = [.. lines];
        Assert.Null(Run(Encoding.UTF8.GetBytes(string.Join('\n', all) + "\n"), plain: true, chunk).Error);
        return Same(all, chunk)!;
    }

    private static string Str(int index, int prefix, string text)
        => "{\"in\":" + index + ",\"str\":{\"pre\":" + prefix + ",\"str\":\"" + text + "\"}}";

    private static string Num(int index, int prefix, string number)
        => "{\"in\":" + index + ",\"num\":{\"i\":" + number + ",\"pre\":" + prefix + "}}";

    private static string Theorem(int name, string parameters, int type = 0, int value = 1, string? all = null)
        => "{\"thm\":{\"all\":[" + (all ?? name.ToString()) + "],\"levelParams\":[" + parameters + "],\"name\":" + name
            + ",\"type\":" + type + ",\"value\":" + value + "}}";

    private static string Definition(int name, string parameters, string hints, int type = 0, int value = 1,
        string? all = null, string safety = "safe")
        => "{\"def\":{\"all\":[" + (all ?? name.ToString()) + "],\"hints\":" + hints + ",\"levelParams\":[" + parameters
            + "],\"name\":" + name + ",\"safety\":\"" + safety + "\",\"type\":" + type + ",\"value\":" + value + "}}";

    /// <summary>Names 1 to <paramref name="names"/>, one level and two terms.</summary>
    private static List<string> Start(int names)
    {
        var lines = new List<string> { Header };
        for (int i = 1; i <= names; i++) lines.Add(Str(i, 0, "n" + i));
        lines.Add("""{"il":1,"succ":0}""");
        lines.Add("""{"ie":0,"sort":0}""");
        lines.Add("""{"ie":1,"sort":1}""");
        return lines;
    }

    // Long enough that the lines before it are not the last 256 bytes of the file.
    private static void Finish(List<string> lines, int names)
    {
        for (int i = 1; i <= 12; i++) lines.Add(Str(names + i, 0, "end_of_the_file_" + i));
    }

    // ---- declarations ----------------------------------------------------

    [Fact]
    public void Parameter_lists_that_share_a_slot_are_told_apart()
    {
        // The slot depends on the length and the first eight bytes of the text, which these share.
        const int names = 140;
        List<string> lines = Start(names);
        string[] lists = ["101,102,103", "101,102,104", "101,102,130", "101,102,1", "101,102,9", "", "7", "8", "101", "102",
            "101,102", "101,103", "101,102,103,104,105,106,107,108", "101,102,103,104,105,106,107,109",
            "101,102,103,104,105,106,107,10", "101,102,103,104,105,106,107,108,109,110,111"];
        int name = 1;
        for (int round = 0; round < 4; round++)
            foreach (string list in round % 2 == 0 ? lists : lists.Reverse())
                lines.Add(name % 3 == 0 ? Definition(name++, list, "\"abbrev\"") : Theorem(name++, list));
        Finish(lines, names);
        ExportFile file = Accepted(lines);

        name = 1;
        for (int round = 0; round < 4; round++)
        {
            foreach (string list in round % 2 == 0 ? lists : lists.Reverse())
            {
                ExportedDeclaration read = file.Declarations[name - 1];
                Assert.Equal("n" + name, file.Names.Format(read.Name));
                Assert.Equal(
                    list.Length == 0 ? [] : list.Split(',').Select(p => "n" + p).ToArray(),
                    read.LevelParams.Select(file.Names.Format).ToArray());
                name++;
            }
        }
    }

    [Theory]
    [InlineData(64)]
    [InlineData(300)]
    [InlineData(1 << 20)]
    public void Declarations_of_every_shape_read_the_same(int chunk)
    {
        const int names = 120;
        List<string> lines = Start(names);
        int name = 1;
        foreach (string list in new[] { "", "3", "3,4", "3", "", "3,4" })
        {
            lines.Add(Theorem(name++, list));
            lines.Add(Theorem(name, list, 1, 0, all: name + "," + (name + 1)));
            name++;
            lines.Add(Theorem(name++, list, all: "90"));
            foreach (string hints in new[] { "\"opaque\"", "\"abbrev\"", "{\"regular\":0}", "{\"regular\":7}",
                "{\"regular\":12345678}", "{\"regular\":2147483647}" })
                lines.Add(Definition(name++, list, hints));
        }
        Finish(lines, names);
        ExportFile file = Accepted(lines, chunk);
        Assert.Equal(name - 1, file.Declarations.Count);
        var plain = Assert.IsType<ExportedTheorem>(file.Declarations[0]);
        Assert.Equal([plain.Name], plain.All);
        Assert.Same(plain.All, plain.All);
    }

    [Theory]
    [InlineData("99999999", true)]
    [InlineData("100000000", true)]
    [InlineData("2147483647", true)]
    [InlineData("2147483648", false)]
    [InlineData("4294967295", false)]
    [InlineData("4294967297", false)]
    [InlineData("07", false)]
    [InlineData("-7", false)]
    [InlineData("", false)]
    public void A_height_reads_the_same_at_every_length(string height, bool accepted)
    {
        List<string> lines = Start(40);
        lines.Add(Definition(5, "3,4", "{\"regular\":1}"));
        lines.Add(Definition(6, "3,4", "{\"regular\":" + height + "}"));
        lines.Add(Definition(7, "3,4", "{\"regular\":2}"));
        Finish(lines, 40);
        Assert.Equal(accepted, Same(lines) is not null);
    }

    [Theory]
    [InlineData("unsafe")]
    [InlineData("partial")]
    [InlineData("saf")]
    [InlineData("safer")]
    public void A_definition_that_is_not_safe_is_treated_the_same(string safety)
    {
        // The safe definition before it has the same parameters, so its list is remembered.
        List<string> lines = Start(40);
        lines.Add(Definition(5, "3,4", "\"abbrev\""));
        lines.Add(Definition(6, "3,4", "\"abbrev\"", safety: safety));
        lines.Add(Definition(7, "3,4", "\"abbrev\""));
        Finish(lines, 40);
        ExportFile? file = Same(lines);
        if (safety != "partial") Assert.Null(file);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Every_byte_of_a_declaration_is_checked_when_its_parameters_are_known(bool definition)
    {
        List<string> before = Start(30);
        before.Add(definition ? Definition(5, "3,4", "{\"regular\":2}") : Theorem(5, "3,4"));
        byte[] head = Encoding.UTF8.GetBytes(string.Join('\n', before) + "\n");
        byte[] line = Encoding.UTF8.GetBytes(definition ? Definition(16, "3,4", "{\"regular\":12}") : Theorem(16, "3,4"));
        var after = new List<string>();
        Finish(after, 30);
        byte[] tail = Encoding.UTF8.GetBytes("\n" + string.Join('\n', after) + "\n");
        foreach (byte wrong in new[] { (byte)'0', (byte)'1', (byte)'9', (byte)'"', (byte)',', (byte)']', (byte)' ', (byte)0x80 })
        {
            for (int i = 0; i < line.Length; i++)
            {
                byte[] changed = [.. head, .. line, .. tail];
                changed[head.Length + i] = wrong;
                Same(changed);
            }
        }
    }

    [Theory]
    [InlineData("31", 0, 1)]      // a parameter not yet defined
    [InlineData("3,", 0, 1)]
    [InlineData("03", 0, 1)]
    [InlineData("3", 2, 1)]       // a type not yet defined
    [InlineData("3", 0, 2)]       // a value not yet defined
    [InlineData("3", 0, 99999999)]
    [InlineData("3", 123456789, 1)]
    public void A_refused_declaration_is_refused_the_same_way(string parameters, int type, int value)
    {
        List<string> lines = Start(30);
        lines.Add(Theorem(5, "3"));
        lines.Add(Theorem(6, parameters, type, value));
        Finish(lines, 30);
        Assert.Null(Same(lines));
    }

    [Fact]
    public void A_refused_parameter_list_is_not_remembered()
    {
        // The list fails first, and a reader is not used again after an error, so a second
        // reader must not see anything of the first.
        List<string> bad = Start(30);
        bad.Add(Theorem(5, "31"));
        Finish(bad, 30);
        Assert.Null(Same(bad));
        List<string> good = Start(31);
        good.Add(Theorem(5, "31"));
        good.Add(Theorem(6, "31"));
        Finish(good, 31);
        ExportFile file = Same(good)!;
        Assert.Equal("n31", file.Names.Format(Assert.Single(file.Declarations[1].LevelParams)));
    }

    // ---- names -----------------------------------------------------------

    [Fact]
    public void Names_of_every_length_are_one_name_for_one_text()
    {
        var lines = new List<string> { Header };
        var texts = new List<string>();
        for (int length = 0; length <= 70; length++)
        {
            string text = string.Concat(Enumerable.Range(0, length).Select(i => (char)('a' + i % 26)));
            texts.Add(text);
            if (length > 0)
            {
                texts.Add("X" + text[1..]);
                texts.Add(text[..^1] + "X");
                texts.Add(text[..(length / 2)] + "X" + text[(length / 2 + 1)..]);
            }
        }
        int index = 1;
        foreach (string text in texts) lines.Add(Str(index++, 0, text));
        foreach (string text in texts) lines.Add(Str(index++, 0, text));
        foreach (string text in texts) lines.Add(Str(index++, 1 + texts.Count / 2, text));
        ExportFile file = Accepted(lines);

        int distinct = texts.Distinct().Count();
        Assert.Equal(1 + 2 * distinct, file.Names.Count);
        // The same text through the interface that takes a string is the same name.
        foreach (string text in texts)
            Assert.True(file.Names.Str(NameId.Anonymous, text).Value < file.Names.Count - 0);
        Assert.Equal(1 + 2 * distinct, file.Names.Count);
    }

    [Theory]
    [InlineData("α")]
    [InlineData("aα")]
    [InlineData("aaaaaaaα")]
    [InlineData("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaα")]
    [InlineData("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaα")]
    [InlineData("a\\\"b")]
    [InlineData("a\\\\b")]
    [InlineData("a\\u0041b")]
    [InlineData("a\\nb")]
    [InlineData("a\u007Fb")]
    public void Names_that_are_not_plain_are_the_same_names(string text)
    {
        var lines = new List<string> { Header, Str(1, 0, text), Str(2, 1, "after"), Str(3, 0, text), Str(4, 3, "after") };
        for (int i = 5; i < 30; i++) lines.Add(Str(i, i - 1, text));
        ExportFile? file = Same(lines);
        if (file is not null) Assert.Equal(1 + 2 + 25, file.Names.Count);
    }

    [Fact]
    public void Numbers_of_every_width_and_every_prefix_width_are_the_same_names()
    {
        var lines = new List<string> { Header };
        const int plain = 1100;
        for (int i = 1; i <= plain; i++) lines.Add(Str(i, 0, "n" + i));
        int index = plain + 1;
        string[] numbers = ["0", "1", "9", "10", "99", "100", "12345678", "99999999", "100000000", "123456789",
            "1000000000", "100000000000000", "1234567812345678", "1000000000000000", "9999999999999999",
            "10000000000000000", "12345678123456789", "9223372036854775807"];
        foreach (int prefix in new[] { 0, 7, 42, 999, 1000 })
            foreach (string number in numbers)
                lines.Add(Num(index++, prefix, number));
        foreach (string number in numbers) lines.Add(Num(index++, 42, number));
        for (int i = 0; i < 12; i++) lines.Add(Str(index++, 0, "end" + i));
        ExportFile file = Accepted(lines);
        Assert.Equal(1 + plain + 5 * numbers.Length + 12, file.Names.Count);
    }

    [Theory]
    [InlineData("00", 1)]
    [InlineData("01", 1)]
    [InlineData("9223372036854775808", 1)]
    [InlineData("18446744073709551616", 1)]
    [InlineData("-1", 1)]
    [InlineData("1.0", 1)]
    [InlineData("", 1)]
    [InlineData("1", 40)]
    [InlineData("1", 99999999)]
    [InlineData("1", 100000000)]
    public void A_refused_number_name_is_refused_the_same_way(string number, int prefix)
    {
        var lines = new List<string> { Header };
        for (int i = 1; i <= 20; i++) lines.Add(Str(i, 0, "n" + i));
        lines.Add(Num(21, prefix, number));
        for (int i = 22; i <= 40; i++) lines.Add(Str(i, 0, "n" + i));
        Same(lines);
    }

    [Fact]
    public void Every_byte_after_the_index_of_a_name_is_checked()
    {
        foreach (string target in new[] { Num(21, 12, "345"), Num(21, 3, "12345678"), Str(21, 12, "abcdefgh"), Str(21, 3, "") })
        {
            byte[] line = Encoding.UTF8.GetBytes(target);
            var before = new List<string> { Header };
            for (int i = 1; i <= 20; i++) before.Add(Str(i, 0, "n" + i));
            byte[] head = Encoding.UTF8.GetBytes(string.Join('\n', before) + "\n");
            byte[] tail = Encoding.UTF8.GetBytes("\n" + string.Join('\n', Enumerable.Range(22, 9).Select(i => Str(i, 21, "t" + i))) + "\n");
            foreach (byte wrong in new[] { (byte)'/', (byte)'0', (byte)'1', (byte)':', (byte)'x', (byte)'}', (byte)'"', (byte)0, (byte)0xFF })
            {
                for (int i = 0; i <= line.Length; i++)
                {
                    byte[] changed = [.. head, .. line, .. tail];
                    changed[head.Length + i] = wrong;
                    Same(changed);
                }
            }
        }
    }

    [Theory]
    [InlineData(97)]
    [InlineData(1 << 20)]
    public void Names_between_other_lines_and_across_every_carry_are_the_same(int chunk)
    {
        // The tables grow several times, the index gains digits, and other lines come between.
        var lines = new List<string> { Header, """{"il":1,"succ":0}""", """{"ie":0,"sort":0}""" };
        var random = new Random(230);
        int ie = 1;
        for (int i = 1; i <= 10_050; i++)
        {
            int prefix = random.Next(3) == 0 ? 0 : random.Next(i);
            lines.Add(random.Next(3) == 0
                ? Num(i, prefix, random.NextInt64(1L << random.Next(1, 60)).ToString())
                : Str(i, prefix, new string((char)('a' + random.Next(26)), random.Next(45))));
            if (random.Next(5) == 0)
                lines.Add("{\"app\":{\"arg\":" + random.Next(ie) + ",\"fn\":" + random.Next(ie) + "},\"ie\":" + ie++ + "}");
            if (random.Next(9) == 0)
                lines.Add("{\"const\":{\"name\":" + random.Next(i + 1) + ",\"us\":[" + (random.Next(2) == 0 ? "" : "1") + "]},\"ie\":" + ie++ + "}");
        }
        Assert.NotNull(Same(lines, chunk));
    }

    // ---- applications ----------------------------------------------------

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Applications_keep_the_support_of_every_pair_of_children(int seed)
    {
        // Closed, inline, one-variable, two-variable, many-variable and wide children, in every
        // order. Two pairs whose codes combine to the code for many are among them.
        var lines = new List<string> { Header, """{"il":1,"succ":0}""", """{"ie":0,"sort":0}""" };
        for (int v = 0; v < 45; v++) lines.Add("{\"bvar\":" + v + ",\"ie\":" + (v + 1) + "}");
        int ie = 46;
        var random = new Random(seed);
        var pool = Enumerable.Range(0, 46).ToList();
        void Apply(int fn, int arg)
        {
            lines.Add("{\"app\":{\"arg\":" + arg + ",\"fn\":" + fn + "},\"ie\":" + ie + "}");
            pool.Add(ie++);
        }
        for (int a = 0; a < 46; a++)
            for (int b = 0; b < 46; b++)
                Apply(a, b);
        for (int i = 0; i < 6000; i++)
            Apply(pool[random.Next(pool.Count)], pool[random.Next(3) == 0 ? random.Next(46) : random.Next(pool.Count)]);
        ExportFile file = Accepted(lines);
        for (uint i = 46; i < (uint)file.Exprs.Count; i++)
        {
            var id = new ExprId(i);
            Assert.Equal(
                file.Exprs.SupportMask(file.Exprs.AppFn(id)) | file.Exprs.SupportMask(file.Exprs.AppArg(id)),
                file.Exprs.SupportMask(id));
        }
    }

    [Theory]
    [InlineData(95)]
    [InlineData(99)]
    [InlineData(995)]
    [InlineData(999)]
    [InlineData(9_990)]
    public void A_run_that_stops_beside_a_carry_goes_on_from_the_right_index(int stop)
    {
        // At each of ten places around the carry another kind of line ends the run.
        for (int at = stop; at < stop + 10; at++)
        {
            var lines = new List<string> { Header, """{"il":1,"succ":0}""", """{"ie":0,"sort":0}""" };
            for (int ie = 1; ie < stop + 40; ie++)
                lines.Add(ie == at
                    ? "{\"ie\":" + ie + ",\"sort\":1}"
                    : "{\"app\":{\"arg\":" + (ie / 2) + ",\"fn\":" + (ie - 1) + "},\"ie\":" + ie + "}");
            Assert.NotNull(Same(lines));
            // The index after the carry that a missed one would give is refused.
            int wrong = lines.Count - 30;
            lines[wrong] = lines[wrong].Replace("\"ie\":" + (wrong - 2), "\"ie\":" + (wrong - 3));
            Same(lines);
        }
    }
}
