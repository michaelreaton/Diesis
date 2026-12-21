using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Long runs of application, binder and name lines, which the sequential reader enters
/// straight from their bytes, give the file, or the error and its line, that the general
/// reader gives.
/// </summary>
/// <remarks>
/// Each test fails under one way of the direct reading differing: an index of another width
/// or a carry taken for the next number, an application whose children use a variable
/// beyond the inline support mask, a node past the end of an arena block, a binder of a kind
/// the direct reading does not take, a name that is not plain text, a line that is nearly but
/// not exactly the writer's layout and was accepted, a line that ends a chunk.
/// </remarks>
public sealed class ReaderRunTests
{
    private const string Header = ReaderTests.Header;

    private static ExportReaderOptions Options(bool plain, int? chunk = null, int? maxLine = null)
        => new()
        {
            ReadPlainRecords = plain,
            DecodeAhead = false,
            InternLoadedNodes = false,
            ReadChunkBytes = chunk ?? ExportReaderOptions.DefaultReadChunkBytes,
            MaxLineBytes = maxLine ?? ExportReaderOptions.DefaultMaxLineBytes,
        };

    private sealed record Outcome(ExportFile? File, long Lines, ExportErrorCode? Code, long ErrorLine, bool Limit = false);

    private static Outcome Run(byte[] bytes, ExportReaderOptions options)
    {
        var reader = new ExportReader(options);
        try
        {
            ExportFile file = reader.Read(new MemoryStream(bytes));
            return new Outcome(file, reader.Lines, null, 0);
        }
        catch (ExportFormatException e)
        {
            return new Outcome(null, reader.Lines, e.Code, e.Line);
        }
        catch (ResourceLimitException)
        {
            return new Outcome(null, reader.Lines, null, 0, Limit: true);
        }
    }

    /// <summary>Reads with the direct reading and without, and asserts the same outcome.</summary>
    private static Outcome AssertSame(byte[] bytes, int? chunk = null, int? maxLine = null)
    {
        Outcome general = Run(bytes, Options(plain: false, chunk, maxLine));
        Outcome direct = Run(bytes, Options(plain: true, chunk, maxLine));
        Assert.Equal(general.Code, direct.Code);
        Assert.Equal(general.ErrorLine, direct.ErrorLine);
        Assert.Equal(general.Limit, direct.Limit);
        if (general.File is null)
        {
            Assert.Null(direct.File);
            return general;
        }
        Assert.Equal(general.Lines, direct.Lines);
        AssertSameFile(general.File, direct.File!);
        return general;
    }

    private static void AssertSameFile(ExportFile one, ExportFile two)
    {
        Assert.Equal(one.Names.Count, two.Names.Count);
        Assert.Equal(one.Levels.Count, two.Levels.Count);
        Assert.Equal(one.Exprs.Count, two.Exprs.Count);
        Assert.Equal(one.Declarations.Count, two.Declarations.Count);
        for (int i = 0; i < one.Names.Count; i++)
            Assert.Equal(one.Names.Format(new NameId(i)), two.Names.Format(new NameId(i)));
        for (uint i = 0; i < (uint)one.Exprs.Count; i++)
        {
            var id = new ExprId(i);
            ExprKind kind = one.Exprs.Kind(id);
            Assert.Equal(kind, two.Exprs.Kind(id));
            Assert.Equal(one.Exprs.SupportMask(id), two.Exprs.SupportMask(id));
            Assert.Equal(one.Exprs.LooseBVars(id), two.Exprs.LooseBVars(id));
            Assert.Equal(one.Exprs.Flags(id), two.Exprs.Flags(id));
            switch (kind)
            {
                case ExprKind.App:
                    Assert.Equal((one.Exprs.AppFn(id), one.Exprs.AppArg(id)), (two.Exprs.AppFn(id), two.Exprs.AppArg(id)));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    Assert.Equal(
                        (one.Exprs.BindingDomain(id), one.Exprs.BindingBody(id), one.Exprs.Binder(id), one.Exprs.BinderName(id)),
                        (two.Exprs.BindingDomain(id), two.Exprs.BindingBody(id), two.Exprs.Binder(id), two.Exprs.BinderName(id)));
                    break;
                case ExprKind.Const:
                    Assert.Equal(one.Exprs.ConstName(id), two.Exprs.ConstName(id));
                    Assert.Equal(one.Exprs.ConstLevels(id).ToArray(), two.Exprs.ConstLevels(id).ToArray());
                    break;
                case ExprKind.Sort:
                    Assert.Equal(one.Exprs.SortLevel(id), two.Exprs.SortLevel(id));
                    break;
                case ExprKind.BVar:
                    Assert.Equal(one.Exprs.BVarIndex(id), two.Exprs.BVarIndex(id));
                    break;
            }
        }
    }

    private static string App(int fn, int arg, long ie)
        => "{\"app\":{\"arg\":" + arg + ",\"fn\":" + fn + "},\"ie\":" + ie + "}";

    private static string Forall(string binder, int body, int name, int type, long ie)
        => "{\"forallE\":{\"binderInfo\":\"" + binder + "\",\"body\":" + body + ",\"name\":" + name
            + ",\"type\":" + type + "},\"ie\":" + ie + "}";

    private static string Lam(string binder, int body, int name, int type, long ie)
        => "{\"ie\":" + ie + ",\"lam\":{\"binderInfo\":\"" + binder + "\",\"body\":" + body
            + ",\"name\":" + name + ",\"type\":" + type + "}}";

    /// <summary>Names 1..count, a level, then a sort, a constant and variables up to index 40.</summary>
    private static List<string> Prelude(int names = 120)
    {
        var lines = new List<string> { Header };
        for (int i = 1; i <= names; i++)
            lines.Add("{\"in\":" + i + ",\"str\":{\"pre\":0,\"str\":\"n" + i + "\"}}");
        lines.Add("""{"il":1,"succ":0}""");
        lines.Add("""{"ie":0,"sort":1}""");
        lines.Add("""{"const":{"name":1,"us":[]},"ie":1}""");
        for (int v = 0; v < 40; v++)
            lines.Add("{\"bvar\":" + v + ",\"ie\":" + (v + 2) + "}");
        return lines;
    }

    private const int FirstFree = 42;

    private static byte[] Bytes(IEnumerable<string> lines) => Encoding.UTF8.GetBytes(string.Join('\n', lines) + "\n");

    /// <summary>A mix of every line the direct reading takes, with random children, to the given count.</summary>
    private static List<string> Mixed(int count, int seed)
    {
        List<string> lines = Prelude();
        var random = new Random(seed);
        string[] binders = ["default", "implicit", "instImplicit", "strictImplicit"];
        for (int i = 0; i < count; i++)
        {
            int ie = FirstFree + i;
            // Children are drawn mostly from the recent past, and sometimes from the variables
            // above the inline mask, so that wide support is met by applications and binders.
            int Pick() => random.Next(4) == 0 ? 2 + random.Next(40) : ie - 1 - random.Next(Math.Min(ie, 12));
            int kind = random.Next(10);
            if (kind < 6)
                lines.Add(App(Pick(), Pick(), ie));
            else if (kind < 8)
                lines.Add(Forall(binders[random.Next(4)], Pick(), 1 + random.Next(120), Pick(), ie));
            else if (kind < 9)
                lines.Add(Lam(binders[random.Next(4)], Pick(), 1 + random.Next(120), Pick(), ie));
            else
                lines.Add("{\"const\":{\"name\":" + (1 + random.Next(120)) + ",\"us\":[]},\"ie\":" + ie + "}");
        }
        return lines;
    }

    [Theory]
    [InlineData(1500, 1)]
    [InlineData(12_000, 2)]
    public void A_mixed_run_reads_as_the_general_reader_reads_it(int count, int seed)
    {
        byte[] bytes = Bytes(Mixed(count, seed));
        Outcome outcome = AssertSame(bytes);
        Assert.Null(outcome.Code);
    }

    [Theory]
    [InlineData(64)]
    [InlineData(200)]
    [InlineData(1000)]
    [InlineData(4096)]
    public void A_run_is_read_the_same_whatever_the_chunk_that_ends_a_line(int chunk)
    {
        byte[] bytes = Bytes(Mixed(3000, 7));
        Assert.Null(AssertSame(bytes, chunk).Code);
    }

    [Theory]
    [InlineData(100)]
    [InlineData(127)]
    [InlineData(128)]
    [InlineData(150)]
    [InlineData(300)]
    public void A_small_line_limit_gives_the_same_outcome(int maxLine)
    {
        // The header is itself more than 128 bytes, so the smallest limits are the limit's error.
        List<string> lines = Mixed(400, 3);
        Outcome outcome = AssertSame(Bytes(lines), maxLine: maxLine);
        Assert.Equal(maxLine < Header.Length, outcome.Limit);

        // A name line longer than the limit, among lines that are not, is the limit's error either way.
        lines.Insert(60, "{\"in\":121,\"str\":{\"pre\":0,\"str\":\"" + new string('k', 400) + "\"}}");
        Assert.True(AssertSame(Bytes(lines), maxLine: Math.Max(maxLine, 150)).Limit || maxLine >= 500);
    }

    /// <summary>
    /// Indices of every width from one digit to six, with the carries between them, and a
    /// node that falls on either side of the end of an arena block (2^18 nodes).
    /// </summary>
    [Fact]
    public void Indices_of_every_width_and_the_end_of_an_arena_block_read_the_same()
    {
        var lines = Prelude();
        int total = (1 << 18) + 300;
        for (int i = FirstFree; i < total; i++)
        {
            if (i % 5000 == 0)
                lines.Add(Forall("default", i - 1, 1 + i % 120, i - 2, i));
            else if (i % 7919 == 0)
                lines.Add(Lam("implicit", i - 1, 1 + i % 120, 2, i));
            else
                lines.Add(App(i - 1, 2 + i % 40, i));
        }
        Assert.Null(AssertSame(Bytes(lines)).Code);
    }

    /// <summary>Numbers of nine and ten digits are past what the direct reading counts, and are read as before.</summary>
    [Fact]
    public void Numbers_of_nine_and_ten_digits_are_the_general_readers()
    {
        List<string> lines = Prelude();
        for (int i = 0; i < 200; i++)
            lines.Add(App(i % 40 + 2, 3, FirstFree + i));
        int next = FirstFree + 200;
        foreach (string number in new[] { "123456789", "1234567890", "99999999999", "000000001", "00" })
        {
            var broken = new List<string>(lines)
            {
                "{\"app\":{\"arg\":" + number + ",\"fn\":2},\"ie\":" + next + "}",
            };
            for (int i = 1; i <= 8; i++)
                broken.Add(App(2, 3, next + i));
            AssertSame(Bytes(broken));
            var brokenFn = new List<string>(lines)
            {
                "{\"app\":{\"arg\":2,\"fn\":" + number + "},\"ie\":" + next + "}",
            };
            for (int i = 1; i <= 8; i++)
                brokenFn.Add(App(2, 3, next + i));
            AssertSame(Bytes(brokenFn));
        }
    }

    public static IEnumerable<object[]> AppVariants()
    {
        // {0} is the right index for the line.
        yield return ["""{"app":{"arg":3,"fn":2},"ie":{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":0{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":{0}0}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":1{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":{0}1}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":-{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":{0} }"""];
        yield return ["""{"app":{"arg":3,"fn":2}, "ie":{0}}"""];
        yield return ["""{"app": {"arg":3,"fn":2},"ie":{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":{0}}\r"""];
        yield return ["""{"app":{"arg":03,"fn":2},"ie":{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":02},"ie":{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":{0},"x":1}"""];
        yield return ["""{"app":{"fn":2,"arg":3},"ie":{0}}"""];
        yield return ["""{"app":{"arg":3},"ie":{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":2}}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":{0}"""];
        yield return ["""{"app":{"arg":3.0,"fn":2},"ie":{0}}"""];
        yield return ["""{"app":{"arg":3e0,"fn":2},"ie":{0}}"""];
        yield return ["""{"app":{"arg":"3","fn":2},"ie":{0}}"""];
        yield return ["""{"app":{"arg":{FWD},"fn":2},"ie":{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":{FWD}},"ie":{0}}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":{PAST}}"""];
        yield return ["""{"app":{"arg":3,"fn":2},"ie":{PREV}}"""];
    }

    [Theory]
    [MemberData(nameof(AppVariants))]
    public void A_line_not_exactly_the_writers_in_a_run_of_applications_is_read_as_the_general_reader_reads_it(string template)
    {
        foreach (int position in new[] { 0, 1, 9, 10, 11, 99, 100, 101, 400 })
        {
            List<string> lines = Prelude();
            for (int i = 0; i < position; i++)
                lines.Add(App(i % 40 + 2, 3, FirstFree + i));
            int ie = FirstFree + position;
            string bad = template
                .Replace("{FWD}", (ie + 1).ToString())
                .Replace("{PAST}", (ie + 10).ToString())
                .Replace("{PREV}", (ie - 1).ToString())
                .Replace("{0}", ie.ToString());
            if (bad.EndsWith("\\r", StringComparison.Ordinal))
                bad = bad[..^2] + "\r";
            lines.Add(bad);
            for (int i = 1; i <= 8; i++)
                lines.Add(App(2, 3, ie + i));
            AssertSame(Bytes(lines));
        }
    }

    [Fact]
    public void Every_byte_of_the_forall_prefix_is_checked()
    {
        string valid = Forall("default", 2, 1, 0, FirstFree);
        for (int i = 0; i < valid.IndexOf("default", StringComparison.Ordinal); i++)
        {
            var lines = Prelude();
            lines.Add(valid[..i] + "X" + valid[(i + 1)..]);
            for (int j = 1; j <= 8; j++) lines.Add(App(0, 1, FirstFree + j));
            AssertSame(Bytes(lines));
        }
    }

    [Theory]
    [InlineData("1")]
    [InlineData("0,1")]
    [InlineData("1,0,1")]
    [InlineData("1,")]
    [InlineData("1,01")]
    [InlineData("1,5")]
    public void Constant_universes_and_fallback_match_the_general_reader(string levels)
    {
        var lines = Prelude();
        lines.Add($$"""{"const":{"name":1,"us":[{{levels}}]},"ie":42}""");
        for (int j = 1; j <= 8; j++) lines.Add(App(0, 1, FirstFree + j));
        AssertSame(Bytes(lines));
    }

    public static IEnumerable<object[]> BinderVariants()
    {
        yield return ["""{"forallE":{"binderInfo":"default","body":2,"name":3,"type":2},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"strictImplicit","body":2,"name":3,"type":2},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"bogus","body":2,"name":3,"type":2},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"Default","body":2,"name":3,"type":2},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","body":2,"name":3,"type":2},"ie":{PREV}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","body":{FWD},"name":3,"type":2},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","body":2,"name":3,"type":{FWD}},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","body":2,"name":99999,"type":2},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","body":2,"name":0,"type":2},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","name":3,"body":2,"type":2},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","body":2,"name":3},"ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","body":2,"name":3,"type":2},"ie":0{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","body":2,"name":3,"type":2}, "ie":{0}}"""];
        yield return ["""{"forallE":{"binderInfo":"default","body":2,"name":3,"type":2},"ie":{0}}\r"""];
        yield return ["""{"ie":{0},"lam":{"binderInfo":"implicit","body":2,"name":3,"type":2}}"""];
        yield return ["""{"ie":{0},"lam":{"binderInfo":"instImplicit","body":2,"name":3,"type":2}}"""];
        yield return ["""{"ie":{0},"lam":{"binderInfo":"strictImplicit","body":2,"name":3,"type":2}}"""];
        yield return ["""{"ie":{0},"lam":{"binderInfo":"bogus","body":2,"name":3,"type":2}}"""];
        yield return ["""{"ie":{PREV},"lam":{"binderInfo":"default","body":2,"name":3,"type":2}}"""];
        yield return ["""{"ie":0{0},"lam":{"binderInfo":"default","body":2,"name":3,"type":2}}"""];
        yield return ["""{"ie":{0},"lam":{"binderInfo":"default","body":{FWD},"name":3,"type":2}}"""];
        yield return ["""{"ie":{0},"lam":{"binderInfo":"default","body":2,"name":3,"type":{FWD}}}"""];
        yield return ["""{"ie":{0},"lam":{"binderInfo":"default","body":2,"name":70000,"type":2}}"""];
        yield return ["""{"ie":{0},"lam":{"binderInfo":"default","body":2,"name":3,"type":2}}\r"""];
        yield return ["""{"ie":{0},"lam":{"binderInfo":"default","body":2,"name":3,"type":2},"x":0}"""];
        yield return ["""{"ie":{0}, "lam":{"binderInfo":"default","body":2,"name":3,"type":2}}"""];
    }

    [Theory]
    [MemberData(nameof(BinderVariants))]
    public void A_binder_line_not_exactly_the_writers_in_a_run_is_read_as_the_general_reader_reads_it(string template)
    {
        foreach (int position in new[] { 0, 5, 9, 10, 98, 99, 100, 300 })
        {
            List<string> lines = Prelude();
            for (int i = 0; i < position; i++)
                lines.Add(i % 3 == 0 ? Forall("default", 2, 3, 4, FirstFree + i) : App(i % 40 + 2, 3, FirstFree + i));
            int ie = FirstFree + position;
            string bad = template
                .Replace("{FWD}", (ie + 1).ToString())
                .Replace("{PREV}", (ie - 1).ToString())
                .Replace("{0}", ie.ToString());
            if (bad.EndsWith("\\r", StringComparison.Ordinal))
                bad = bad[..^2] + "\r";
            lines.Add(bad);
            for (int i = 1; i <= 8; i++)
                lines.Add(App(2, 3, ie + i));
            AssertSame(Bytes(lines));
        }
    }

    [Fact]
    public void A_run_after_an_index_that_is_not_the_next_one_is_the_general_readers()
    {
        List<string> lines = Prelude();
        for (int i = 0; i < 300; i++)
            lines.Add(App(i % 40 + 2, 3, FirstFree + i));
        // An index skipped, then a long run that would continue from the wrong count.
        for (int i = 301; i < 600; i++)
            lines.Add(App(i % 40 + 2, 3, FirstFree + i));
        Outcome outcome = AssertSame(Bytes(lines));
        Assert.Equal(ExportErrorCode.NonSequentialIndex, outcome.Code);
    }

    // ---- names ----------------------------------------------------------

    private static byte[] NameFile(IEnumerable<string> nameLines, IEnumerable<string>? tail = null)
    {
        var lines = new List<string> { Header };
        lines.AddRange(nameLines);
        if (tail is not null) lines.AddRange(tail);
        return Encoding.UTF8.GetBytes(string.Join('\n', lines) + "\n");
    }

    [Fact]
    public void Names_of_every_shape_in_a_run_are_the_same_names()
    {
        var lines = new List<string>();
        int index = 1;
        var random = new Random(5);
        for (int n = 0; n < 3000; n++)
        {
            int pre = n == 0 ? 0 : random.Next(index);
            string text = random.Next(12) switch
            {
                0 => "caf\u00e9",
                1 => "\\\"quoted\\\"",
                2 => "tab\\there",
                3 => "\\u0041bc",
                4 => new string('x', 30 + random.Next(150)),
                5 => "",
                6 => "\u03b1\u03b2\u03b3",
                7 => "a b",
                8 => "\ud83d\ude00",
                _ => "name" + n,
            };
            if (random.Next(10) == 0)
                lines.Add("{\"in\":" + index + ",\"num\":{\"i\":" + random.Next(100000) + ",\"pre\":" + pre + "}}");
            else
                lines.Add("{\"in\":" + index + ",\"str\":{\"pre\":" + pre + ",\"str\":\"" + text + "\"}}");
            index++;
        }
        Assert.Null(AssertSame(NameFile(lines)).Code);
    }

    [Fact]
    public void Names_with_text_that_is_not_valid_utf8_or_not_closed_are_the_general_readers()
    {
        var good = new List<string>();
        for (int i = 1; i <= 150; i++)
            good.Add("{\"in\":" + i + ",\"str\":{\"pre\":0,\"str\":\"name" + i + "\"}}");

        var cases = new List<byte[]>();
        byte[] head = Encoding.UTF8.GetBytes(Header + "\n" + string.Join('\n', good) + "\n");
        foreach (byte[] text in new[]
        {
            new byte[] { 0xFF },
            new byte[] { 0xC3 },
            new byte[] { 0xC0, 0x80 },
            new byte[] { 0xED, 0xA0, 0x80 },
            new byte[] { 0x01 },
            new byte[] { 0x7F },
        })
        {
            var all = new List<byte>(head);
            all.AddRange(Encoding.UTF8.GetBytes("{\"in\":151,\"str\":{\"pre\":0,\"str\":\"ab"));
            all.AddRange(text);
            all.AddRange(Encoding.UTF8.GetBytes("cd\"}}\n"));
            for (int i = 152; i < 170; i++)
                all.AddRange(Encoding.UTF8.GetBytes("{\"in\":" + i + ",\"str\":{\"pre\":0,\"str\":\"z" + i + "\"}}\n"));
            cases.Add(all.ToArray());
        }
        foreach (byte[] bytes in cases)
            AssertSame(bytes);

        var tail = new List<string>
        {
            """{"in":151,"str":{"pre":0,"str":"unclosed}}""",
            """{"in":151,"str":{"pre":0,"str":"x"},"y":1}""",
            """{"in":151,"str":{"pre":151,"str":"x"}}""",
            """{"in":151,"str":{"pre":0,"str":"x"}}  """,
            """{"in":0151,"str":{"pre":0,"str":"x"}}""",
            """{"in":152,"str":{"pre":0,"str":"x"}}""",
            """{"in":151,"str":{"pre":-1,"str":"x"}}""",
            """{"in":151,"str":{"str":"x","pre":0}}""",
            """{"in":151,"str":{"pre":0,"str":"x"}}"""+"\r",
        };
        foreach (string bad in tail)
        {
            var lines = new List<string>(good) { bad };
            for (int i = 152; i < 170; i++)
                lines.Add("{\"in\":" + i + ",\"str\":{\"pre\":0,\"str\":\"z" + i + "\"}}");
            AssertSame(NameFile(lines));
        }
    }

    [Fact]
    public void Names_with_the_same_text_are_one_name_either_way()
    {
        var lines = new List<string>();
        for (int i = 1; i <= 400; i++)
            lines.Add("{\"in\":" + i + ",\"str\":{\"pre\":0,\"str\":\"dup" + (i % 7) + "\"}}");
        AssertSame(NameFile(lines));
    }

    /// <summary>
    /// Names whose texts differ only in what a weak hash would drop (a tail of one to three
    /// characters, the length, a swap of two words) are told apart.
    /// </summary>
    [Fact]
    public void Names_that_differ_in_tails_lengths_and_word_order_are_told_apart()
    {
        var texts = new List<string>();
        string baseText = "abcdefgh";
        for (int len = 0; len <= 40; len++)
        {
            texts.Add(new string('a', len));
            texts.Add(new string('\u0100', len));
        }
        for (int i = 1; i < 9; i++)
        {
            texts.Add(baseText[..i]);
            texts.Add(baseText[i..] + baseText[..i]);
        }
        texts.Add("abcdefgh");
        texts.Add("efghabcd");
        texts.Add("abcdefg");
        texts.Add("abcdefg\0");
        var table = new NameTable();
        var seen = new Dictionary<string, NameId>();
        foreach (string text in texts)
        {
            NameId id = table.FromParts(text);
            Assert.Equal(id, table.FromParts(text));
            if (seen.TryGetValue(text, out NameId prior))
                Assert.Equal(prior, id);
            seen[text] = id;
        }
        var distinct = new HashSet<NameId>(seen.Values);
        Assert.Equal(seen.Count, distinct.Count);
        for (int i = 0; i < 20000; i++)
        {
            string text = "x" + i + new string('q', i % 11);
            NameId id = table.FromParts(text);
            Assert.Equal(text, table.Format(id));
        }
    }

    [Fact]
    public void Every_byte_of_app_lam_forall_const_lines_is_validated_differentially()
    {
        static void CheckAllByteMutations(List<string> prefix, string target, int ie)
        {
            byte[] rawTarget = Encoding.UTF8.GetBytes(target);
            var tail = new List<string>();
            for (int j = 1; j <= 8; j++) tail.Add(App(0, 1, ie + j));
            byte[] headBytes = Encoding.UTF8.GetBytes(string.Join('\n', prefix) + "\n");
            byte[] tailBytes = Encoding.UTF8.GetBytes("\n" + string.Join('\n', tail) + "\n");

            byte[] mutations = [(byte)'X', (byte)' ', (byte)'0', 0x00, 0x7F, (byte)'\r'];
            for (int i = 0; i < rawTarget.Length; i++)
            {
                foreach (byte mut in mutations)
                {
                    if (rawTarget[i] == mut) continue;
                    var all = new byte[headBytes.Length + rawTarget.Length + tailBytes.Length];
                    headBytes.CopyTo(all, 0);
                    rawTarget.CopyTo(all, headBytes.Length);
                    all[headBytes.Length + i] = mut;
                    tailBytes.CopyTo(all, headBytes.Length + rawTarget.Length);
                    AssertSame(all);
                }
            }

            // Also test CRLF, trailing space, and extra property right before closing brace.
            foreach (string extra in new[] { target + "\r", target + " ", target[..^1] + ",\"z\":0}" })
            {
                var lines = new List<string>(prefix) { extra };
                lines.AddRange(tail);
                AssertSame(Bytes(lines));
            }
        }

        // Test at ie = 42 (2 digits), 99 -> 100 (carry boundary), and 1000 (4 digits).
        List<string> basePrelude = Prelude();
        CheckAllByteMutations(basePrelude, App(2, 3, FirstFree), FirstFree);
        CheckAllByteMutations(basePrelude, Forall("default", 2, 1, 0, FirstFree), FirstFree);
        CheckAllByteMutations(basePrelude, Forall("implicit", 2, 1, 0, FirstFree), FirstFree);
        CheckAllByteMutations(basePrelude, Forall("instImplicit", 2, 1, 0, FirstFree), FirstFree);
        CheckAllByteMutations(basePrelude, Lam("default", 2, 1, 0, FirstFree), FirstFree);
        CheckAllByteMutations(basePrelude, Lam("implicit", 2, 1, 0, FirstFree), FirstFree);
        CheckAllByteMutations(basePrelude, Lam("instImplicit", 2, 1, 0, FirstFree), FirstFree);
        CheckAllByteMutations(basePrelude, """{"const":{"name":1,"us":[]},"ie":42}""", FirstFree);
        CheckAllByteMutations(basePrelude, """{"const":{"name":1,"us":[1]},"ie":42}""", FirstFree);
        CheckAllByteMutations(basePrelude, """{"const":{"name":1,"us":[0,1]},"ie":42}""", FirstFree);

        // Advance right to ie = 100 (3-digit carry boundary).
        var to100 = Prelude();
        for (int ie = FirstFree; ie < 100; ie++) to100.Add(App(2, 3, ie));
        CheckAllByteMutations(to100, App(99, 98, 100), 100);
        CheckAllByteMutations(to100, Lam("default", 99, 100, 98, 100), 100);
        CheckAllByteMutations(to100, Forall("implicit", 99, 100, 98, 100), 100);
        CheckAllByteMutations(to100, """{"const":{"name":100,"us":[]},"ie":100}""", 100);
    }

    [Fact]
    public void Every_byte_of_name_str_and_num_lines_is_validated_differentially()
    {
        static void CheckNameMutations(int targetIndex, string target)
        {
            var prefix = new List<string> { Header };
            for (int i = 1; i < targetIndex; i++)
                prefix.Add("{\"in\":" + i + ",\"str\":{\"pre\":0,\"str\":\"n" + i + "\"}}");
            var tail = new List<string>();
            for (int i = targetIndex + 1; i <= targetIndex + 10; i++)
                tail.Add("{\"in\":" + i + ",\"str\":{\"pre\":0,\"str\":\"t" + i + "\"}}");

            byte[] headBytes = Encoding.UTF8.GetBytes(string.Join('\n', prefix) + "\n");
            byte[] rawTarget = Encoding.UTF8.GetBytes(target);
            byte[] tailBytes = Encoding.UTF8.GetBytes("\n" + string.Join('\n', tail) + "\n");

            byte[] mutations = [(byte)'X', (byte)' ', (byte)'0', 0x1F, 0x7F, 0x80, (byte)'"', (byte)'\\', (byte)'\r'];
            for (int i = 0; i < rawTarget.Length; i++)
            {
                foreach (byte mut in mutations)
                {
                    if (rawTarget[i] == mut) continue;
                    var all = new byte[headBytes.Length + rawTarget.Length + tailBytes.Length];
                    headBytes.CopyTo(all, 0);
                    rawTarget.CopyTo(all, headBytes.Length);
                    all[headBytes.Length + i] = mut;
                    tailBytes.CopyTo(all, headBytes.Length + rawTarget.Length);
                    AssertSame(all);
                }
            }
        }

        CheckNameMutations(10, """{"in":10,"str":{"pre":9,"str":"abc"}}""");
        CheckNameMutations(100, """{"in":100,"str":{"pre":99,"str":"def"}}""");
        CheckNameMutations(10, """{"in":10,"num":{"i":42,"pre":9}}""");
        CheckNameMutations(100, """{"in":100,"num":{"i":9223372036854775807,"pre":99}}""");
    }

    [Fact]
    public void Carry_boundaries_for_exprs_and_names_match_the_general_reader()
    {
        // Cross 9->10, 19->20, ..., 89->90, 99->100, 109->110, ..., 999->1000, 1099->1100
        // for both ConsumeNameRun (str + short num + 64-bit num) and ConsumeRun (app + lam + forallE + const).
        var lines = new List<string> { Header };
        for (int i = 1; i <= 1150; i++)
        {
            if (i % 7 == 0)
                lines.Add("{\"in\":" + i + ",\"num\":{\"i\":" + (i * 17) + ",\"pre\":" + (i - 1) + "}}");
            else if (i % 19 == 0)
                lines.Add("{\"in\":" + i + ",\"num\":{\"i\":" + (10_000_000_000L + i) + ",\"pre\":" + (i - 1) + "}}");
            else
                lines.Add("{\"in\":" + i + ",\"str\":{\"pre\":" + (i % Math.Min(i, 10)) + ",\"str\":\"nm" + i + "\"}}");
        }
        lines.Add("""{"il":1,"succ":0}""");
        lines.Add("""{"ie":0,"sort":1}""");
        lines.Add("""{"bvar":0,"ie":1}""");
        lines.Add("""{"bvar":15,"ie":2}""");
        for (int ie = 3; ie <= 1150; ie++)
        {
            switch (ie % 6)
            {
                case 0: lines.Add(App(ie - 1, ie % 3, ie)); break;
                case 1: lines.Add(Forall("default", ie - 1, ie, 0, ie)); break;
                case 2: lines.Add(Lam("implicit", ie - 1, ie, 0, ie)); break;
                case 3: lines.Add("{\"const\":{\"name\":" + ie + ",\"us\":[]},\"ie\":" + ie + "}"); break;
                case 4: lines.Add("{\"const\":{\"name\":" + ie + ",\"us\":[1]},\"ie\":" + ie + "}"); break;
                default: lines.Add(Lam("instImplicit", ie - 1, ie, 0, ie)); break;
            }
        }
        Assert.Null(AssertSame(Bytes(lines)).Code);

        // Exact 128-byte buffer boundaries and near-128-byte name lines across multiple chunk sizes.
        var near128 = new List<string> { Header };
        for (int i = 1; i <= 60; i++)
        {
            int strLen = 70 + (i % 35); // produces lines spanning ~100..135 bytes
            near128.Add("{\"in\":" + i + ",\"str\":{\"pre\":0,\"str\":\"" + new string('a', strLen) + "\"}}");
        }
        near128.Add("""{"il":1,"succ":0}""");
        near128.Add("""{"ie":0,"sort":1}""");
        for (int ie = 1; ie <= 200; ie++)
            near128.Add(ie % 4 == 0 ? Lam("default", ie - 1, 1, 0, ie) : App(ie - 1, 0, ie));
        byte[] near128Bytes = Bytes(near128);
        foreach (int chunk in new[] { 64, 127, 128, 129, 130, 255, 256, 257 })
            Assert.Null(AssertSame(near128Bytes, chunk).Code);
    }
}
