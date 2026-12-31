// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The index of a name read in place is compared with a text that moves on by one for each line, and by a
/// carry at each ten. These hold it to what the general reader says, wherever a run of names starts or ends.
/// </summary>
public sealed class NamesAcrossTensTests
{
    private static (ExportFile? File, long Lines, string? Error) Run(byte[] bytes, bool plain, int chunk)
    {
        var reader = new ExportReader(new ExportReaderOptions
        {
            ReadPlainRecords = plain, DecodeAhead = false, InternLoadedNodes = false, ReadChunkBytes = chunk,
        });
        try { return (reader.Read(new MemoryStream(bytes)), reader.Lines, null); }
        catch (ExportFormatException e) { return (null, reader.Lines, $"{e.Code} at {e.Line}: {e.Message}"); }
    }

    private static string? Same(List<string> lines, int chunk = 1 << 20)
    {
        byte[] bytes = Encoding.Latin1.GetBytes(string.Join('\n', lines) + "\n");
        var general = Run(bytes, false, chunk);
        var direct = Run(bytes, true, chunk);
        Assert.Equal(general.Error, direct.Error);
        Assert.Equal(general.Lines, direct.Lines);
        if (general.File is not { } one) return general.Error;
        NameTable a = one.Names, b = direct.File!.Names;
        Assert.Equal(a.Count, b.Count);
        for (int i = 0; i < a.Count; i++)
            if (a.Format(new NameId(i)) != b.Format(new NameId(i))) Assert.Fail($"{i}: {a.Format(new NameId(i))} and {b.Format(new NameId(i))}");
        return null;
    }

    private static string Line(string index, int i, bool other = false) => (other, i % 4) switch
    {
        (true, _) => $"{{\"str\":{{\"pre\":{i / 2},\"str\":\"o{i}\"}},\"in\":{index}}}",
        (_, 3) => $"{{\"in\":{index},\"num\":{{\"i\":{i},\"pre\":{i / 3}}}}}",
        _ => $"{{\"in\":{index},\"str\":{{\"pre\":{i / 2},\"str\":\"n{i}\"}}}}",
    };

    // Runs of every length up to thirty, one after another, so that each starts and ends at every place in
    // ten. Between them is a line of another kind, or a name that only the general reader takes.
    [Theory]
    [InlineData(1 << 20)]
    [InlineData(700)]
    public void Runs_that_start_and_end_anywhere_are_read_alike(int chunk)
    {
        foreach (bool other in new[] { false, true })
        {
            var lines = new List<string> { ReaderTests.Header };
            int i = 1, levels = 0;
            while (i < 10_100)
                for (int length = 1; length <= 30; length++)
                {
                    for (int k = 0; k < length; k++, i++) lines.Add(Line($"{i}", i));
                    if (other) lines.Add(Line($"{i}", i++, true));
                    else lines.Add($"{{\"il\":{++levels},\"succ\":0}}");
                }
            Assert.Null(Same(lines, chunk));
        }
    }

    // The text of the index before with one more in its last digit, without the carry, or with a carry that is
    // not due. It is refused at every index, however long ago the run began.
    [Theory]
    [InlineData(2, 131)]
    [InlineData(990, 1012)]
    [InlineData(9_990, 10_002)]
    public void An_index_with_a_wrong_carry_is_refused(int from, int to)
    {
        for (int at = from; at < to; at++)
        {
            foreach (int back in new[] { 0, 1, 4, 9, 11 })
            {
                var start = new List<string> { ReaderTests.Header };
                for (int i = 1; i < at; i++) start.Add(Line($"{i}", i, i == at - back));
                foreach (string index in Wrong(at))
                {
                    List<string> lines = [.. start, Line(index, at)];
                    for (int i = at + 1; i < at + 14; i++) lines.Add(Line($"{i}", i));
                    Assert.NotNull(Same(lines));
                }
            }
        }
    }

    private static IEnumerable<string> Wrong(int at)
    {
        string right = $"{at}";
        foreach (int carry in new[] { 0, 1, 2 })
        {
            char[] text = $"{at - 1}".ToCharArray();
            text[^1]++;
            if (carry > 0 && text.Length > carry)
            {
                text[^1] -= (char)10;
                for (int k = 1; k < carry; k++) text[^(k + 1)] -= (char)9;
                text[^(carry + 1)]++;
            }
            string index = new(text);
            if (index != right) yield return index;
        }
    }
}
