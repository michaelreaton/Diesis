// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Numerics;
using System.Text;
using Xunit;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo.Tests;

/// <summary>The reader has a fast way for the lines that are written as lean4export writes them. Both ways have to say the same about every line.</summary>
public sealed class ReaderTests
{
    private static readonly string s_sample = Path.Combine(AppContext.BaseDirectory, "sample.ndjson");

    private static (string Refusal, List<int> Declarations) Read(Core machine, string path, bool allLinesAlike)
    {
        try
        {
            return ("", ExportFile.Read(new Trees(machine), path, allLinesAlike));
        }
        catch (Exception error) when (error is RejectedException or DeclinedException or InvalidOperationException or ArgumentException or OverflowException)
        {
            return ($"{error.GetType().Name}: {error.Message}", []);
        }
    }

    /// <summary>The same machine reads the file both ways, so equal declarations are equal numbers.</summary>
    private static string BothWays(string path)
    {
        var machine = new Core();
        (string refusal, List<int> declarations) = Read(machine, path, false);
        (string otherRefusal, List<int> others) = Read(machine, path, true);
        Assert.Equal(otherRefusal, refusal);
        Assert.Equal(others, declarations);
        return refusal;
    }

    [Fact]
    public void BothWaysGiveTheSameDeclarations() => Assert.Equal("", BothWays(s_sample));

    /// <summary>The fast way reads at most nine digits. Whatever else there is, it leaves to the other one, and stays where it is.</summary>
    [Theory]
    [InlineData("0,", 0, ",")]
    [InlineData("7", 7, "")]
    [InlineData("1023:", 1023, ":")]
    [InlineData("123456789}", 123456789, "}")]
    [InlineData("999999999", 999999999, "")]
    [InlineData("1234567890", null, "1234567890")]
    [InlineData("4294967296", null, "4294967296")]
    [InlineData("012", null, "012")]
    [InlineData("00", null, "00")]
    [InlineData("-1", null, "-1")]
    [InlineData("", null, "")]
    [InlineData("9/", 9, "/")]
    [InlineData("9:", 9, ":")]
    [InlineData("9\u00b0", 9, "\u00b0")]
    [InlineData("/", null, "/")]
    [InlineData(":", null, ":")]
    [InlineData("\u0000", null, "\u0000")]
    [InlineData("\u0080", null, "\u0080")]
    [InlineData("\u00b0", null, "\u00b0")]
    [InlineData("\u00b9", null, "\u00b9")]
    [InlineData("\u00ff", null, "\u00ff")]
    public void ANumberIsReadAsItStandsThere(string text, int? expected, string rest)
    {
        // One byte for each character.
        var line = new LineReader(Encoding.Latin1.GetBytes(text));
        Assert.Equal(expected, line.Number(out int number) ? number : null);
        Assert.True(line.Is(Encoding.Latin1.GetBytes(rest)) && line.IsAtEnd);
    }

    /// <summary>The proof is about callers that hand in no larger ones, so the reader sees to it.</summary>
    [Fact]
    public void ANumberThatIsTooLargeForTheMachineIsDeclined()
    {
        var machine = new Core();
        var trees = new Trees(machine);
        BigInteger number = BigInteger.One << (Trees.MostBits - 1);
        Assert.Equal(number, machine.GetNumber(trees.Number(number)));
        Assert.Throws<DeclinedException>(() => trees.Number(number << 1));
    }

    public static TheoryData<string, string> Lines => new()
    {
        { "{\"app\":{\"arg\":1,\"fn\":1},\"ie\":900}", "" },
        { "{\"app\":{\"arg\":1,\"fn\":1},\"ie\":0900}", "refused" },
        { "{\"app\":{\"arg\":01,\"fn\":1},\"ie\":900}", "refused" },
        { "{\"app\":{\"arg\":-1,\"fn\":1},\"ie\":900}", "refused" },
        { "{\"app\":{\"arg\":-0,\"fn\":1},\"ie\":900}", "" },
        { "{\"app\":{\"arg\":1.0,\"fn\":1},\"ie\":900}", "refused" },
        { "{\"app\":{\"arg\":1e0,\"fn\":1},\"ie\":900}", "refused" },
        { "{\"app\":{\"arg\":899,\"fn\":1},\"ie\":900}", "refused" },
        { "{\"app\":{\"arg\":1,\"fn\":1},\"ie\":1}", "refused" },
        { "{\"app\":{\"arg\":1,\"fn\":1},\"ie\":99999999999999999999}", "" },
        { "{\"app\":{\"arg\":1,\"fn\":1},\"ie\":900} ", "" },
        { "{\"app\":{\"arg\":1,\"fn\":1},\"ie\":900}\r", "" },
        { "{\"app\":{\"arg\":1,\"fn\":1},\"ie\":900}}", "refused" },
        { "{\"app\":{\"arg\":1,\"fn\":1},\"ie\":900", "refused" },
        { "{\"app\":{\"fn\":1,\"arg\":1},\"ie\":900}", "" },
        { "{\"app\":{\"arg\":1,\"fn\":1,\"fn\":1},\"ie\":900}", "refused" },
        { "{\"in\":900,\"str\":{\"pre\":0,\"str\":\"a\"}}", "" },
        { "{\"in\":900,\"str\":{\"pre\":0,\"str\":\"\\u0061\"}}", "" },
        { "{\"in\":900,\"str\":{\"pre\":0,\"str\":\"\\ud800\"}}", "refused" },
        { "{\"in\":900,\"str\":{\"pre\":0,\"str\":\"\t\"}}", "refused" },
        { "{\"in\":900,\"str\":{\"pre\":0,\"str\":\"é\"}}", "" },
        { "{\"in\":900,\"str\":{\"pre\":0,\"str\":\"\"}}", "" },
        { "{\"in\":0,\"str\":{\"pre\":0,\"str\":\"a\"}}", "refused" },
        { "{\"in\":900,\"num\":{\"i\":0,\"pre\":0}}", "" },
        { "{\"in\":900,\"num\":{\"i\":9999999999,\"pre\":0}}", "" },
        { "{\"const\":{\"name\":1,\"us\":[]},\"ie\":900}", "" },
        { "{\"const\":{\"name\":1,\"us\":[0,0]},\"ie\":900}", "" },
        { "{\"const\":{\"name\":1,\"us\":[0,]},\"ie\":900}", "refused" },
        { "{\"const\":{\"name\":1,\"us\":[,0]},\"ie\":900}", "refused" },
        { "{\"ie\":900,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":1,\"type\":1}}", "" },
        { "{\"ie\":900,\"lam\":{\"binderInfo\":\"defaults\",\"body\":1,\"name\":1,\"type\":1}}", "refused" },
        { "{\"forallE\":{\"binderInfo\":\"instImplicit\",\"body\":1,\"name\":1,\"type\":1},\"ie\":900}", "" },
        { "{\"forallE\":{\"binderInfo\":\"strictImplicit\",\"body\":1,\"name\":1},\"ie\":900}", "refused" },
        { "{\"ie\":900,\"letE\":{\"body\":1,\"name\":1,\"nondep\":true,\"type\":1,\"value\":1}}", "" },
        { "{\"ie\":900,\"letE\":{\"body\":1,\"name\":1,\"nondep\":0,\"type\":1,\"value\":1}}", "refused" },
    };

    [Theory]
    [MemberData(nameof(Lines))]
    public void BothWaysSayTheSameAboutALine(string line, string expected)
    {
        string path = Path.GetTempFileName();
        try
        {
            File.WriteAllText(path, File.ReadAllText(s_sample).TrimEnd('\n') + "\n" + line);
            Assert.Equal(expected, BothWays(path) == "" ? "" : "refused");
        }
        finally
        {
            File.Delete(path);
        }
    }
}
