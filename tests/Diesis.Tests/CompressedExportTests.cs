// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading;
using Diesis.Cli;
using Diesis.Kernel;
using Diesis.Load;
using Xunit;
using SecondKernel = Diesis.Second.SecondKernel;

namespace Diesis.Tests;

/// <summary>
/// An export that gzip compressed gets the verdict of the text that is in it. One that is damaged or cut off gets none:
/// .NET gives what came out of it up to there without an error, and the first half of an export can be an export.
/// </summary>
public sealed class CompressedExportTests : IDisposable
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-gz-").FullName;

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    private static byte[] Gate => File.ReadAllBytes(ExportText.FixturePath("gate-a.ndjson"));

    private static byte[] Pack(byte[] text, CompressionLevel level = CompressionLevel.Optimal)
    {
        using var file = new MemoryStream();
        using (var gzip = new GZipStream(file, level)) gzip.Write(text);
        return file.ToArray();
    }

    private string Write(string name, byte[] bytes)
    {
        string path = Path.Combine(_dir, name);
        File.WriteAllBytes(path, bytes);
        return path;
    }

    /// <summary>What a run says about the export: what it holds, both kernels, the gate and the verdict, without the time it took.</summary>
    private static string[] Report(string output)
        => [.. output.Split('\n').SkipWhile(static line => !line.StartsWith("  exporter ", StringComparison.Ordinal)).Take(2)
            .Concat(output.Split('\n').SkipWhile(static line => line is not "Gate"))
            .Concat(output.Split('\n').Where(static line => Regex.IsMatch(line, "^(FIRST|SECOND|VERDICT|REJECTED|DECLINED) ")))
            .Select(static line => Regex.Replace(line, @"\d+\.\d+ ?s\b", "N s"))];

    private static byte[] Spoiled(string what)
    {
        string text = Encoding.UTF8.GetString(Gate);
        return Encoding.UTF8.GetBytes(what switch
        {
            "accepted" => text,
            // The first name of a declaration that the file has twice.
            "twice" => text + text[(text.TrimEnd('\n').LastIndexOf('\n') + 1)..],
            "no JSON" => text + "{\"in\":\n",
            "other format" => Regex.Replace(text, "(?<=\"format\":\\{\"version\":\")[0-9.]+", "9.1.0"),
            _ => throw new ArgumentOutOfRangeException(nameof(what)),
        });
    }

    [Theory]
    [InlineData("accepted", 0)]
    [InlineData("twice", 1)]
    [InlineData("no JSON", 1)]
    [InlineData("other format", 2)]
    public void It_gets_the_report_of_the_plain_file(string what, int expected)
    {
        byte[] text = Spoiled(what);
        string plain = Write("plain.ndjson", text), packed = Write("packed.ndjson.gz", Pack(text));
        foreach (string[] options in new string[][] { ["--second", "all"], ["--jobs", "3"], ["--all-theorems", "--allow-axioms", "propext,Quot.sound,Classical.choice"] })
        {
            (int exit, string output, _) = Cli.Run(["--check-export", plain, .. options]);
            (int packedExit, string packedOutput, string error) = Cli.Run(["--check-export", packed, .. options]);
            if (!options.Contains("--all-theorems")) Assert.Equal(expected, exit);
            Assert.Equal(exit, packedExit);
            Assert.Equal(Report(output), Report(packedOutput));
            Assert.Contains(Cli.LastLine(output), packedOutput, StringComparison.Ordinal);
            Assert.Equal("", error);
            if (options[0] == "--second" && expected == 0) Assert.Contains("a second kernel, written apart from the first, checked all", packedOutput, StringComparison.Ordinal);
        }
    }

    /// <summary>A text that is an export up to each end of a line, in a file that holds it as it is.</summary>
    private static (byte[] File, int TextAt) Stored()
    {
        byte[] text = Encoding.UTF8.GetBytes(ProfileFixtures.Header + "\n" + "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"B\"}}\n");
        byte[] file = Pack(text, CompressionLevel.NoCompression);
        int at = file.AsSpan().IndexOf(text);
        Assert.True(at > 0);
        return (file, at);
    }

    [Fact]
    public void A_file_that_was_cut_off_is_never_accepted()
    {
        (byte[] file, int textAt) = Stored();
        int lines = 0;
        for (int length = 0; length < file.Length; length++)
        {
            string path = Write("cut.ndjson.gz", file[..length]);
            (int exit, string output, string error) = Cli.Run("--check-export", path);
            Assert.DoesNotContain("accepted", output, StringComparison.Ordinal);
            if (length < 2)
            {
                Assert.NotEqual(0, exit);
                continue;
            }
            Assert.Equal(CheckExport.ExitNoInput, exit);
            Assert.Contains("damaged, cut off", error, StringComparison.Ordinal);
            // What is left ends with a line: the text is an export, and .NET has no word about the rest.
            if (length > textAt && length <= file.Length - 8 && file[length - 1] == '\n')
            {
                lines++;
                Assert.Equal(0, Cli.Run("--check-export", Write("cut.ndjson", file[textAt..length])).Exit);
            }
        }
        Assert.Equal(3, lines);
        Assert.Equal(0, Cli.Run("--check-export", Write("whole.ndjson.gz", file)).Exit);
    }

    /// <summary>
    /// The text is complete lines, and the last four bytes of the file are its length by chance. So a reader that looks at the
    /// length alone takes it for a whole file.
    /// </summary>
    [Fact]
    public void A_file_that_was_cut_off_where_its_last_bytes_are_the_length_is_not_accepted()
    {
        // A block that holds its text as it is, and the first two bytes of the next block. Before them the text ends with "}\n".
        const int Length = 0x00000a7d;
        string line = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n";
        byte[] text = Encoding.UTF8.GetBytes(ProfileFixtures.Header + "\n" + line.PadLeft(Length - ProfileFixtures.Header.Length - 1));
        Assert.Equal(Length, text.Length);
        byte[] file = [0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 255, 0, Length & 255, Length >> 8, (~Length) & 255, (~Length >> 8) & 255, .. text, 0, 0];
        Assert.Equal(Length, BitConverter.ToInt32(file, file.Length - 4));

        Assert.Equal(0, Cli.Run("--check-export", Write("cut.ndjson", text)).Exit);
        (int exit, _, string error) = Cli.Run("--check-export", Write("cut.ndjson.gz", file));
        Assert.Equal(CheckExport.ExitNoInput, exit);
        Assert.Contains("damaged, cut off", error, StringComparison.Ordinal);

        // With the right checksum and length, and still without the block that has to come last. `gzip -d` says "unexpected end of file".
        Assert.Equal(CheckExport.ExitNoInput, Cli.Run("--check-export", Write("open.ndjson.gz", [.. file[..^2], .. Pack(text)[^8..]])).Exit);
        // The same bytes in a last block are a whole file.
        file[10] = 1;
        Assert.Equal(0, Cli.Run("--check-export", Write("closed.ndjson.gz", [.. file[..^2], .. Pack(text)[^8..]])).Exit);
    }

    public static TheoryData<string> Damages =>
    [
        "a wrong checksum", "a wrong length", "a byte behind it", "zeros behind it", "a second file behind it", "a second file that is cut off",
        "the same file behind it", "a short file twice", "bytes behind it that end as it does", "text that is no export and a wrong checksum", "another method", "an unknown mark",
    ];

    [Theory]
    [MemberData(nameof(Damages))]
    public void A_damaged_file_gets_no_verdict(string damage)
    {
        byte[] file = Pack(Gate);
        switch (damage)
        {
            case "a wrong checksum": file[^6] ^= 1; break;
            case "a wrong length": file[^2] ^= 1; break;
            case "a byte behind it": file = [.. file, 1]; break;
            case "zeros behind it": file = [.. file, .. new byte[20000]]; break;
            case "the same file behind it": file = [.. file, .. file]; break;
            // Short enough to be read at once, with all that stands behind the text.
            case "a short file twice":
                file = Pack([.. Encoding.UTF8.GetBytes(ProfileFixtures.Header), (byte)'\n']);
                file = [.. file, .. file];
                break;
            // `gzip -d` reads on where these two bytes stand, and .NET does not.
            case "bytes behind it that end as it does": file = [.. file, 0x1f, 0x9e, .. file[2..]]; break;
            case "text that is no export and a wrong checksum":
                // Long enough that the reader refuses the first line before it has seen the end.
                file = Pack([.. "no record\n"u8, .. Enumerable.Repeat((byte)' ', 6 << 20), (byte)'\n']);
                file[^6] ^= 1;
                break;
            case "another method": file[2] = 7; break;
            case "an unknown mark": file[3] |= 0x20; break;
            default:
                // Both halves one after the other are the whole text again.
                byte[] text = Gate;
                int half = text.AsSpan(0, text.Length / 2).LastIndexOf((byte)'\n') + 1;
                byte[] rest = Pack(text[half..]);
                file = [.. Pack(text[..half]), .. damage == "a second file behind it" ? rest : rest[..^3]];
                break;
        }
        string path = Write("damaged.ndjson.gz", file), json = Path.Combine(_dir, "report.json");
        foreach (string[] options in new string[][] { [], ["--jobs", "3"], ["--json", json] })
        {
            (int exit, string output, string error) = Cli.Run(["--check-export", path, .. options]);
            Assert.Equal(CheckExport.ExitNoInput, exit);
            Assert.DoesNotContain("accepted", output, StringComparison.Ordinal);
            Assert.Contains("If gzip -d can unpack it, check what comes out.", error, StringComparison.Ordinal);
        }
        Assert.Equal("no-input", Cli.Json(json).GetProperty("verdict").GetString());
        Assert.Throws<IOException>(() => ProofChecker.Check(path));
    }

    /// <summary>What may stand before the compressed part: more fields, a name, a comment and a checksum of all that.</summary>
    [Theory]
    [InlineData(0)]
    [InlineData(4)]
    [InlineData(8)]
    [InlineData(16)]
    [InlineData(2)]
    [InlineData(1 + 2 + 4 + 8 + 16)]
    public void The_beginning_of_the_file_may_say_more(int marks)
    {
        byte[] file = Pack(Gate);
        byte[] beginning =
        [
            .. file[..3], (byte)marks, .. file[4..10],
            .. (marks & 4) != 0 ? [5, 0, 1, 2, 0, 3, 4] : Array.Empty<byte>(),
            .. (marks & 8) != 0 ? "gate.ndjson\0"u8 : default,
            .. (marks & 16) != 0 ? "a comment\0"u8 : default,
        ];
        // The checksum of the format is at the end of a file that holds the same bytes, and here are its first two.
        byte[] own = (marks & 2) != 0 ? Pack(beginning)[^8..^6] : [];
        string path = Write("more.ndjson.gz", [.. beginning, .. own, .. file[10..]]);
        Assert.Equal(0, Cli.Run("--check-export", path).Exit);
        using (var gzip = new GZipStream(File.OpenRead(path), CompressionMode.Decompress))
        using (var text = new MemoryStream())
        {
            gzip.CopyTo(text);
            Assert.Equal(Gate, text.ToArray());
        }
        if (own.Length == 0) return;
        own[0] ^= 1;
        Assert.Equal(CheckExport.ExitNoInput, Cli.Run("--check-export", Write("more.ndjson.gz", [.. beginning, .. own, .. file[10..]])).Exit);
    }

    /// <summary>A reader that looks for the end of a long line begins at its start again after each read.</summary>
    [Fact]
    public void A_read_fills_the_buffer_as_that_of_a_plain_file_does()
    {
        byte[] text = new byte[3_000_000];
        new Random(7).NextBytes(text);
        using Stream lines = CompressedExport.Open(Write("noise.gz", Pack(text)));
        byte[] buffer = new byte[1 << 20];
        int[] reads = [lines.Read(buffer), lines.Read(buffer), lines.Read(buffer), lines.Read(buffer), lines.Read(buffer)];
        Assert.Equal([1 << 20, 1 << 20, text.Length - (2 << 20), 0, 0], reads);
    }

    [Fact]
    public void The_report_names_the_file_by_the_digest_of_the_file()
    {
        byte[] file = Pack(Gate);
        string path = Write("gate.ndjson.gz", file), json = Path.Combine(_dir, "report.json"), manifest = Path.Combine(_dir, "manifest.json");
        Assert.Equal(0, Cli.Run("--check-export", path, "--json", json, "--write-manifest", manifest).Exit);
        Assert.Equal(Fingerprint.Of(file).ToHex(), Cli.Json(json).GetProperty("export").GetProperty("sha256").GetString());

        string plain = Path.Combine(_dir, "plain.manifest.json");
        Assert.Equal(0, Cli.Run("--check-export", ExportText.FixturePath("gate-a.ndjson"), "--write-manifest", plain).Exit);
        static string[] Entries(string path) => [.. File.ReadAllLines(path).Where(static line => !line.Contains("gate", StringComparison.Ordinal) && !line.Contains("sha256", StringComparison.OrdinalIgnoreCase))];
        Assert.Equal(Entries(plain), Entries(manifest));
    }

    [Fact]
    public void The_other_commands_read_it_too()
    {
        string plain = ExportText.FixturePath("gate-a.ndjson"), packed = Write("gate.ndjson.gz", Pack(Gate)), json = Path.Combine(_dir, "changed.json");
        (int exit, string output, _) = Cli.Run("--changed", packed, "--json", json);
        Assert.Equal(0, exit);
        Assert.Contains("the export is compressed, and only a plain one can have a record", output, StringComparison.Ordinal);
        Assert.False(File.Exists(packed + ".checked"));

        Assert.Equal(Cli.Run("--compare", plain, plain).Exit, Cli.Run("--compare", packed, packed).Exit);
        string damaged = Write("damaged.ndjson.gz", Pack(Gate)[..^1]);
        (exit, _, string error) = Cli.Run("--compare", damaged, packed);
        Assert.Equal(CheckExport.ExitNoInput, exit);
        Assert.Contains($"{damaged} is compressed, and it is damaged, cut off", error, StringComparison.Ordinal);

        Assert.Equal(Cli.Run("--show", plain, "t_propext").Out, Cli.Run("--show", packed, "t_propext").Out);
        Assert.Contains("t_propext", Cli.Run("--show", packed, "t_propext").Out, StringComparison.Ordinal);
    }

    [Fact]
    public void The_library_reads_the_file_and_asks_for_plain_text_in_a_stream()
    {
        byte[] file = Pack(Gate);
        string path = Write("gate.ndjson.gz", file);
        Assert.Equal(CheckVerdict.Accepted, ProofChecker.Check(path).Verdict);

        ExportFormatException stream = Assert.Throws<ExportFormatException>(() => new ExportReader().Read(new MemoryStream(file)));
        Assert.Equal(ExportErrorCode.Compressed, stream.Code);
    }

    [Theory]
    [InlineData("1")]
    [InlineData("3")]
    public void From_a_pipe_it_is_declined_and_not_rejected(string jobs)
    {
        if (OperatingSystem.IsWindows()) return;
        string pipe = Path.Combine(_dir, "pipe");
        using (Process make = Process.Start("mkfifo", pipe)) make.WaitForExit();
        byte[] file = Pack(Gate);
        var writer = new Thread(() =>
        {
            // The reader ends after the first line and does not wait for the rest.
            try { File.WriteAllBytes(pipe, file); }
            catch (IOException) { }
        });
        writer.Start();
        (int exit, string output, _) = Cli.Run("--check-export", pipe, "--jobs", jobs);
        writer.Join();
        Assert.Equal(CheckExport.ExitDeclined, exit);
        Assert.Contains("DECLINED  the export is compressed: ", output, StringComparison.Ordinal);
        Assert.Contains("unpack it first", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_file_that_was_compressed_twice_is_declined_and_the_report_says_what_to_do()
    {
        (int exit, string output, _) = Cli.Run("--check-export", Write("twice.ndjson.gz.gz", Pack(Pack(Gate))));
        Assert.Equal(CheckExport.ExitDeclined, exit);
        Assert.Contains("if it was compressed twice, unpack it first", output, StringComparison.Ordinal);
    }

    /// <summary>The file can change between the two kernels. The thread of the second one may not end the program then.</summary>
    [Fact]
    public void The_second_kernel_hands_an_error_of_reading_to_its_caller()
    {
        byte[] file = Pack(Gate);
        file[^5] ^= 1;
        using Stream lines = CompressedExport.Of(new MemoryStream(file), "a.ndjson.gz");
        IOException error = Assert.ThrowsAny<IOException>(() => SecondKernel.Check(lines));
        Assert.Contains("a.ndjson.gz", error.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_comparison_names_the_old_file_if_that_one_is_damaged()
    {
        byte[] damaged = Pack(Gate);
        damaged[^5] ^= 1;
        string old = Write("old.ndjson.gz", damaged), changed = Write("new.ndjson", Gate);
        (int exit, _, string error) = Cli.Run("--compare", old, changed);
        Assert.Equal(CheckExport.ExitNoInput, exit);
        Assert.StartsWith($"diesis: cannot read {old}", error, StringComparison.Ordinal);
    }

    /// <summary>Linux has a file that can be opened and not read from its beginning.</summary>
    [Fact]
    public void A_file_that_cannot_be_read_is_closed_again()
    {
        const string Unreadable = "/proc/self/mem";
        if (!OperatingSystem.IsLinux()) return;
        Assert.ThrowsAny<IOException>(() => HashedExport.Open(Unreadable, out _));
        Assert.DoesNotContain(Directory.GetFiles("/proc/self/fd"), IsIt);

        // Other tests open and close files at the same time, so a handle of the list may be gone.
        static bool IsIt(string handle)
        {
            try
            {
                return File.ResolveLinkTarget(handle, returnFinalTarget: false)?.FullName.EndsWith("/mem", StringComparison.Ordinal) == true;
            }
            catch (IOException)
            {
                return false;
            }
        }
    }
}
