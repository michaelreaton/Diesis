// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics;
using System.IO;
using System.Threading;
using Diesis.Tool;
using Xunit;

namespace Diesis.Tests;

/// <summary>Which kernel the tool for all versions of Lean takes: the one of the export, or of the project.</summary>
public sealed class LeanInUseTests : IDisposable
{
    private readonly string _folder = Directory.CreateTempSubdirectory("diesis-tool-").FullName;

    public void Dispose() => Directory.Delete(_folder, recursive: true);

    private string? Of(params string[] args) => LeanInUse.Of(args, _folder, _ => null);

    private string Export(string name, string firstLine)
    {
        File.WriteAllText(Path.Combine(_folder, name), firstLine);
        return name;
    }

    private static string Meta(string version, string more = "") => $$$"""{"meta":{"exporter":{"name":"lean4export"},"lean":{"githash":"0","version":"{{{version}}}"}{{{more}}}}}""" + "\n{\"in\":1}\n";

    [Theory]
    [InlineData("--check-export")]
    [InlineData("--arena-export")]
    [InlineData("--changed")]
    [InlineData("--show")]
    public void An_export_says_which_Lean_wrote_it(string command)
        => Assert.Equal("4.37.1", Of(command, Export("a.ndjson", Meta("4.37.1")), "--jobs", "2"));

    [Theory]
    [InlineData("--why", "propext")]
    [InlineData("--seal", "Some.definition")]
    public void An_export_behind_a_name_says_it_too(string command, string name)
        => Assert.Equal("4.37.1", Of(command, name, Export("a.ndjson", Meta("4.37.1")), "--jobs", "2"));

    /// <summary>The program behind the tool may know more commands than Diesis, and read compressed exports.</summary>
    [Fact]
    public void An_unknown_command_with_an_export_takes_the_Lean_that_wrote_it()
    {
        using (var file = new System.IO.Compression.GZipStream(File.Create(Path.Combine(_folder, "proofs.ndjson.gz")), System.IO.Compression.CompressionLevel.Fastest))
            file.Write(System.Text.Encoding.UTF8.GetBytes(Meta("4.38.0-rc1")));
        Assert.Equal("4.38.0-rc1", Of("--another", "proofs.ndjson.gz"));
        Assert.Equal("4.37.1", Of("--another", Export("proofs.ndjson", Meta("4.37.1")), "Some.theorem"));
        File.WriteAllBytes(Path.Combine(_folder, "broken.ndjson.gz"), [0x1f, 0x8b, 1]);
        Assert.Null(Of("--another", "broken.ndjson.gz"));
    }

    [Fact]
    public void Of_two_exports_the_one_that_is_checked_counts()
        => Assert.Equal("4.38.0-rc1", Of("--compare", Export("before", Meta("4.36.0")), Export("after", Meta("4.38.0-rc1"))));

    [Theory]
    [InlineData("")]
    [InlineData("\n")]
    [InlineData("{\"meta\":{\"lean\":{}}}\n")]
    [InlineData("{\"meta\":[]}\n")]
    [InlineData("{\"meta\":{\"lean\":{\"version\":4}}}\n")]
    [InlineData("[1,2]\n")]
    [InlineData("{\"meta\n")]
    [InlineData("no JSON")]
    public void An_export_that_does_not_say_it_names_none(string text) => Assert.Null(Of("--check-export", Export("a.ndjson", text)));

    /// <summary>What is read from a pipe is gone for the kernel. So the text has to be in it afterwards.</summary>
    [Theory]
    [InlineData("pipe")]
    [InlineData("link")]
    public void A_pipe_is_left_for_the_kernel(string name)
    {
        if (OperatingSystem.IsWindows()) return;
        string pipe = Path.Combine(_folder, "pipe");
        using (Process make = Process.Start("mkfifo", pipe)) make.WaitForExit();
        File.CreateSymbolicLink(Path.Combine(_folder, "link"), pipe);
        var writer = new Thread(() => File.WriteAllText(pipe, Meta("4.37.1")));
        writer.Start();
        string? version = Of("--check-export", name);
        string left = File.ReadAllText(pipe);
        writer.Join();
        Assert.Null(version);
        Assert.Equal(Meta("4.37.1"), left);
    }

    [Fact]
    public void A_first_line_without_an_end_is_not_read_to_the_end()
        => Assert.Null(Of("--check-export", Export("a.ndjson", Meta("4.37.1", ",\"x\":\"" + new string('x', 5000) + "\""))));

    [Theory]
    [InlineData("--check-export")]
    [InlineData("--check-export", "missing.ndjson")]
    [InlineData("--compare", "one")]
    [InlineData("--version")]
    [InlineData("Some.Module")]
    [InlineData]
    public void Nothing_names_a_Lean_where_there_is_none(params string[] args) => Assert.Null(Of(args));

    [Fact]
    public void A_project_says_which_Lean_compiled_it()
    {
        foreach (string version in CompiledFixture.Versions)
        {
            using var fixture = new CompiledFixture(version);
            string? Setting(string name) => name == "LEAN_SYSROOT" ? fixture.Lean : null;
            Assert.Equal(version, LeanInUse.Of([], fixture.Project, Setting));
            Assert.Equal(version, LeanInUse.Of(["Small", "--json", "-"], Path.Combine(fixture.Project, "Small"), Setting));
            // The server for agents is about the folder it is given, wherever it is started.
            Assert.Equal(version, LeanInUse.Of(["mcp"], fixture.Project, Setting));
            Assert.Equal(version, LeanInUse.Of(["mcp", fixture.Project], _folder, Setting));
            Assert.Equal(version, LeanInUse.Of(["mcp", "--jobs", "2", fixture.Project], _folder, Setting));
            Assert.Null(LeanInUse.Of(["mcp"], _folder, Setting));

            File.WriteAllBytes(Path.Combine(fixture.Lean, "lib", "lean", "Init.olean"), [1, 2, 3]);
            Assert.Null(LeanInUse.Of([], fixture.Project, Setting));
        }
    }
}
