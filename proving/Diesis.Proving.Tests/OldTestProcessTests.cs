// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Diagnostics.Tracing;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Runtime.InteropServices;
using Xunit;
using static Diesis.Proving.Tests.CodeProofsTests;

namespace Diesis.Proving.Tests;

/// <summary>The process in which an old test runs: how it begins, how it ends, and what can be seen there.</summary>
public class OldTestProcessTests
{
    [Fact]
    public void A_process_that_ends_before_the_test_is_done_gives_no_answer()
    {
        string message = Assert.Throws<CodeProofException>(static () => WatchedTestTests.Run("SignAndExit")).Message;
        Assert.Contains("ended before the test was done, with exit code 3", message, StringComparison.Ordinal);
        Assert.Contains("The last words.", message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("", "the .deps.json of this program")]
    [InlineData("/there/is/no.deps.json", "the .deps.json of this program. There is none at /there/is/no.deps.json")]
    public void Without_the_files_of_the_program_there_is_no_answer(string list, string missing)
        => Assert.Contains(missing, Assert.Throws<CodeNotReadException>(() => OldTestProcess.Command(list, "answer")).Message, StringComparison.Ordinal);

    /// <summary>The input of the process ends when the program is gone that has started it.</summary>
    [Fact]
    public void A_process_ends_when_nobody_waits_for_it()
    {
        string answer = Path.Combine(Path.GetTempPath(), Guid.NewGuid().ToString("N"));
        using var process = new Process { StartInfo = OldTestProcess.Command(OldTestProcess.ListOfThisProgram, answer) };
        process.Start();
        OldTestProcess.QuestionOf(Old("Endless"), "").Write(process.StandardInput.BaseStream);
        process.StandardInput.Flush();
        Assert.Equal("It has begun.", process.StandardOutput.ReadLine());
        process.StandardInput.Close();
        process.WaitForExit();
        Assert.Equal(1, process.ExitCode);
        Assert.False(File.Exists(answer));
    }

    /// <summary>An answer that stops anywhere is none.</summary>
    [Fact]
    public void Only_a_whole_answer_is_read()
    {
        string path = Path.Combine(Path.GetTempPath(), Guid.NewGuid().ToString("N"));
        try
        {
            new OldTestAnswer(OldTestOutcome.Passed, "", "dotnet", [new("a.dll", false), new("", true)], [new(0, 0x06000001, "A.B", false), new(1, 0x06000002, "C.D", true)]).Write(path);
            OldTestAnswer whole = OldTestAnswer.Read(path)!;
            Assert.Equal([new("a.dll", false), new("", true)], whole.Modules);
            Assert.Equal([new(0, 0x06000001, "A.B", false), new(1, 0x06000002, "C.D", true)], whole.Ran);
            byte[] all = File.ReadAllBytes(path);
            for (int length = 0; length < all.Length; length++)
            {
                File.WriteAllBytes(path, all[..length]);
                Assert.Null(OldTestAnswer.Read(path));
            }
        }
        finally
        {
            File.Delete(path);
        }
    }

    /// <summary>
    /// Of the parts of .NET only these can start a program, or talk to one. The names are those of the functions of Linux, macOS and Windows with which that is done. So a later .NET that does it in another place is noticed here.
    /// </summary>
    [Fact]
    public void Dotnet_starts_programs_only_where_somebody_looks()
    {
        string[] starts = ["ForkAndExec", "CreateProcess", "ShellExecute", "posix_spawn", "execv", "popen"], talks = ["_Connect", "WSAConnect", "ConnectNamedPipe", "WaitNamedPipe", "HttpReceiveHttpRequest", "_Listen"];
        (string Part, string Function)[] all = [.. Directory.GetFiles(RuntimeEnvironment.GetRuntimeDirectory(), "*.dll").SelectMany(static f => NativeFunctions(f).Select(n => (Path.GetFileNameWithoutExtension(f), n)))];
        string[] starting = [.. all.Where(f => starts.Any(s => f.Function.Contains(s, StringComparison.Ordinal))).Select(static f => f.Part).Distinct()];
        Assert.Equal(["System.Diagnostics.Process"], starting);
        string[] talking = [.. all.Where(f => talks.Any(s => f.Function.Contains(s, StringComparison.Ordinal))).Select(static f => f.Part).Distinct()];
        Assert.Contains("System.Net.Sockets", talking);
        Assert.Empty(talking.Except(WatchedTest.WaysOut));
        Assert.DoesNotContain(all, f => f.Part == "System.Diagnostics.Process" && starts.Concat(["Kill", "Terminate", "Signal", "Message"]).Any(s => f.Function.Contains(s, StringComparison.Ordinal)) && !f.Function.StartsWith("FormatMessage", StringComparison.Ordinal)
            && !f.Function.StartsWith("SystemNative_GetPlatform", StringComparison.Ordinal) && WatchedTest.OnlyLooks(f.Function));
    }

    /// <summary>When somebody asks .NET for its events a second time, it ends what it has begun for the first, beside the one who asks. When that comes last, no event comes any more.</summary>
    [Fact]
    public void Only_one_asks_for_the_events_of_dotnet()
    {
        using var nobody = new Nobody();
        using var goingOn = new StillGoingOn(nobody, static () => true);
        Assert.False(EventSource.GetSources().Single(static s => s.Name == "Microsoft-Windows-DotNETRuntime").IsEnabled());
    }

    private sealed class Nobody : EventListener;

    private static IEnumerable<string> NativeFunctions(string path)
    {
        using var file = new PEReader(File.OpenRead(path));
        if (!file.HasMetadata) return [];
        MetadataReader reader = file.GetMetadataReader();
        return [.. reader.MethodDefinitions.Select(reader.GetMethodDefinition).Where(static m => (m.Attributes & MethodAttributes.PinvokeImpl) != 0).Select(m => reader.GetString(m.GetImport().Name)).Distinct()];
    }
}
