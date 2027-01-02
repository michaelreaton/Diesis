// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Diagnostics.Tracing;
using System.IO;
using System.IO.Pipes;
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
        => Assert.Contains(missing, Assert.Throws<CodeNotReadException>(() => OldTestProcess.Command(list, "answer", "0")).Message, StringComparison.Ordinal);

    /// <summary>The pipe with the question ends when the program is gone that has started the process.</summary>
    [Fact]
    public void A_process_ends_when_nobody_waits_for_it()
    {
        string answer = Path.Combine(Path.GetTempPath(), Guid.NewGuid().ToString("N"));
        using var question = new AnonymousPipeServerStream(PipeDirection.Out, HandleInheritability.Inheritable);
        using var process = new Process { StartInfo = OldTestProcess.Command(OldTestProcess.ListOfThisProgram, answer, question.GetClientHandleAsString()) };
        process.Start();
        question.DisposeLocalCopyOfClientHandle();
        OldTestProcess.QuestionOf(Old("Endless"), "").Write(question);
        Assert.Equal("It has begun.", process.StandardOutput.ReadLine());
        question.Dispose();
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
            new OldTestAnswer(OldTestOutcome.Passed, "", "dotnet", [new("a.dll", false), new("", true)], [new(0, 0x06000001, "A.B", false), new(1, 0x06000002, "C.D", true)], [new("b.dll", 0x02000003, "E")]).Write(path);
            OldTestAnswer whole = OldTestAnswer.Read(path)!;
            Assert.Equal([new("a.dll", false), new("", true)], whole.Modules);
            Assert.Equal([new(0, 0x06000001, "A.B", false), new(1, 0x06000002, "C.D", true)], whole.Ran);
            Assert.Equal([new("b.dll", 0x02000003, "E")], whole.Types);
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

    /// <summary>
    /// Who in the core library takes the value of a field that other code has found. One of them does it for whoever calls it. The others compare two objects, fill an attribute as it is written, or describe what belongs to .NET.
    /// So a later .NET that does it in another place is noticed here.
    /// </summary>
    [Fact]
    public void Dotnet_reads_the_fields_of_others_only_where_somebody_looks()
    {
        using var library = new CodeLibrary(static _ => null);
        CodeAssembly core = library.Open(typeof(object).Assembly.Location);
        string NameOf(MethodDefinitionHandle method) => core.NameOfMethod(method);
        bool Reads(CilInstruction instruction) => instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Ldftn or ILOpCode.Ldvirtftn && CilStack.TokenOf(instruction) is { Kind: HandleKind.MethodDefinition } called
            && FoundByName.GivesAField(core.NameOf(core.Metadata.GetMethodDefinition((MethodDefinitionHandle)called).GetDeclaringType()), NameOf((MethodDefinitionHandle)called));
        string[] found = [.. core.Metadata.MethodDefinitions.Where(m => core.Metadata.GetMethodDefinition(m).RelativeVirtualAddress is not 0 and int address && CilCode.Read(core.BodyAt(address).GetILReader(), "").Any(Reads))
            .Select(m => $"{core.NameOf(core.Metadata.GetMethodDefinition(m).GetDeclaringType())}.{NameOf(m)}").Distinct().Order(StringComparer.Ordinal)];
        Assert.Equal(
        [
            "System.Attribute.Equals", "System.Attribute.GetHashCode", "System.Diagnostics.Tracing.EventSource.AddProviderEnumKind", "System.Diagnostics.Tracing.ManifestBuilder.CreateManifestString",
            "System.Reflection.CustomAttribute.AddCustomAttributes", "System.Reflection.Emit.DynamicILGenerator.GetTokenFor", "System.Reflection.FieldInfo.SetValue", "System.Reflection.MdFieldInfo.GetValueDirect",
            "System.Runtime.CompilerServices.AsyncMethodBuilderCore.GetAsyncStateMachineDescription",
            // Windows asks there for an object that it has from `Marshal.GetIDispatchForObject`, and a test that calls this is refused.
            .. OperatingSystem.IsWindows() && Environment.Version.Major >= 11 ? ["System.Runtime.InteropServices.IDispatchHelpers.GetDispatchFieldValue", "System.Runtime.InteropServices.IDispatchHelpers.SetDispatchFieldValue"] : Array.Empty<string>(),
            "System.RuntimeType.InvokeMember", "System.Type.GetEnumData", "System.ValueType.Equals",
        ], found);
    }

    /// <summary>.NET numbers the types that it loads. So one that it does not tell is missed.</summary>
    [Fact]
    public void A_type_that_dotnet_does_not_tell_is_missed()
    {
        var told = new Dictionary<uint, nint> { [6] = 60, [7] = 70, [9] = 90, [10] = 100 };
        Assert.Equal([60, 70], OldTestRun.Between(told, 6, 7));
        Assert.Contains("the types that it loads was lost", Assert.Throws<CodeNotReadException>(() => OldTestRun.Between(told, 7, 9)).Message, StringComparison.Ordinal);
    }

    /// <summary>To say what it has seen, the process runs methods of its own. They are not of the test.</summary>
    [Fact]
    public void What_the_process_itself_runs_is_not_in_its_answer()
        => Assert.DoesNotContain(typeof(OldTestProcess).Assembly.Location, OldTestProcess.Run(Old("SignThroughHelpers"), "").Modules.Select(static m => m.Path));

    /// <summary>What was read from a copy that is gone can be anything. Empty is the place of an assembly from bytes.</summary>
    [Theory]
    [InlineData("a b", "a b c", null)]
    [InlineData("a b a", "a b c", "a")]
    [InlineData("a a b", "a a", "b")]
    [InlineData("a ", "a", "")]
    public void A_file_that_is_unloaded_is_missed(string loaded, string there, string? missing) => Assert.Equal(missing, OldTestRun.Unloaded(loaded.Split(' '), there.Split(' ')));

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
