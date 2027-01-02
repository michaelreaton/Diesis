// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.ComponentModel;
using System.Diagnostics;
using System.Diagnostics.CodeAnalysis;
using System.Globalization;
using System.IO;
using System.IO.Pipes;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.Proving;

/// <summary>Starts <see cref="OldTestRun"/> with the same .NET and the same assemblies as this program, and waits for its end.</summary>
internal static class OldTestProcess
{
    // Programs of others that want to be loaded too. What they call would be taken for the test's, and a method that they use first would be compiled before anybody listens.
    private static readonly string[] s_ofOthers = ["STARTUP_HOOKS", "DiagnosticPorts", "EnableEventPipe", "ENABLE_PROFILING"];

    // How many of the last lines of a process belong into a message.
    private const int Lines = 20;

    /// <exception cref="CodeNotReadException">The process could not be started, or has ended before it was done, or the test has failed in it.</exception>
    [RequiresAssemblyFiles("It starts the program in the file of this assembly.")]
    [RequiresUnreferencedCode("It reads the fields of a class that nothing else has to name.")]
    public static OldTestAnswer Run(Action<string> test, string reason)
    {
        string answer = Path.Combine(Path.GetTempPath(), $"diesis-old-test-{Guid.NewGuid():N}");
        OldTestQuestion question = QuestionOf(test, reason);
        try
        {
            (int exit, string said) = Start(question, answer);
            if (!File.Exists(answer) || OldTestAnswer.Read(answer) is not { } read)
                throw new CodeNotReadException($"The old test has a process of its own, and that ended before the test was done, with exit code {exit}. {(said.Length == 0 ? "It wrote nothing." : "It wrote last:\n" + said)}");
            if (read.Outcome == OldTestOutcome.Refused) throw new CodeNotReadException(read.Text);
            if (read.Dotnet != RuntimeEnvironment.GetRuntimeDirectory()) throw new CodeNotReadException($"The old test ran with the .NET in {read.Dotnet}, and this program runs with the one in {RuntimeEnvironment.GetRuntimeDirectory()}.");
            if (read.Outcome == OldTestOutcome.Failed) throw new CodeNotReadException($"The old test fails when it runs alone in a process of its own. {read.Text}");
            return read;
        }
        finally
        {
            File.Delete(answer);
        }
    }

    [RequiresAssemblyFiles("The process loads the tests from their file.")]
    [RequiresUnreferencedCode("It reads the fields of a class that nothing else has to name.")]
    internal static OldTestQuestion QuestionOf(Action<string> test, string reason)
    {
        Assembly tests = test.Method.Module.Assembly;
        return new OldTestQuestion(tests.Location, tests.ManifestModule.ModuleVersionId, test.Method.DeclaringType!.AssemblyQualifiedName!, test.Method.MetadataToken, test.Target?.GetType().AssemblyQualifiedName ?? "",
            test.Target is null ? "" : OldTestObject.Of(test.Target), reason, Assembly.GetEntryAssembly()?.FullName ?? "", AppContext.BaseDirectory, CultureInfo.CurrentCulture.Name, CultureInfo.CurrentUICulture.Name);
    }

    /// <summary>The file in which the build has written which assemblies this program has.</summary>
    internal static string ListOfThisProgram => (AppContext.GetData("APP_CONTEXT_DEPS_FILES") as string ?? "").Split(';')[0];

    /// <summary>The command line with which this program was started, but with another program to begin with.</summary>
    /// <param name="list">The file in which the build has written which assemblies the program has.</param>
    /// <param name="answer">Where the answer belongs.</param>
    /// <param name="question">The end of a pipe from which the process reads the question. It goes on as long as the pipe is open.</param>
    [RequiresAssemblyFiles("It starts the program in the file of this assembly.")]
    internal static ProcessStartInfo Command(string list, string answer, string question)
    {
        const string List = ".deps.json";
        string dotnet = Path.GetFullPath(Path.Combine(RuntimeEnvironment.GetRuntimeDirectory(), "..", "..", "..", OperatingSystem.IsWindows() ? "dotnet.exe" : "dotnet"));
        string settings = list.EndsWith(List, StringComparison.Ordinal) ? list[..^List.Length] + ".runtimeconfig.json" : "";
        foreach ((string file, string what) in new[] { (dotnet, "the command dotnet"), (list, "the .deps.json of this program"), (settings, "the .runtimeconfig.json of this program"), (typeof(OldTestProcess).Assembly.Location, "the file of Diesis.Proving") })
            if (!File.Exists(file)) throw new CodeNotReadException($"The old test needs a process of its own, and for that {what}. There is none{(file.Length == 0 ? "" : " at " + file)}.");

        var start = new ProcessStartInfo(dotnet)
        {
            RedirectStandardInput = true, RedirectStandardOutput = true, RedirectStandardError = true, CreateNoWindow = true, WorkingDirectory = Environment.CurrentDirectory,
            ArgumentList = { "exec", "--depsfile", list, "--runtimeconfig", settings, typeof(OldTestProcess).Assembly.Location, OldTestRun.Command, answer, question },
        };
        foreach (string name in start.Environment.Keys.Where(static n => s_ofOthers.Any(o => n.EndsWith("_" + o, StringComparison.OrdinalIgnoreCase))).ToArray()) start.Environment.Remove(name);
        // Each method is compiled when it is called, and none becomes a part of another.
        start.Environment["DOTNET_ReadyToRun"] = "0";
        start.Environment["DOTNET_JitNoInline"] = "1";
        return start;
    }

    [RequiresAssemblyFiles("It starts the program in the file of this assembly.")]
    private static (int Exit, string Said) Start(OldTestQuestion question, string answer)
    {
        // Not the standard input: the process waits at the pipe until nobody is here any more, and on Windows everybody waits with it who asks what kind of input there is. Each program does that when it begins.
        using var input = new AnonymousPipeServerStream(PipeDirection.Out, HandleInheritability.Inheritable);
        using var process = new Process { StartInfo = Command(ListOfThisProgram, answer, input.GetClientHandleAsString()) };
        var last = new Queue<string>();
        process.OutputDataReceived += (_, line) => Keep(line.Data);
        process.ErrorDataReceived += (_, line) => Keep(line.Data);
        try
        {
            process.Start();
        }
        catch (Win32Exception problem)
        {
            throw new CodeNotReadException($"The old test needs a process of its own, and that could not be started: {problem.Message}", problem);
        }
        bool hasEnded = false;
        try
        {
            input.DisposeLocalCopyOfClientHandle();
            process.StandardInput.Close();
            process.BeginOutputReadLine();
            process.BeginErrorReadLine();
            try
            {
                question.Write(input);
            }
            catch (IOException)
            {
                // It has ended already, and what it wrote says why.
            }
            // It ends by itself, and when this program ends. With a number in place of Infinite, .NET waits for the process and not for its output, which a program that the test has started can keep open.
            while (!process.WaitForExit(int.MaxValue))
            {
            }
            hasEnded = true;
            if (!File.Exists(answer)) WaitForLastLines(process);
            lock (last) return (process.ExitCode, string.Join('\n', last));
        }
        finally
        {
            if (!hasEnded) process.Kill(entireProcessTree: true);
        }

        void Keep(string? line)
        {
            if (line is null) return;
            lock (last)
            {
                last.Enqueue(line);
                if (last.Count > Lines) last.Dequeue();
            }
        }
    }

    /// <summary>What a process wrote can arrive after its end. This time decides only how much of it a message has.</summary>
    private static void WaitForLastLines(Process process)
    {
        using var patience = new CancellationTokenSource(TimeSpan.FromSeconds(10));
        try
        {
            process.WaitForExitAsync(patience.Token).GetAwaiter().GetResult();
        }
        catch (OperationCanceledException)
        {
        }
    }
}
