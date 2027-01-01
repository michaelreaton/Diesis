// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;

namespace Diesis.Proving.Agreement;

/// <summary>
/// Asks for each method of an assembly that has code, and that a person wrote and not the compiler, whether it has a model. The assembly and what it needs are only read, as files. Nothing in them is run,
/// and nothing here could load one. <see cref="Strangers"/> looks whether that is so.
/// </summary>
/// <param name="path">The assembly. What it needs is beside it, and nothing else, so each library there has to be one that can be read.</param>
/// <param name="framework">The folder with the libraries of .NET, so that it does not matter which .NET runs this.</param>
/// <param name="report">The file for the answers.</param>
/// <param name="asked">Is given each method before it is asked about, so that a test can see what happens when the translator ends with an error.</param>
internal sealed class LibraryCount(string path, string framework, string report, Action<CilMethod>? asked = null)
{
    /// <param name="part">Which types are asked about: every one of <paramref name="parts"/>, beginning with this.</param>
    /// <param name="parts">How many parts there are.</param>
    /// <exception cref="InvalidDataException">A library beside the assembly or of .NET cannot be read, or the report is about something else.</exception>
    public void Run(int part, int parts)
    {
        LookBeside(path, framework);
        using var found = new Report(report, LibraryCheck.Subject(path, 0, framework, part, parts));
        using CodeLibrary library = CodeLibrary.Beside(path, framework);
        CodeAssembly assembly = library.Open(path);
        int number = 0;
        foreach (TypeDefinitionHandle type in assembly.Metadata.TypeDefinitions.Where(t => !assembly.IsMadeByCompiler(t)))
        {
            if (number++ % parts != part) continue;
            foreach (CilMethod method in CilMethod.OfType(assembly, type).Where(static m => m.Address != 0 && !m.IsMadeByCompiler))
            {
                string name = $"{MetadataTokens.GetToken(method.Handle):x} {method.Display}";
                if (found.IsDone(name)) continue;
                found.Begin(name);
                (Outcome outcome, string about) = Ask(method, asked);
                found.End(name, outcome, 0, 0, about);
            }
        }
    }

    /// <summary>The translator refuses a method when it cannot read a library, and may not even say so. Here that would only make the count smaller, and nobody would see it.</summary>
    internal static void LookBeside(string path, string framework)
    {
        using var library = new CodeLibrary(static _ => null);
        foreach (string file in new[] { Path.GetDirectoryName(path)!, framework }.Distinct().SelectMany(static folder => Directory.EnumerateFiles(folder, "*.dll")))
        {
            try
            {
                CodeAssembly.Open(library, file).Dispose();
            }
            catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or BadImageFormatException)
            {
                if (Path.GetDirectoryName(file) == Path.TrimEndingDirectorySeparator(framework) && IsNative(file)) continue;
                throw new InvalidDataException($"{file} cannot be read, and the methods that need it would count as refused: {problem.Message}", problem);
            }
        }
    }

    /// <summary>On Windows some files of .NET itself are programs for the processor with the same ending, and nothing refers to them by name.</summary>
    private static bool IsNative(string file)
    {
        try
        {
            using var open = new PEReader(File.OpenRead(file));
            return !open.HasMetadata;
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or BadImageFormatException)
        {
            return false;
        }
    }

    /// <summary>What <c>diesis --model</c> would answer, and why there is no model. An error that is no answer is <see cref="Outcome.Broken"/>, and the next method is asked about all the same.</summary>
    internal static (Outcome Outcome, string About) Ask(CilMethod method, Action<CilMethod>? asked = null)
    {
        try
        {
            asked?.Invoke(method);
            // A model is for one concrete type at a time, and the count names none. What else would stop the method does not matter then.
            if (method.IsOpen) return (Outcome.Generic, "");
            var models = new CodeModels();
            models.AddWithCondition(method);
            // A model that cannot be written down is none.
            _ = models.Write();
            return (CodeModels.ModelOf(method).HasConditions ? Outcome.Condition : Outcome.Model, "");
        }
        catch (NotModeledException refused)
        {
            // A library that was there a moment ago, and cannot be read any more. That says nothing about the method.
            return (refused.Construct.Contains("the unreadable assembly ", StringComparison.Ordinal) ? Outcome.Broken : Outcome.Refused, refused.Construct);
        }
        catch (Exception problem)
        {
            return (Outcome.Broken, $"{problem.GetType().Name}: {problem.Message}");
        }
    }

    /// <summary>The assemblies in a process that are neither .NET's nor beside this program. While libraries are only read there is none.</summary>
    internal static IEnumerable<string> Strangers(IEnumerable<Assembly> loaded)
    {
        string[] known = [Path.GetFullPath(AppContext.BaseDirectory), Path.GetDirectoryName(typeof(object).Assembly.Location)!];
        return loaded.Where(a => a.IsDynamic || !known.Any(k => Path.TrimEndingDirectorySeparator(k) == Path.GetDirectoryName(a.Location))).Select(static a => a.FullName ?? "without a name");
    }
}
