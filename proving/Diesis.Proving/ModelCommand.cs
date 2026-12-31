// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Diesis.Cli;
using Diesis.Cli.Compare;

namespace Diesis.Proving;

/// <summary>Writes the models of compiled methods as Lean files, and says which methods have none, and why.</summary>
internal static class ModelCommand
{
    public const string Usage =
        "       diesis --model <assembly.dll> <Type or Type.Method>... [--out FOLDER [--start FILE.lean]] [--framework FOLDER]\n"
        + "       diesis --model <assembly.dll> --out FOLDER      (again for the methods that FOLDER has)\n"
        + "       A name with the ending .inMemory asks for a model in which all objects stand in one memory.";

    private sealed record Options(string Assembly, List<string> Names, string? Out, string? Start, string? Framework);

    private static Options? Parse(ReadOnlySpan<string> args)
    {
        string? to = null, start = null, framework = null;
        var plain = new List<string>();
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] is "--out" or "--start" or "--framework")
            {
                if (i + 1 == args.Length || args[i + 1].Length == 0) return null;
                if (args[i] == "--out") to = args[++i];
                else if (args[i] == "--start") start = args[++i];
                else framework = args[++i];
            }
            else if (args[i].Length == 0 || args[i].StartsWith("--", StringComparison.Ordinal)) return null;
            else plain.Add(args[i]);
        }
        if (start is not null && (to is null || !start.EndsWith(".lean", StringComparison.Ordinal) || !ProofFolder.IsModule(start[..^5]))) return null;
        return plain.Count == 0 || (plain.Count == 1 && (to is null || start is not null)) ? null
            : new Options(plain[0], plain[1..], to, start, framework);
    }

    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        if (Parse(args) is not { } options)
        {
            Console.Error.WriteLine("usage:" + Usage[6..]);
            return CheckExport.ExitUsage;
        }
        return guarded(options.Assembly, () => Run(options));
    }

    private static int Run(Options options)
    {
        using CodeLibrary library = CodeLibrary.Beside(options.Assembly, options.Framework);
        CodeAssembly assembly;
        try
        {
            assembly = library.Open(options.Assembly);
        }
        catch (BadImageFormatException problem)
        {
            Console.Error.WriteLine(SafeText.Of(problem.Message));
            return CheckExport.ExitNoInput;
        }

        var models = new CodeModels();
        int refused = 0;
        var named = new List<CilMethod>();
        var started = new List<CilMethod>();
        ProofFolder? folder = options.Out is { } to ? new ProofFolder(to) : null;
        // Proofs in the folder rest on what was modeled before. It stays, made again from the code of today.
        IReadOnlyList<string> known = folder?.Modeled ?? [];
        if (known.Count + options.Names.Count == 0) return Refuse($"{options.Out} has no models yet. Name the methods or types that it is to have.");
        var asked = new List<string>();
        foreach (string name in known.Concat(options.Names).Distinct())
        {
            IReadOnlyList<CilMethod>? methods = null;
            int before = named.Count, refusedBefore = refused;
            bool isInMemory = name.EndsWith(LeanNames.InMemory, StringComparison.Ordinal);
            string only = isInMemory ? name[..^LeanNames.InMemory.Length] : name;
            try
            {
                methods = CodeModels.Find(assembly, only, Refused);
            }
            catch (NotModeledException problem)
            {
                Refused(problem);
            }
            if (methods is { Count: 0 } && refused == refusedBefore)
            {
                Console.Error.WriteLine($"{SafeText.Of(options.Assembly)} has no {SafeText.Of(only)}.");
                refused++;
            }
            foreach (CilMethod declared in methods ?? [])
            {
                try
                {
                    CilMethod method = MethodName.ForAnyClass(declared);
                    // What holds for every class, only a model with one memory can say.
                    if (isInMemory || AnyClass.IsIn(method)) models.AddInMemory(method);
                    else models.AddWithCondition(method);
                    named.Add(method);
                    if (options.Names.Contains(name)) started.Add(method);
                }
                catch (NotModeledException problem)
                {
                    Refused(problem);
                    if (!isInMemory && !declared.IsOpen && CodeModels.WhyNotInMemory(declared) is null) Console.Error.WriteLine(SafeText.Of($"There is a model with one memory for it: {name}{LeanNames.InMemory}"));
                }
            }
            if (named.Count > before) asked.Add(name);
            else if (known.Contains(name))
                return Refuse($"{folder!.ModelFile} has {name}, so nothing was written. If no proof needs it any more, take its line out of the first lines of that file.");
        }

        void Refused(NotModeledException problem)
        {
            Console.Error.WriteLine(SafeText.Of(problem.Message));
            refused++;
        }

        if (folder is null) Console.Write(models.Write());
        else if (models.Definitions.Count > 0)
        {
            string before = File.Exists(folder.ModelFile) ? File.ReadAllText(folder.ModelFile).ReplaceLineEndings("\n") : "";
            folder.WriteModels(models.Write(), asked);
            Console.WriteLine($"{models.Definitions.Count} {(models.Definitions.Count == 1 ? "model" : "models")} in {SafeText.Of(folder.ModelFile)}: "
                + string.Join(", ", models.Definitions.Select(static d => d.Name)));
            foreach (string other in PerhapsNullNow.Since(before, models.Structures, models.Definitions)) Console.WriteLine(SafeText.Of(other));
            if (options.Start is { } start && !WriteStart(folder.In(start), ProofStart.Write(models, started))) refused++;
            folder.WriteProject();
            Console.WriteLine(SafeText.Of($"Next: {(options.Start is null ? "prove something about them" : $"write what is true into {folder.In(options.Start)} and prove it")}. Then run: diesis --prove {folder.Path}"));
        }
        return refused == 0 ? CheckExport.ExitAccepted : CheckExport.ExitRefused;
    }

    private static int Refuse(string text)
    {
        Console.Error.WriteLine(SafeText.Of(text));
        return CheckExport.ExitRefused;
    }

    /// <summary>Writes a file for proofs, unless there is one: it may have hours of work in it.</summary>
    private static bool WriteStart(string path, string text)
    {
        if (File.Exists(path))
        {
            Console.Error.WriteLine(SafeText.Of($"{path} is there already and was left as it is."));
            return false;
        }
        File.WriteAllText(path, text);
        Console.WriteLine(SafeText.Of($"{path} has an open theorem for each method that you named."));
        return true;
    }
}
