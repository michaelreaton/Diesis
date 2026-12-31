// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli;
using Diesis.Cli.Compare;

namespace Diesis.Proving;

/// <summary>
/// From compiled methods, or from an old test, to a claim, and from there to an example that breaks it or to a proof. What the claim says is shown and is for a person to
/// confirm. The proof goes into the folder with the others, and <c>--prove</c> checks it.
/// </summary>
internal sealed class ProposeCommand
{
    public const string Usage =
        "       diesis --propose <assembly.dll> <Type.Method> [<Type.Method>] [--claim holds|same|back|first-part] [--given \"1 <= x && x < 100\"]\n" +
        "              [--out FOLDER] [--seconds N] [--framework FOLDER]";

    /// <summary>What a person or an agent is asked for who has found something with this command. The licence does not ask for it, and the line has to say so.</summary>
    internal const string PleaseName = "If this is a bug, please name Diesis where you report or repair it. That is a request, not a condition: https://github.com/michaelreaton/Diesis#credit";

    private sealed record Options(string Assembly, List<string> Names, ClaimKind? Kind, string? Given, string? Out, int Seconds, string? Framework);

    private static Options? Parse(ReadOnlySpan<string> args)
    {
        var plain = new List<string>();
        var named = new Dictionary<string, string>();
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] is "--claim" or "--given" or "--out" or "--seconds" or "--framework")
            {
                if (i + 1 == args.Length || args[i + 1].Length == 0) return null;
                // Several limits all hold.
                if (args[i] == "--given" && named.TryGetValue("--given", out string? before)) named["--given"] = before + " && " + args[i + 1];
                else if (!named.TryAdd(args[i], args[i + 1])) return null;
                i++;
            }
            else if (args[i].Length == 0 || args[i].StartsWith("--", StringComparison.Ordinal)) return null;
            else plain.Add(args[i]);
        }
        ClaimKind? kind = null;
        if (named.TryGetValue("--claim", out string? claim))
        {
            kind = claim switch { "holds" => ClaimKind.Holds, "same" => ClaimKind.Same, "back" => ClaimKind.Back, "first-part" => ClaimKind.FirstPart, _ => null };
            if (kind is null) return null;
        }
        int seconds = 120;
        if (named.TryGetValue("--seconds", out string? most) && !(int.TryParse(most, NumberStyles.None, CultureInfo.InvariantCulture, out seconds) && seconds is > 0 and <= 86_400)) return null;
        return plain.Count is not (2 or 3) ? null
            : new Options(plain[0], plain[1..], kind, named.GetValueOrDefault("--given"), named.GetValueOrDefault("--out"), seconds, named.GetValueOrDefault("--framework"));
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
        List<MethodClaim> claims;
        try
        {
            assembly = library.Open(options.Assembly);
            claims = ClaimsOf(assembly, options);
        }
        catch (BadImageFormatException problem)
        {
            Console.Error.WriteLine(SafeText.Of(problem.Message));
            return CheckExport.ExitNoInput;
        }
        catch (Exception problem) when (problem is NotModeledException or FormatException)
        {
            Console.Error.WriteLine(SafeText.Of(problem.Message));
            return CheckExport.ExitRefused;
        }

        int worst = CheckExport.ExitAccepted;
        var open = new List<MethodClaim>();
        bool isAsked = false;
        foreach (MethodClaim claim in claims)
        {
            if (Settle(claim, options))
            {
                open.Add(claim);
                continue;
            }
            worst = CheckExport.ExitRejected;
            // Beneath the example, and only once. Without a method of the program there is no bug in one.
            if (isAsked || claim.NamesNoMethod) continue;
            Console.WriteLine(PleaseName);
            isAsked = true;
        }
        if (options.Out is null)
        {
            if (open.Count > 0) Console.WriteLine("With --out FOLDER the proof is tried, and the folder gets it. Read first whether this is what the old test meant: nobody but you can say that.");
            return worst;
        }
        if (open.Count == 0) return worst;
        try
        {
            return Math.Max(worst, Prove(assembly, open, options));
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException)
        {
            Console.Error.WriteLine(SafeText.Of($"diesis: the proof cannot be tried in {options.Out}: {problem.Message}"));
            return CheckExport.ExitNoInput;
        }
    }

    /// <summary>Tries the claims and writes down what was found: a finished proof, or a file to go on with.</summary>
    private static int Prove(CodeAssembly assembly, List<MethodClaim> claims, Options options)
    {
        var folder = new ProofFolder(options.Out!);
        if (Models(assembly, folder, claims) is not { } known) return CheckExport.ExitRefused;
        folder.WriteModels(known.Models.Write(), known.Names);
        folder.WriteProject();
        Console.Error.WriteLine("Lean reads the library, which takes a minute the first time.");
        var lines = new List<string>();
        if (ProveCommand.Lean(folder, ["build", "Compiled", "DotnetBits"], lines.Add) is not { } built) return CheckExport.ExitRefused;
        if (built != 0)
        {
            lines.ForEach(static l => Console.Error.WriteLine(SafeText.Of(l)));
            return CheckExport.ExitRefused;
        }
        // Most claims need no more than that, so nobody waits for the rest of the library.
        using var stop = new CancellationTokenSource();
        Task<bool> walk = Task.Run(() => ProveCommand.Lean(folder, ["build", CodeModels.WalkModule], static _ => { }, stop.Token) == 0);
        try
        {
            return Prove(claims, folder, options, walk);
        }
        finally
        {
            // It was only started in advance. A try that needs it asks itself why it failed.
            ClaimProof.StopAndWait(stop, walk);
        }
    }

    private static int Prove(List<MethodClaim> claims, ProofFolder folder, Options options, Task<bool> walk)
    {
        var finished = new List<string>();
        int worst = CheckExport.ExitAccepted;
        foreach (MethodClaim claim in claims)
        {
            string file = folder.In(claim.Theorem + ".lean");
            if (File.Exists(file))
            {
                Console.WriteLine(SafeText.Of($"{file} is there already and was left as it is."));
                worst = CheckExport.ExitRefused;
                continue;
            }
            var clock = Stopwatch.StartNew();
            var proof = new ClaimProof(claim, folder, walk);
            if (proof.Find(TimeSpan.FromSeconds(options.Seconds)) is { } text)
            {
                File.WriteAllText(file, text);
                if (!claim.NamesNoMethod) finished.Add(claim.Theorem);
                Console.WriteLine(SafeText.Of($"  PROVED after {clock.Elapsed.TotalSeconds:0.0} s: {claim.Theorem} in {file}"));
            }
            else
            {
                string left = proof.Left();
                File.WriteAllText(file, proof.Text($"-- {left.Replace("\n", "\n-- ", StringComparison.Ordinal)}\nsorry"));
                foreach (string line in $"  OPEN after {clock.Elapsed.TotalSeconds:0.0} s: {claim.Theorem}. {left}\n  Go on in {file}".Split('\n')) Console.WriteLine(SafeText.Of(line));
                worst = CheckExport.ExitRefused;
            }
        }
        folder.WriteProject();
        if (finished.Count > 0)
            Console.WriteLine(SafeText.Of($"Lean accepts {(finished.Count == 1 ? "it" : "them")}. What counts is the check of the exported file: diesis --prove {folder.Path} {string.Join(' ', finished)}"));
        return worst;
    }

    /// <summary>The models that the folder has, made again, and those that the claims need. Null when one of them cannot be made any more, which was said.</summary>
    private static (CodeModels Models, List<string> Names)? Models(CodeAssembly assembly, ProofFolder folder, List<MethodClaim> claims)
    {
        var models = new CodeModels();
        var names = new List<string>();
        string[] wanted;
        try
        {
            wanted = [.. folder.Modeled.Concat(claims.SelectMany(static c => c.Names)).Distinct()];
        }
        catch (NotModeledException problem)
        {
            // To find the name by which a method can be asked for, those with the same name are read.
            Console.Error.WriteLine(SafeText.Of(problem.Message));
            return null;
        }
        foreach (string name in wanted)
        {
            IReadOnlyList<CilMethod> methods = [];
            try
            {
                methods = CodeModels.Find(assembly, name);
                foreach (CilMethod method in methods) models.AddWithCondition(method);
            }
            catch (NotModeledException problem)
            {
                Console.Error.WriteLine(SafeText.Of(problem.Message));
                methods = [];
            }
            if (methods.Count == 0)
            {
                Console.Error.WriteLine(SafeText.Of($"{folder.ModelFile} has {name}, which has no model any more, so nothing was written. If no proof needs it, take its line out of the first lines of that file."));
                return null;
            }
            names.Add(name);
        }
        return (models, names);
    }

    private static List<MethodClaim> ClaimsOf(CodeAssembly assembly, Options options)
    {
        CilMethod[] methods = [.. options.Names.Select(n => MethodOf(assembly, n))];
        if (methods.Length == 2) return [MethodClaim.Of(options.Kind ?? KindOf(methods[0], methods[1]), methods[0], methods[1], options.Given)];
        if (options.Kind is ClaimKind.Same or ClaimKind.Back) throw new FormatException("This claim is about two methods.");
        if (options.Kind is null && CodeModels.ConditionsIn(methods[0]).ToList() is { Count: > 0 } lambdas) return lambdas.ConvertAll(l => MethodClaim.Of(ClaimKind.Holds, l, null, options.Given));
        if (options.Kind is null && !methods[0].Signature.ReturnType.Is(PrimitiveTypeCode.Boolean))
            return MethodClaim.InTest(methods[0], options.Given) is { Count: > 0 } claims ? claims : throw new FormatException($"{options.Names[0]} asks nothing that could be a claim.");
        return [MethodClaim.Of(options.Kind ?? ClaimKind.Holds, methods[0], null, options.Given)];
    }

    private static CilMethod MethodOf(CodeAssembly assembly, string name)
        => CodeModels.Find(assembly, name) switch
        {
            [var only] => only,
            [] => throw new FormatException($"There is no {name}."),
            var several => throw new FormatException($"{name} may be {string.Join(" or ", several.Select(static m => m.Display))}."),
        };

    private static ClaimKind KindOf(CilMethod first, CilMethod second)
    {
        string[] From(CilMethod m) => [.. m.Parameters.Select(static p => p.Type.Text)];
        return From(first).SequenceEqual(From(second)) && first.Signature.ReturnType.SameAs(second.Signature.ReturnType) ? ClaimKind.Same : ClaimKind.Back;
    }

    private const int MostInputs = 10_000;

    /// <summary>Says the claim and looks for an example against it. False when there is one.</summary>
    private static bool Settle(MethodClaim claim, Options options)
    {
        Console.WriteLine(SafeText.Of(claim.InWords()));
        foreach (string beyond in claim.Test?.Beyond ?? []) Console.WriteLine(SafeText.Of("  " + beyond));
        var search = new ClaimSearch(claim);
        if (search.Run(MostInputs) is var (values, wrong))
        {
            Console.WriteLine(SafeText.Of("  NO: " + claim.Example(values, wrong)));
            return false;
        }
        Console.WriteLine($"  No example against it among {search.Tried} inputs.");
        (string before, string says) = claim.InLean();
        Console.WriteLine($"theorem {claim.Theorem}{before} :\n    {says}");
        if (claim.NamesNoMethod) Console.WriteLine("  No method of your program is in this condition. A proof would be about arithmetic alone, and no test can rest on it. Move what it calculates into a method first.");
        return true;
    }
}
