// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Diesis.Cli.Compare;

namespace Diesis.Proving;

/// <summary>Checks a proof file and writes, for each theorem about compiled code, the claim as a test has to state it.</summary>
internal static partial class ClaimsCommand
{
    public const string Usage = "       diesis --claims <proofs.ndjson[.gz]> [<Theorem>...]";

    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        if (args.Length == 0 || args.ToArray().Any(static a => a.Length == 0 || a.StartsWith("--", StringComparison.Ordinal)))
        {
            Console.Error.WriteLine("usage:" + Usage[6..]);
            return CheckExport.ExitUsage;
        }
        string path = args[0];
        string[] wanted = args[1..].ToArray();
        return guarded(path, () => Run(path, wanted));
    }

    private static int Run(string path, string[] wanted)
    {
        (ProvedCode? proof, string reason) = ProofFile.Check(path);
        if (proof is null)
        {
            Console.Error.WriteLine(SafeText.Of($"The kernel does not accept {path}. {reason}"));
            return CheckExport.ExitRejected;
        }

        if (proof.Kernels < 2) Console.Error.WriteLine(SafeText.Of(proof.CheckedBy));
        string[] missing = [.. wanted.Where(t => proof.Statement(t) is null)];
        foreach (string theorem in missing) Console.Error.WriteLine(SafeText.Of($"{path} has no theorem {theorem}."));
        if (wanted.Length > 0) Write(proof, wanted.Except(missing));
        else WriteResults(proof, proof.TheoremsAboutCode());
        return missing.Length == 0 ? CheckExport.ExitAccepted : CheckExport.ExitRefused;
    }

    /// <summary>Prints the test for each of these theorems that is not only a step to another one, and says which are.</summary>
    internal static void WriteResults(ProvedCode proof, IEnumerable<string> theorems)
    {
        const int Most = 5;
        string[] all = [.. theorems];
        IReadOnlyList<string> results = proof.WithoutSteps(all);
        Write(proof, results);
        string[] steps = [.. all.Except(results)];
        if (steps.Length > 0)
            Console.Error.WriteLine(SafeText.Of($"No test is printed for {(steps.Length == 1 ? "a theorem" : $"{steps.Length} theorems")} that others in the file use: {string.Join(", ", steps.Take(Most))}"
                + $"{(steps.Length > Most ? " and more" : "")}. For the test of one of these, name it behind the command."));
    }

    /// <summary>Prints the test for each of these theorems, which the file has.</summary>
    internal static void Write(ProvedCode proof, IEnumerable<string> theorems)
    {
        foreach (string theorem in theorems)
        {
            StatementAboutCode statement = proof.Statement(theorem)!;
            Console.WriteLine(Text(theorem, statement));
            if (statement.Axioms.Count > 0) Console.WriteLine($"// Rests on {string.Join(", ", statement.Axioms)}, which nothing proves: no test accepts it.");
        }
    }

    /// <summary>What stands in the name of a model for every class.</summary>
    private const string ForAny = "_of_any_";

    [GeneratedRegex(@"_of((?:_any_[A-Za-z0-9]+)+)(?=\.|$)")]
    private static partial Regex TypesForAny();

    /// <summary>A method for every class as a claim names it: <c>Shop.Box&lt;T&gt;.Has</c>. Behind the name of a method that shares it with others stand the types of its parameters. The claim says then which methods there are.</summary>
    internal static string NameForAnyClass(string model)
        => TypesForAny().Replace((LeanNames.WithoutMemory(model) ?? model)[(LeanNames.Models.Length + 1)..], static types => $"<{types.Groups[1].Value["_any_".Length..].Replace("_any_", ", ", StringComparison.Ordinal)}>");

    /// <summary>A test as a person copies it into a project. The old test and the exact methods are for them to fill in: a proof file knows neither.</summary>
    internal static string Text(string theorem, StatementAboutCode statement)
    {
        const string Quotes = "\"\"\"";
        string models = string.Join(", ", statement.Models.Select(static m => m[(LeanNames.Models.Length + 1)..]));
        // No C# can name a type or a method for every class. A text can.
        string[] forAll = [.. statement.Named.Where(static m => m.Contains(ForAny, StringComparison.Ordinal)).Select(static m => $"\"{NameForAnyClass(m)}\"").Distinct()];
        // C# writes `(uint, uint)` and `int?` in another way than Lean, and such a type is not what a claim is about.
        string[] owners = [.. statement.Owners.Where(static o => o.Length > 0 && !(o.StartsWith("System.", StringComparison.Ordinal) && o.Contains("_of_", StringComparison.Ordinal)) && !o.Contains(ForAny, StringComparison.Ordinal))
            .Where(o => forAll.Length == 0 || statement.Named.Any(m => !m.Contains(ForAny, StringComparison.Ordinal) && m.StartsWith($"{LeanNames.Models}.{o}", StringComparison.Ordinal))).Select(static o => $"typeof({o})")];
        string about = (forAll.Length == 0 ? "" : $"AboutNames = [{string.Join(", ", forAll)}],\n    ")
            + (forAll.Length > 0 && owners.Length == 0 ? "" : $"AboutTypes = [{string.Join(", ", owners)}],   // or About = [Type.Method], AboutNames = [\"Namespace.Type.Method\"]\n    ");
        return $$"""
            // About {{models}}
            [Fact]
            public void {{theorem.Replace('.', '_')}}() => Proofs.Verify(new CodeClaim
            {
                Theorem = "{{theorem}}",
                States = {{Quotes}}
            {{statement.InLines("        ")}}
                    {{Quotes}},
                Fingerprint = "{{statement.Fingerprint}}",
                {{about}}Otherwise = _ => OldTest(),
            });

            """.ReplaceLineEndings("\n");
    }
}
