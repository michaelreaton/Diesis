// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Xml;
using Diesis.Cli;
using Diesis.Cli.Compare;

namespace Diesis.Proving;

/// <summary>What a proof could do for one slow test.</summary>
internal enum SlowTestAnswer
{
    /// <summary>The test itself can be read as a claim, and everything in it has a model.</summary>
    Claim,

    /// <summary>Everything that it calls of the project has a model. A person has to write the claim.</summary>
    Models,

    /// <summary>Something that it calls has no model.</summary>
    NoModel,

    /// <summary>It calls nothing of the project that a claim could be about.</summary>
    NoMethod,

    /// <summary>It is not in the assembly.</summary>
    NotFound,
}

/// <summary>A test method, with all its cases together.</summary>
/// <param name="Type">The class, as the results name it.</param>
/// <param name="Method">The method, without arguments.</param>
/// <param name="Cases">How many results it has.</param>
/// <param name="Time">What they took together.</param>
/// <param name="Failed">How many of the results are a failure.</param>
internal sealed record TestTime(string Type, string Method, int Cases, TimeSpan Time, int Failed = 0)
{
    public string Name => $"{Type}.{Method}";
}

/// <summary>What a run of tests took, from the file that <c>dotnet test --logger trx</c> writes.</summary>
/// <param name="Tests">The slowest first.</param>
/// <param name="Clock">From the start of the run to its end, or null when the file does not say it. Tests that run beside each other take longer together than this.</param>
internal sealed record TestTimes(IReadOnlyList<TestTime> Tests, TimeSpan? Clock)
{
    private const string Space = "http://microsoft.com/schemas/VisualStudio/TeamTest/2010";

    /// <exception cref="InvalidDataException">The file is no list of test results.</exception>
    public static TestTimes Read(Stream file)
    {
        var times = new Dictionary<string, (int Cases, TimeSpan Time, int Failed)>();
        var names = new Dictionary<string, (string Type, string Method)>();
        TimeSpan? clock = null;
        try
        {
            using var reader = XmlReader.Create(file, new XmlReaderSettings { DtdProcessing = DtdProcessing.Prohibit, XmlResolver = null });
            if (reader.MoveToContent() != XmlNodeType.Element || reader.LocalName != "TestRun" || reader.NamespaceURI != Space) throw new InvalidDataException("This is no file of test results (.trx).");
            string test = "";
            while (reader.Read())
            {
                if (reader.NodeType != XmlNodeType.Element || reader.NamespaceURI != Space) continue;
                switch (reader.LocalName)
                {
                    case "Times" when Moment(reader, "start") is { } start && Moment(reader, "finish") is { } finish && finish >= start:
                        clock = finish - start;
                        break;
                    // The rows of a test are inside the result of the whole test, which has the sum.
                    case "UnitTestResult" when reader.Depth == 2 && reader.GetAttribute("testId") is { } id:
                        (int cases, TimeSpan time, int failed) = times.GetValueOrDefault(id);
                        times[id] = (cases + 1, time + (TimeSpan.TryParse(reader.GetAttribute("duration"), CultureInfo.InvariantCulture, out TimeSpan took) ? took : TimeSpan.Zero), failed + (reader.GetAttribute("outcome") is "Failed" or "Error" or "Timeout" or "Aborted" ? 1 : 0));
                        break;
                    case "UnitTest":
                        test = reader.GetAttribute("id") ?? "";
                        break;
                    case "TestMethod" when reader.GetAttribute("className") is { } type && reader.GetAttribute("name") is { } method:
                        names[test] = (type, method);
                        break;
                }
            }
        }
        catch (XmlException problem)
        {
            throw new InvalidDataException($"This is no file of test results (.trx): {problem.Message}", problem);
        }
        return new TestTimes([.. times.Where(t => names.ContainsKey(t.Key)).GroupBy(t => (Type: TypeIn(names[t.Key].Type), Method: MethodIn(names[t.Key].Method, names[t.Key].Type)))
            .Select(static g => new TestTime(g.Key.Type, g.Key.Method, g.Sum(static t => t.Value.Cases), g.Aggregate(TimeSpan.Zero, static (sum, t) => sum + t.Value.Time), g.Sum(static t => t.Value.Failed)))
            .OrderByDescending(static t => t.Time).ThenBy(static t => t.Name, StringComparer.Ordinal)], clock);
    }

    private static DateTimeOffset? Moment(XmlReader reader, string name)
        => DateTimeOffset.TryParse(reader.GetAttribute(name), CultureInfo.InvariantCulture, DateTimeStyles.AssumeUniversal, out DateTimeOffset moment) ? moment : null;

    /// <summary>The name of the type alone: some frameworks write the assembly behind it, and the types or arguments that a class of tests is made with.</summary>
    private static string TypeIn(string type)
    {
        int end = type.AsSpan().IndexOfAny("(<[,`");
        return (end < 0 ? type : type[..end]).Trim().Replace('+', '.');
    }

    /// <summary>The name of the method alone: some frameworks write the arguments of a case behind it, or the type before it.</summary>
    private static string MethodIn(string method, string type)
    {
        string name = method.StartsWith(type + ".", StringComparison.Ordinal) ? method[(type.Length + 1)..] : method;
        int end = name.AsSpan().IndexOfAny("(< ");
        return end <= 0 ? name : name[..end];
    }
}

/// <summary>
/// Says for each slow test of a project whether proofs could take its place, and if not, why. It reads the times of a run and the compiled tests. It runs no test and
/// checks no proof.
/// </summary>
internal sealed class SlowTestsCommand(TextWriter output, TextWriter error)
{
    public const string Usage = "       diesis --slow-tests <results.trx> <tests.dll> [--all] [--framework FOLDER]";

    /// <summary>So many tests are written out one by one without <c>--all</c>. The sums are about all of them.</summary>
    private const int Shown = 20;

    private const string Indent = "                  ";

    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        var plain = new List<string>();
        string? framework = null;
        bool all = false, wrong = false;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--all") all = true;
            else if (args[i] == "--framework" && i + 1 < args.Length && args[i + 1].Length > 0) framework = args[++i];
            else if (args[i].Length == 0 || args[i].StartsWith("--", StringComparison.Ordinal)) wrong = true;
            else plain.Add(args[i]);
        }
        if (wrong || plain.Count != 2)
        {
            Console.Error.WriteLine("usage:" + Usage[6..]);
            return CheckExport.ExitUsage;
        }
        return guarded(plain[0], () => new SlowTestsCommand(Console.Out, Console.Error).Write(plain[0], plain[1], framework, all));
    }

    /// <returns>The exit status of the program.</returns>
    public int Write(string results, string tests, string? framework, bool all)
    {
        TestTimes times;
        try
        {
            using FileStream file = File.OpenRead(results);
            times = TestTimes.Read(file);
        }
        catch (InvalidDataException problem)
        {
            error.WriteLine(SafeText.Of($"{results}: {problem.Message}"));
            return CheckExport.ExitNoInput;
        }
        if (times.Tests.Count == 0)
        {
            error.WriteLine(SafeText.Of($"{results} has no results."));
            return CheckExport.ExitNoInput;
        }
        using CodeLibrary library = CodeLibrary.Beside(tests, framework);
        library.Refusals = [];
        SlowTests slow;
        try
        {
            slow = new SlowTests(library.Open(tests), ProjectAssemblies.Beside(tests));
        }
        catch (Exception problem) when (problem is BadImageFormatException or CodeNotReadException)
        {
            error.WriteLine(SafeText.Of(problem.Message));
            return CheckExport.ExitNoInput;
        }

        (TestTime Test, SlowTestAnswer Answer, IReadOnlyList<string> Why)[] answers = [.. times.Tests.Select(t =>
        {
            (SlowTestAnswer answer, IReadOnlyList<string> why) = slow.Of(t);
            return (t, answer, why);
        })];
        if (answers.All(static a => a.Answer == SlowTestAnswer.NotFound))
        {
            error.WriteLine(SafeText.Of($"None of the tests in {results} is in {tests}."));
            return CheckExport.ExitNoInput;
        }
        TimeSpan sum = Sum(answers.Select(static a => a.Test));
        Line($"{answers.Length} test methods with {answers.Sum(static a => a.Test.Cases)} cases took {Seconds(sum)} together{(times.Clock is { } clock ? $", and the run {Seconds(clock)} on the clock" : "")}.");
        foreach ((TestTime test, SlowTestAnswer answer, IReadOnlyList<string> why) in all ? answers : answers.Take(Shown))
        {
            Line($"{Seconds(test.Time),10} {Part(test.Time, sum),4}  {test.Name}{(test.Cases > 1 ? $" ({test.Cases} cases)" : "")}");
            Line(Indent + answer switch
            {
                SlowTestAnswer.Claim => $"CLAIM: it can be read as a claim. Try: diesis --propose {tests} {why[0]}",
                SlowTestAnswer.Models => "MODELS: all that it calls has models. You have to write the claim.",
                SlowTestAnswer.NoModel => "NO MODEL:",
                SlowTestAnswer.NoMethod => "NOTHING TO PROVE: it calls no method of the project that a claim could be about.",
                _ => "NOT FOUND in this assembly.",
            });
            if (answer != SlowTestAnswer.Claim)
                foreach (string reason in why) Line($"{Indent}  {reason}");
        }
        if (!all && answers.Length > Shown) Line($"{"",10}       {answers.Length - Shown} more with --all");
        Line("");
        foreach ((SlowTestAnswer kind, string text) in Kinds)
        {
            TestTime[] these = [.. answers.Where(a => a.Answer == kind).Select(static a => a.Test)];
            if (these.Length > 0) Line($"{Seconds(Sum(these)),10} {Part(Sum(these), sum),4}  {these.Length} {(these.Length == 1 ? "test" : "tests")} {text}");
        }
        Line("Proofs can save at most the first two of these rows, less what their check takes. That something has a model does not say that a proof is easy, or that it covers all the test asks.");
        return CheckExport.ExitAccepted;
    }

    private static readonly (SlowTestAnswer Kind, string Text)[] Kinds =
    [
        (SlowTestAnswer.Claim, "readable as a claim"),
        (SlowTestAnswer.Models, "with models for all that is called"),
        (SlowTestAnswer.NoModel, "with a call that has no model"),
        (SlowTestAnswer.NoMethod, "without a call that a claim could be about"),
        (SlowTestAnswer.NotFound, "not found in the assembly"),
    ];

    private static TimeSpan Sum(IEnumerable<TestTime> tests) => tests.Aggregate(TimeSpan.Zero, static (sum, t) => sum + t.Time);

    private static string Seconds(TimeSpan time) => time.TotalSeconds.ToString("0.0", CultureInfo.InvariantCulture) + " s";

    private static string Part(TimeSpan part, TimeSpan whole) => (whole > TimeSpan.Zero ? 100 * part.TotalSeconds / whole.TotalSeconds : 0).ToString("0", CultureInfo.InvariantCulture) + "%";

    private void Line(string text) => output.WriteLine(SafeText.Of(text));
}

/// <summary>Finds for the tests of an assembly what of the project they call, and whether that has models.</summary>
internal sealed class SlowTests(CodeAssembly tests, ProjectAssemblies project)
{
    /// <summary>So many reasons are given for one test.</summary>
    private const int Reasons = 3;

    /// <summary>What was found for each method, as many tests call the same.</summary>
    private readonly Dictionary<CilMethod, string?> _known = [];

    /// <returns>The answer, and the reasons for it. For a test that can be read as a claim, its name where it is written: the class of the results may inherit it.</returns>
    public (SlowTestAnswer Answer, IReadOnlyList<string> Why) Of(TestTime test)
    {
        (TypeDefinitionHandle type, CilMethod[] methods) = Find(test);
        if (methods.Length == 0) return (SlowTestAnswer.NotFound, []);
        CodeUse[] uses = [.. ReplacedTest.Read(tests, methods.Select(static m => m.Handle), [type], project.Contains, []).Where(static u => u.Fields is null || u.HasNoStructure)];
        if (uses.Length == 0) return (SlowTestAnswer.NoMethod, []);
        string[] reasons = [.. uses.Select(ReasonFor).OfType<string>().Distinct()];
        if (reasons.Length > 0) return (SlowTestAnswer.NoModel, Shorten(reasons));
        if (methods is not [var only]) return (SlowTestAnswer.Models, [$"There are {methods.Length} tests of this name."]);
        try
        {
            if (MethodClaim.InTest(only, null) is { Count: > 0 } claims && claims.Exists(static c => !c.NamesNoMethod)) return (SlowTestAnswer.Claim, [$"{only.TypeName}.{only.Name}"]);
            return (SlowTestAnswer.Models, []);
        }
        catch (Exception problem) when (problem is NotModeledException or FormatException)
        {
            return (SlowTestAnswer.Models, [$"The test cannot be read as a claim: {(problem is NotModeledException refused ? Reason(refused) : problem.Message)}"]);
        }
    }

    private static string Reason(NotModeledException problem) => problem.Method is { } method ? $"{method}: {problem.Construct}" : problem.Construct;

    private static string[] Shorten(string[] reasons)
        => reasons.Length <= Reasons ? reasons : [.. reasons.Take(Reasons), $"and {reasons.Length - Reasons} more"];

    /// <summary>Why a method that a test calls can have no model, or null.</summary>
    private string? ReasonFor(CodeUse use)
    {
        if (use.Method is not { } method) return $"{use.Text}: {use.Refusal ?? "a name that Lean cannot write"}";
        // The types that it is called with come from .NET or from what the test does. Without them nothing can be said.
        if (method.IsOpen) return $"{use.Text}: a generic method or type without its type arguments";
        if (_known.TryGetValue(method, out string? known)) return known;
        try
        {
            new CodeModels().Add(method);
            return _known[method] = null;
        }
        catch (NotModeledException problem)
        {
            return _known[method] = Reason(problem);
        }
    }

    /// <summary>The class of a test, and the methods of this name in it, or in the nearest class above it that has one.</summary>
    private (TypeDefinitionHandle Type, CilMethod[] Methods) Find(TestTime test)
    {
        MetadataReader metadata = tests.Metadata;
        TypeDefinitionHandle[] types = [.. metadata.TypeDefinitions.Where(t => WithoutParameters(tests.NameOf(t)) == test.Type)];
        foreach (TypeDefinitionHandle start in types)
        {
            for (TypeDefinitionHandle type = start; ;)
            {
                CilMethod[] found = [.. CilMethod.OfType(tests, type, test.Method).Where(static m => m.Address != 0)];
                if (found.Length > 0) return (start, found);
                if (metadata.GetTypeDefinition(type).BaseType is not { IsNil: false, Kind: HandleKind.TypeDefinition } above) break;
                type = (TypeDefinitionHandle)above;
            }
        }
        return (default, []);
    }

    private static string WithoutParameters(string type)
    {
        int end = type.AsSpan().IndexOfAny("`<");
        return end < 0 ? type : type[..end];
    }
}
