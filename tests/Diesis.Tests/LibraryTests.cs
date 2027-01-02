// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli;
using Diesis.Kernel;
using KernelStart = Diesis.Load.KernelStart;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The library package (<c>Diesis.Kernel</c>): the verdicts, axioms and statements are those of
/// the command line, and a check leaves the program that called it alone.
/// </summary>
public sealed class LibraryTests : IDisposable
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-library-").FullName;

    // Small files, and several threads from the start of each.
    public LibraryTests() => CheckExport.FirstThreadStepsForTesting = 0;

    public void Dispose()
    {
        CheckExport.FirstThreadStepsForTesting = null;
        CheckExport.BeforeDeclarationForTesting = null;
        Directory.Delete(_dir, recursive: true);
    }

    private static string Fixture => ExportText.FixturePath("gate-a.ndjson");

    private string Write(IEnumerable<string> lines, string name = "file.ndjson")
    {
        string path = Path.Combine(_dir, name);
        File.WriteAllText(path, string.Join('\n', lines) + "\n");
        return path;
    }

    // ---- before the first check ----------------------------------------------------------------

    private const string Unfit = "this runtime is not the one the program was made for";

    // What the program assumes about the runtime is compared before anything is read. The library has no program
    // of its own to ask, so its driver asks.
    [Fact]
    public void The_library_checks_nothing_on_a_runtime_that_does_not_fit()
    {
        KernelStart.Pretended.Value = Unfit;
        try
        {
            string missing = Path.Combine(_dir, "missing.ndjson");
            Assert.Equal(Unfit, Assert.Throws<CheckerFaultException>(() => ProofChecker.Check(Fixture)).InnerException!.Message);
            Assert.Equal(Unfit, Assert.Throws<CheckerFaultException>(() => ProofChecker.Check(missing)).InnerException!.Message);
            Assert.Equal(Unfit, Assert.Throws<CheckerFaultException>(() => ProofSession.Open(Fixture)).InnerException!.Message);
        }
        finally { KernelStart.Pretended.Value = null; }
        Assert.Equal(CheckVerdict.Accepted, ProofChecker.Check(Fixture).Verdict);
    }

    // The tool for all versions of Lean loads the program of one kernel and calls its entry point, so this holds for it too.
    [Theory]
    [InlineData()]
    [InlineData("--version")]
    [InlineData("--check-export", "x")]
    [InlineData("--arena-export", "x")]
    [InlineData("--compare", "x", "y")]
    [InlineData("--why", "x")]
    [InlineData("--seal", "x")]
    [InlineData("--changed", "x")]
    [InlineData("--serve")]
    public void The_program_that_the_tool_starts_asks_first_whatever_it_is_told_to_do(params string[] args)
    {
        Assert.Equal(typeof(Program).GetMethod(nameof(Program.Main)), typeof(Program).Assembly.EntryPoint);
        KernelStart.Pretended.Value = Unfit;
        try
        {
            (int exit, string output, string error) = Cli.Run(args);
            Assert.Equal(CheckExport.ExitInternalError, exit);
            Assert.Empty(output);
            Assert.Equal($"diesis: internal error: {Unfit}", error.TrimEnd());
        }
        finally { KernelStart.Pretended.Value = null; }
    }

    // ---- the answer, against the command line's ------------------------------------------------

    [Theory]
    [InlineData("gate-a.ndjson", 1)]
    [InlineData("gate-a.ndjson", 4)]
    [InlineData("gate-b.ndjson", 1)]
    public void Every_declaration_has_the_kind_statement_and_axioms_of_the_command_line(string fixture, int threads)
    {
        string path = ExportText.FixturePath(fixture), json = Path.Combine(_dir, "report.json");
        string[] names = [.. DeclaredNames(path)];
        Assert.True(names.Length > 30);
        string[] args = ["--check-export", path, .. names.SelectMany(n => new[] { "--target", n, "--expect-kind", n + "=any" }),
            "--allow-axioms", "propext,Quot.sound,Classical.choice,myAx=" + new string('0', 64), "--json", json];
        Assert.Equal(3, Cli.Run(args).Exit); // myAx is not what that pin says, which is not asked here
        JsonElement report = Cli.Json(json);

        CheckResult result = ProofChecker.Check(path, new CheckOptions { Names = names, Threads = threads });

        Assert.Equal(CheckVerdict.Accepted, result.Verdict);
        Assert.Null(result.FailedDeclaration);
        Assert.Equal(names.Length, result.Declarations.Count);
        foreach (string name in names)
        {
            JsonElement target = Cli.Target(report, name);
            DeclarationInfo mine = result.Declarations[name];
            Assert.Equal(name, mine.Name);
            Assert.Equal(target.GetProperty("statement").GetString(), mine.Statement);
            Assert.Equal(Cli.Strings(target.GetProperty("axioms")), mine.Axioms.Select(a => a.Name));
            string kind = target.GetProperty("kind").GetString()!;
            Assert.Equal(kind == "quot" ? "quotient" : kind, mine.Kind.ToString().ToLowerInvariant());
        }
        Assert.Equal(
            ["Classical.choice", "Quot.sound", "myAx", "propext"],
            result.Axioms.Select(a => a.Name));
        Assert.Equal(["Classical.choice", "Quot.sound", "propext"], result.Axioms.Where(a => a.IsStandard).Select(a => a.Name));
        foreach (JsonElement allowed in report.GetProperty("allowedAxioms").EnumerateArray())
            Assert.Equal(allowed.GetProperty("statement").GetString(),
                result.Axioms.Single(a => a.Name == allowed.GetProperty("name").GetString()).Statement);
    }

    // Every name of the name table that the file declares: families come with constructors and recursors.
    private static IEnumerable<string> DeclaredNames(string path)
    {
        ExportText text = ExportText.Load(Path.GetFileName(path));
        foreach (string line in text.Lines)
        {
            JsonObject record = JsonNode.Parse(line)!.AsObject();
            foreach (string kind in (string[])["thm", "def", "axiom", "opaque", "quot"])
                if (record[kind] is JsonObject d) yield return text.NameText(d["name"]!.GetValue<int>());
            if (record["inductive"] is not JsonObject family) continue;
            foreach (string part in (string[])["types", "ctors", "recs"])
                foreach (JsonNode? member in family[part]!.AsArray())
                    yield return text.NameText(member!["name"]!.GetValue<int>());
        }
    }

    [Fact]
    public void A_name_that_the_file_does_not_declare_is_not_in_the_result()
    {
        CheckResult result = ProofChecker.Check(Fixture, new CheckOptions { Names = ["t_none", "t_missing", "«t_none»"] });

        Assert.Equal(CheckVerdict.Accepted, result.Verdict);
        Assert.Equal(["t_none", "«t_none»"], result.Declarations.Keys.Order(StringComparer.Ordinal));
        Assert.Equal("t_none", result.Declarations["«t_none»"].Name);
    }

    [Fact]
    public void Without_options_the_file_is_checked_and_its_axioms_are_reported()
    {
        CheckResult result = ProofChecker.Check(Fixture);

        Assert.Equal(CheckVerdict.Accepted, result.Verdict);
        Assert.Equal(4, result.Axioms.Count);
        Assert.Empty(result.Declarations);
        Assert.Equal(LeanProfile.Version, ProofChecker.LeanVersion);
    }

    [Fact]
    public void An_axiom_with_a_standard_name_that_states_something_else_is_not_standard()
    {
        // axiom propext : False
        string path = Write([
            ProfileFixtures.Header,
            """{"in":1,"str":{"pre":0,"str":"propext"}}""",
            """{"in":2,"str":{"pre":0,"str":"P"}}""",
            """{"ie":0,"sort":0}""",
            """{"ie":1,"const":{"name":2,"us":[]}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":1}}""",
        ]);

        CheckResult result = ProofChecker.Check(path);

        Assert.Equal(CheckVerdict.Accepted, result.Verdict);
        Assert.Equal([("P", false), ("propext", false)], result.Axioms.Select(a => (a.Name, a.IsStandard)));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void An_invalid_declaration_is_named_and_nothing_else_is_reported(int threads)
    {
        // t_wrap is given the proof of another theorem.
        ExportText text = ExportText.Load("gate-a.ndjson");
        (string kind, JsonObject body) = text.Declaration("t_wrap");
        body["value"] = text.Declaration("t_none").Body["value"]!.DeepClone();
        text.SetDeclaration("t_wrap", kind, body);
        string path = text.Write(_dir, "tampered.ndjson");
        Assert.Equal(1, Cli.Run("--check-export", path).Exit);

        CheckResult result = ProofChecker.Check(path, new CheckOptions { Names = ["t_none", "t_propext"], Threads = threads });

        Assert.Equal(CheckVerdict.Rejected, result.Verdict);
        Assert.Equal("t_wrap", result.FailedDeclaration);
        Assert.NotEmpty(result.Reason);
        Assert.Empty(result.Axioms);
        Assert.Empty(result.Declarations);
    }

    [Fact]
    public void A_malformed_file_is_rejected_and_one_for_another_Lean_is_declined()
    {
        string[] lines = File.ReadAllLines(Fixture);

        CheckResult malformed = ProofChecker.Check(Write([.. lines, "{"]));
        Assert.Equal(CheckVerdict.Rejected, malformed.Verdict);
        Assert.Null(malformed.FailedDeclaration);
        Assert.NotEmpty(malformed.Reason);

        lines[0] = lines[0].Replace("\"" + LeanProfile.Version + "\"", "\"4.1.0\"", StringComparison.Ordinal);
        CheckResult other = ProofChecker.Check(Write(lines));
        Assert.Equal(CheckVerdict.Declined, other.Verdict);
        Assert.Null(other.FailedDeclaration);
        Assert.Contains("Lean " + LeanProfile.Version, other.Reason, StringComparison.Ordinal);
        Assert.Empty(other.Axioms);
    }

    // ---- what is no answer ------------------------------------------------------------------------

    [Fact]
    public void A_file_that_cannot_be_read_and_wrong_arguments_throw()
    {
        Assert.Throws<FileNotFoundException>(() => ProofChecker.Check(Path.Combine(_dir, "none.ndjson")));
        Assert.Throws<DirectoryNotFoundException>(() => ProofChecker.Check(Path.Combine(_dir, "none", "none.ndjson")));
        Assert.Throws<ArgumentNullException>(() => ProofChecker.Check(null!));
        Assert.Throws<ArgumentException>(() => ProofChecker.Check(""));
        Assert.Throws<ArgumentException>(() => ProofChecker.Check(Fixture, new CheckOptions { Names = ["a..b"] }));
        Assert.Throws<ArgumentOutOfRangeException>(() => ProofChecker.Check(Fixture, new CheckOptions { Threads = 0 }));
        Assert.Throws<ArgumentOutOfRangeException>(() => ProofChecker.Check(Fixture, new CheckOptions { MemoryLimitBytes = 0 }));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void A_fault_in_the_checker_is_no_verdict(int threads)
    {
        CheckExport.BeforeDeclarationForTesting = name =>
        {
            if (name == "t_none") throw new InvalidOperationException("planted");
        };

        CheckerFaultException fault = Assert.Throws<CheckerFaultException>(
            () => ProofChecker.Check(Fixture, new CheckOptions { Threads = threads }));
        Assert.Contains("planted", fault.ToString(), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void Reaching_the_memory_limit_is_declined(int threads)
    {
        CheckResult result = ProofChecker.Check(Fixture, new CheckOptions { MemoryLimitBytes = 1, Threads = threads });

        Assert.Equal(CheckVerdict.Declined, result.Verdict);
        Assert.Contains("memory limit", result.Reason, StringComparison.Ordinal);

        Assert.Equal(CheckVerdict.Accepted,
            ProofChecker.Check(Fixture, new CheckOptions { MemoryLimitBytes = long.MaxValue, Threads = threads }).Verdict);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void Cancelling_ends_a_check_in_the_middle_of_a_declaration(int threads)
    {
        string path = Write(LongCheck());
        using var stop = new CancellationTokenSource();
        long cancelled = 0;
        using CancellationTokenRegistration noted = stop.Token.Register(() => cancelled = Stopwatch.GetTimestamp());
        CheckExport.BeforeDeclarationForTesting = name =>
        {
            // With several threads the declarations are only registered here, and checked after the last one.
            if (name == "slow0") stop.CancelAfter(200);
        };

        OperationCanceledException thrown = Assert.ThrowsAny<OperationCanceledException>(
            () => ProofChecker.Check(path, new CheckOptions { Threads = threads, CancellationToken = stop.Token }));

        Assert.Equal(stop.Token, thrown.CancellationToken);
        // To its end the check takes minutes. The time allowed only has to outlast a loaded machine.
        Assert.InRange(Stopwatch.GetElapsedTime(cancelled).TotalSeconds, 0, 30);
    }

    // T : Type, t : T, c : T → T, P : T → Type, p : P (f40 t), where f0 = c and f(i+1) = f(i) ∘ f(i), and
    // g likewise. Then slow : P (g40 t) := p eight times, for which 2^40 applications of c are compared.
    private static List<string> LongCheck()
    {
        var lines = new List<string> { ProfileFixtures.Header };
        int names = 0, terms = 0;
        int Name(string s) { lines.Add($$$"""{"in":{{{++names}}},"str":{"pre":0,"str":"{{{s}}}"}}"""); return names; }
        int Term(string body) { lines.Add($$$"""{"ie":{{{terms}}},"{{{body}}}}"""); return terms++; }
        int Const(int name) => Term($$$""""const":{"name":{{{name}}},"us":[]}"""");
        int App(int fn, int arg) => Term($$$""""app":{"arg":{{{arg}}},"fn":{{{fn}}}}"""");
        int x = Name("x");
        int Bind(string kind, int type, int body)
            => Term($$$""""{{{kind}}}":{"binderInfo":"default","body":{{{body}}},"name":{{{x}}},"type":{{{type}}}}"""");
        int Axiom(string name, int type)
        {
            int n = Name(name);
            lines.Add($$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{n}}},"type":{{{type}}}}}""");
            return Const(n);
        }
        int Def(string name, int type, int value)
        {
            int n = Name(name);
            lines.Add($$$"""{"def":{"all":[{{{n}}}],"hints":"abbrev","levelParams":[],"name":{{{n}}},"safety":"safe","type":{{{type}}},"value":{{{value}}}}}""");
            return Const(n);
        }

        lines.Add("""{"il":1,"succ":0}""");
        int sort = Term(""""sort":1"""");
        int big = Axiom("T", sort);
        int function = Bind("forallE", big, big);
        int t = Axiom("t", big), c = Axiom("c", function), property = Axiom("P", Bind("forallE", big, sort));
        int bound = Term(""""bvar":0"""");
        int Tower(string name, int first)
        {
            int f = Def(name + "0", function, first);
            for (int i = 1; i <= 40; i++) f = Def(name + i, function, Bind("lam", big, App(f, App(f, bound))));
            return App(f, t);
        }
        int one = Tower("f", c), two = Tower("g", Bind("lam", big, App(c, bound)));
        int p = Axiom("p", App(property, one));
        for (int i = 0; i < 8; i++) Def("slow" + i, App(property, two), p);
        return lines;
    }

    [Fact]
    public void A_token_that_is_already_cancelled_starts_no_check()
        => Assert.ThrowsAny<OperationCanceledException>(
            () => ProofChecker.Check(Path.Combine(_dir, "none.ndjson"), new CheckOptions { CancellationToken = new CancellationToken(true) }));

    // ---- the calling program ------------------------------------------------------------------------

    [Fact]
    public void A_check_writes_nothing_and_no_setting_of_the_process_reaches_it()
    {
        (string Name, string Value)[] settings =
        [
            ("DIESIS_FUEL", "1"), ("DIESIS_LIMIT", "1"), ("DIESIS_WORK", "not a number"), ("DIESIS_JOBS", "x"),
            ("DIESIS_MEMORY_LIMIT_BYTES", "1"), ("DIESIS_STOP", "t_none"), ("DIESIS_TRACE", "t_none"), ("DIESIS_CROSSCHECK", "1"),
        ];
        TextWriter stdout = Console.Out, stderr = Console.Error;
        using var written = new StringWriter();
        Console.SetOut(written);
        Console.SetError(written);
        foreach ((string name, string value) in settings) Environment.SetEnvironmentVariable(name, value);
        try
        {
            foreach (int threads in (int[])[1, 3])
                Assert.Equal(CheckVerdict.Accepted, ProofChecker.Check(Fixture, new CheckOptions { Threads = threads }).Verdict);
        }
        finally
        {
            foreach ((string name, _) in settings) Environment.SetEnvironmentVariable(name, null);
            Console.SetOut(stdout);
            Console.SetError(stderr);
        }
        Assert.Equal("", written.ToString());
    }

    [Fact]
    public async Task Checks_at_the_same_time_do_not_disturb_each_other()
    {
        ExportText text = ExportText.Load("gate-a.ndjson");
        (string kind, JsonObject body) = text.Declaration("t_wrap");
        body["value"] = text.Declaration("t_none").Body["value"]!.DeepClone();
        text.SetDeclaration("t_wrap", kind, body);
        string bad = text.Write(_dir, "tampered.ndjson"), other = ExportText.FixturePath("gate-b.ndjson");
        string expected = ProofChecker.Check(bad).Reason;

        CheckResult[] results = await Task.WhenAll(Enumerable.Range(0, 12).Select(i => Task.Run(() => ProofChecker.Check(
            (i % 3) switch { 0 => Fixture, 1 => bad, _ => other },
            new CheckOptions { Threads = 1 + i % 2, Names = ["t_wrap"] }))));

        for (int i = 0; i < results.Length; i++)
        {
            Assert.Equal(i % 3 == 1 ? CheckVerdict.Rejected : CheckVerdict.Accepted, results[i].Verdict);
            if (i % 3 == 1) Assert.Equal(("t_wrap", expected), (results[i].FailedDeclaration, results[i].Reason));
            else Assert.Equal(["Classical.choice"], results[i].Declarations["t_wrap"].Axioms.Select(a => a.Name));
        }
    }

    /// <summary>
    /// A program that uses the package sees these types and only these. Adding one is a promise
    /// to keep it, so this list is to be changed on purpose.
    /// </summary>
    [Fact]
    public void The_public_types_are_these_and_mention_no_other_type_of_Diesis()
    {
        Assembly library = typeof(ProofChecker).Assembly;
        Type[] types = [.. library.GetExportedTypes().OrderBy(t => t.Name, StringComparer.Ordinal)];
        Assert.Equal(
            ["AxiomInfo", "CheckOptions", "CheckResult", "CheckVerdict", "CheckerFaultException", "DeclarationInfo",
                "DeclarationKind", "ProofChecker", "ProofSession", "Question", "QuestionOptions", "Term", "TermBinder", "Universe"],
            types.Select(t => t.Name));

        IEnumerable<Type> Parts(Type t) => t.IsGenericType ? t.GetGenericArguments().SelectMany(Parts).Append(t) : [t];
        foreach (Type type in types)
            foreach (MemberInfo member in type.GetMembers(BindingFlags.Public | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly))
            {
                Type[] used = member switch
                {
                    MethodInfo m => [m.ReturnType, .. m.GetParameters().Select(p => p.ParameterType)],
                    ConstructorInfo c => [.. c.GetParameters().Select(p => p.ParameterType)],
                    PropertyInfo p => [p.PropertyType],
                    FieldInfo f => [f.FieldType],
                    _ => [],
                };
                foreach (Type t in used.SelectMany(Parts))
                    Assert.True(t.Assembly == library || !t.Assembly.GetName().Name!.StartsWith("diesis", StringComparison.OrdinalIgnoreCase),
                        string.Create(CultureInfo.InvariantCulture, $"{type.Name}.{member.Name} mentions {t}"));
            }
    }
}
