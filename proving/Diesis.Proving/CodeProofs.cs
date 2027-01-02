// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Diagnostics.CodeAnalysis;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using System.Text;
using System.Threading;
using Diesis.Cli;

namespace Diesis.Proving;

/// <summary>
/// Theorems about compiled methods, for test projects. One file holds the proofs of a project, and
/// one object of this class serves all tests that rest on them.
/// </summary>
/// <remarks>
/// A test with a proof does four things, and needs no Lean for them. It makes a model of the method again, from the
/// assembly that is loaded. It compares this model with the one the theorem is about. It checks
/// the whole file with both kernels of Diesis, once for all tests. And it compares the statement with the one in the test.
/// Any number of tests may ask at the same time.
/// </remarks>
public sealed class CodeProofs
{
    private readonly string _path;
    private readonly Lazy<(ProvedCode? Proof, string Reason)> _checked;
    private readonly Lock _asking = new();
    private TimeSpan _fileTime;

    // What was read of the assemblies of each context, for the next claim. It goes with the context.
    private readonly ConditionalWeakTable<AssemblyLoadContext, LoadedCode> _codes = [];

    private CodeProofs(string path)
    {
        _path = path;
        _checked = new(() =>
        {
            long started = Stopwatch.GetTimestamp();
            (ProvedCode?, string) result = ProofFile.Check(path, RecordsFolder);
            _fileTime = Stopwatch.GetElapsedTime(started);
            return result;
        }, LazyThreadSafetyMode.ExecutionAndPublication);
    }

    /// <summary>
    /// The name of an environment variable. When it is <c>1</c>, <see cref="Verify"/> fails where it would run an old test in place of a proof. So it does without it on a build server, where <c>CI</c> or
    /// <c>TF_BUILD</c> is <c>true</c>: a test whose old form has run is as green as one with a proof, and the note that says so can be overlooked. <c>0</c> lets old tests run there too.
    /// </summary>
    public const string RequiredVariable = "DIESIS_PROOFS_REQUIRED";

    /// <summary>
    /// The name of an environment variable with the whole path of a folder. When it is set, <see cref="Verify"/> also runs each old test, measures how long it takes, and writes what it has found
    /// into this folder. <c>diesis --proved</c> makes the account of the project from that. An old test that fails although the claim is proved makes the test fail.
    /// </summary>
    public const string ReportVariable = ClaimRecord.Variable;

    /// <summary>
    /// The name of an environment variable with the whole path of a folder, for a build server. There the second kernel checks the proof file in every run, unless this names a folder in which the
    /// server keeps files from one run to the next, such as its cache. Then it is asked once for each proof file and each build of Diesis, as on a developer's machine. The first kernel still checks
    /// the whole file in every run, and the proofs are compared with the loaded code in every run. Whoever can write into this folder can say that the second kernel has accepted a file.
    /// </summary>
    public const string RecordsVariable = "DIESIS_SECOND_KERNEL_RECORDS";

    /// <summary>Where the answers of the second kernel are kept, or null to ask it in this run whatever it has said before.</summary>
    private static string? RecordsFolder => Environment.GetEnvironmentVariable(RecordsVariable) switch
    {
        { Length: > 0 } folder => Path.IsPathFullyQualified(folder) ? folder : throw new CodeProofException($"{RecordsVariable} has to be the whole path of a folder, and is {folder}."),
        _ => IsBuildServer ? null : Path.Combine(AppContext.BaseDirectory, SecondOpinions.Folder),
    };

    private static readonly string[] s_buildServers = ["CI", "TF_BUILD"];

    private static bool IsBuildServer => s_buildServers.Any(static v => string.Equals(Environment.GetEnvironmentVariable(v), "true", StringComparison.OrdinalIgnoreCase));

    /// <summary>Why no old test may run in place of a proof, or null when it may. A build server says that it is one: most set <c>CI</c>, and Azure sets <c>TF_BUILD</c>.</summary>
    private static string? RequiredBecause => Environment.GetEnvironmentVariable(RequiredVariable) switch
    {
        "1" => $"because {RequiredVariable} is set",
        "0" => null,
        _ => s_buildServers.FirstOrDefault(static v => string.Equals(Environment.GetEnvironmentVariable(v), "true", StringComparison.OrdinalIgnoreCase)) is { } server
            ? $"because this is a build server ({server} is set). With {RequiredVariable}=0 it would run" : null,
    };

    /// <summary>Names a proof file: an export of the theorems, plain or compressed with gzip. It is read and checked when the first question comes.</summary>
    /// <param name="path">Its path. One that is not absolute begins at the folder of the running program, where a test project copies its files.</param>
    public static CodeProofs Open(string path)
    {
        ArgumentException.ThrowIfNullOrEmpty(path);
        return new CodeProofs(Path.Combine(AppContext.BaseDirectory, path));
    }

    /// <summary>
    /// Makes sure that a claim is proved for the code that is loaded. If only the code has changed since the proof was
    /// made, <see cref="CodeClaim.Otherwise"/> runs in its place, and a note says that the claim is not proved.
    /// </summary>
    /// <remarks>
    /// The note goes to the console and into a file beside the program, from which the build files of this package make a warning of <c>dotnet test</c>. Most test runners show
    /// nothing of what a test that passes has written.
    /// </remarks>
    /// <param name="claim">The claim, with the theorem that proves it.</param>
    /// <param name="test">The name of the test, for the account of the project. The compiler puts in that of the calling method.</param>
    /// <returns>What was found. It is <see cref="ClaimStatus.Proved"/>, or <see cref="ClaimStatus.CodeChanged"/> after <see cref="CodeClaim.Otherwise"/> has run.</returns>
    /// <exception cref="CodeProofException">The claim is not proved, and <see cref="CodeClaim.Otherwise"/> may not or cannot take its place, or <see cref="RequiredVariable"/> forbids it.</exception>
    /// <exception cref="IOException">The proof file could not be read, or the note could not be written.</exception>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public ClaimResult Verify(CodeClaim claim, [CallerMemberName] string test = "")
    {
        var found = new Found();
        ClaimResult result = Check(claim, found);
        if (Environment.GetEnvironmentVariable(ReportVariable) is { Length: > 0 } folder) return VerifyAndReport(claim, test, result, found, folder);
        RequireAnswer(claim, result);
        if (result.Status == ClaimStatus.CodeChanged)
        {
            NotProvedNote.Write(claim.Theorem, test, result.Message);
            claim.Otherwise!(result.Message);
        }
        return result;
    }

    /// <summary>Whether the claim is proved, or its old test may answer in place of the proof.</summary>
    private static void RequireAnswer(CodeClaim claim, ClaimResult result)
    {
        if (result.Status == ClaimStatus.Proved) return;
        if (result.Status != ClaimStatus.CodeChanged || claim.Otherwise is null) throw new CodeProofException(result.Message);
        if (RequiredBecause is { } why) throw new CodeProofException($"{result.Message}\nThe old test was not run in its place, {why}.");
    }

    private ClaimResult VerifyAndReport(CodeClaim claim, string test, ClaimResult result, Found found, string folder)
    {
        bool isProved = result.Status == ClaimStatus.Proved;
        TimeSpan? oldTime = null;
        string? failure = null;
        try
        {
            RequireAnswer(claim, result);
            if (claim.Otherwise is not { } otherwise) return result;
            if (!isProved) NotProvedNote.Write(claim.Theorem, test, result.Message);
            long started = Stopwatch.GetTimestamp();
            try
            {
                otherwise(isProved ? $"{claim.Theorem} is proved. The old test runs too, because {ReportVariable} is set." : result.Message);
                oldTime = Stopwatch.GetElapsedTime(started);
            }
            catch (Exception problem)
            {
                failure = problem.Message;
                if (!isProved) throw;
                throw new CodeProofException($"{claim.Theorem} is proved for the code that is loaded, and the old test fails. Either the theorem says less than the test, or the test looks at something else, "
                    + $"or Diesis is wrong about the code. The test said: {problem.Message}", problem);
            }
            return result;
        }
        finally
        {
            new ClaimRecord
            {
                Project = AppContext.BaseDirectory, Test = test, Theorem = claim.Theorem, States = claim.States, IsProved = isProved, Kernels = result.Kernels, Message = result.Message, Time = DateTime.UtcNow,
                ProofFile = _path, FileTime = _fileTime, ClaimTime = found.Time, OldTestTime = oldTime, OldTestFailure = failure, Methods = found.Methods,
                Apart = [.. claim.Apart.Select(static m => $"{m.Method.DeclaringType}.{m.Method.Name}").Concat(claim.ApartTypes.Select(static t => t.ToString()))],
            }.WriteTo(folder);
        }
    }

    /// <summary>What <see cref="Check(CodeClaim)"/> finds on its way.</summary>
    private sealed class Found
    {
        /// <summary>Each method that the statement speaks about, by the name of its model.</summary>
        public Dictionary<string, CodeUse> Modeled { get; } = [];

        /// <summary>The structures whose fields the models speak about.</summary>
        public ModelRecord[] Types { get; set; } = [];

        public IReadOnlyList<ProvedMethod> Methods { get; set; } = [];

        /// <summary>The methods that the claim names by a text.</summary>
        public List<CilMethod> Named { get; } = [];

        /// <summary>The methods that the statement itself has. The claim may name only their type.</summary>
        public CilMethod[] Stated { get; set; } = [];

        /// <summary>Whether the old test runs as well, and shows what nobody can read off its code.</summary>
        public bool IsRun { get; init; }

        /// <summary>How long it took, without the proof file.</summary>
        public TimeSpan Time { get; set; }
    }

    /// <summary>Looks whether a claim is proved for the code that is loaded, and says what is missing. Runs nothing else.</summary>
    /// <exception cref="IOException">The proof file could not be read.</exception>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public ClaimResult Check(CodeClaim claim) => Check(claim, new Found());

    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private ClaimResult Check(CodeClaim claim, Found found)
    {
        ArgumentNullException.ThrowIfNull(claim);
        if (claim.About.Count + claim.AboutNames.Count + claim.AboutTypes.Count == 0) throw new ArgumentException("A claim has to name at least one method or type.", nameof(claim));

        (ProvedCode? proof, string reason) = _checked.Value;
        if (proof is null) return new ClaimResult(ClaimStatus.NotProved, $"The kernel does not accept {_path}. {reason}");
        lock (_asking)
        {
            long started = Stopwatch.GetTimestamp();
            ClaimResult result = Waited(claim, Check(proof, claim, found)).By(proof.Kernels);
            found.Time = Stopwatch.GetElapsedTime(started);
            return result;
        }
    }

    /// <summary>
    /// The same answer, unless it lets an old test take part for which nobody waits. Such a test passes whatever it finds, and neither a proof nor <see cref="Verify"/> may go by that.
    /// </summary>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    private ClaimResult Waited(CodeClaim claim, ClaimResult result)
    {
        if (claim.Otherwise is null || result.Status == ClaimStatus.NotProved) return result;
        try
        {
            return claim.Otherwise.GetInvocationList().Select(t => NotWaitedFor.In(CodeIn(AssemblyLoadContext.GetLoadContext(t.Method.Module.Assembly) ?? AssemblyLoadContext.Default).MethodOf(t.Method))).FirstOrDefault(static n => n is not null) is not { } way ? result
                : new ClaimResult(ClaimStatus.DoesNotReplace, $"{claim.Theorem} cannot be used with this old test: Otherwise {way}. So the test ends before its work is done, and passes whatever comes out. "
                    + "Let Otherwise wait, as in _ => OldTestAsync().GetAwaiter().GetResult().");
        }
        catch (Exception problem) when (problem is CodeNotReadException or NotModeledException)
        {
            // Nobody reads this code here, and then the other questions about it have no answer either.
            return result.Status == ClaimStatus.Proved ? new ClaimResult(ClaimStatus.DoesNotReplace, $"{NoReplacement(claim)}What the test calls cannot be seen: {problem.Message}") : result;
        }
    }

    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private ClaimResult Check(ProvedCode proof, CodeClaim claim, Found found)
    {
        if (proof.Statement(claim.Theorem) is not { } statement)
            return new ClaimResult(ClaimStatus.NotProved, $"{_path} has no theorem {claim.Theorem}.");
        if (statement.Axioms.Count > 0)
            return new ClaimResult(ClaimStatus.NotProved, $"The proof of {claim.Theorem} rests on {string.Join(", ", statement.Axioms)}, which nothing proves.");
        if (!SameText(statement.Text, claim.States) || !string.Equals(statement.Fingerprint, claim.Fingerprint, StringComparison.OrdinalIgnoreCase))
            return new ClaimResult(ClaimStatus.NotProved,
                $"{claim.Theorem} does not state what the test says. If this is what is meant, the test has to say:\n"
                + $"States = \"\"\"\n{statement.InLines("")}\n\"\"\",\nFingerprint = \"{statement.Fingerprint}\",");

        // Nothing is run here but what .NET itself runs to load an assembly.
        var models = new CodeModels();
        Assembly[] assemblies = AssembliesOf(claim);
        LoadedCode code = CodeIn((assemblies.Length > 0 ? AssemblyLoadContext.GetLoadContext(assemblies[0]) : null) ?? AssemblyLoadContext.Default);
        string[] rounds;
        try
        {
            foreach (string text in claim.AboutNames)
            {
                // A name that fits no method is a mistake in the test. The old test must not cover it up.
                if (code.Named(text, assemblies, out string problem) is not { } method) return new ClaimResult(ClaimStatus.NotProved, problem);
                found.Named.Add(method);
            }
            CodeAssembly[] places = [.. assemblies.Select(code.Read).Concat(found.Named.Select(static m => m.Assembly)).Distinct()];
            foreach (CilMethod method in claim.About.Select(m => code.MethodOf(m.Method)).Concat(found.Named))
            {
                string name = models.AddWithCondition(method);
                if (!statement.Models.Contains(name))
                    return new ClaimResult(ClaimStatus.NotProved, $"{claim.Theorem} says nothing about {name}.");
            }
            foreach (Type type in claim.AboutTypes)
            {
                string name = code.NameOf(type);
                if (!statement.Models.Any(m => IsOf(m, name)))
                    return new ClaimResult(ClaimStatus.NotProved, $"{claim.Theorem} says nothing about {name}.");
            }
            // The statement may speak about more methods than the test names. Their models have to be right too. Each brings those it calls, and may bring an assembly in which another is.
            while (true)
            {
                string[] others = [.. statement.Models.Except(Names(models))];
                // A loop belongs to its method. When the code no longer has it, what differs is said below.
                rounds = [.. others.Where(name => models.Methods.Any(m => LeanNames.IsPartOf(name, m.Name)))];
                string[] open = [.. others.Except(rounds)];
                if (open.Length == 0) break;
                if (!open.Any(name => AddOther(name, models, code, places)))
                    return new ClaimResult(ClaimStatus.CodeChanged, $"{claim.Theorem} speaks about {open[0]}, and there is no such method or type.");
            }
            // The type can lack a method that another library has in a type with the same name.
            foreach (Type type in claim.AboutTypes)
            {
                string name = code.NameOf(type);
                CodeAssembly own = code.Read(type.Assembly);
                if (statement.Models.FirstOrDefault(m => IsOf(m, name) && models.SourceOf(m) != own) is { } other)
                    return new ClaimResult(ClaimStatus.CodeChanged, $"{claim.Theorem} speaks about {other}. That one is in {models.SourceOf(other)?.Name}, and the test names the type {LoadedCode.NameInCode(type)} of {own.Name}.");
            }
        }
        catch (NotModeledException problem)
        {
            return new ClaimResult(ClaimStatus.CodeChanged, problem.Message);
        }
        catch (CodeNotReadException problem)
        {
            return new ClaimResult(ClaimStatus.CodeChanged, problem.Message);
        }

        // A method that others call may have a model that is right for their calls only. No statement may speak of it without the condition for that.
        if (models.Methods.FirstOrDefault(m => m.Model.HasConditions && statement.Named.Any(n => n == m.Name || LeanNames.IsPartOf(n, m.Name))) is { Model: { } some })
            return new ClaimResult(ClaimStatus.CodeChanged, new NotModeledException(MethodTranslator.WhyNotForAll(some), some.Method.Display).Message
                + $" For calls where that is not so there is {LeanNames.Of(some.Method)}{LeanNames.When}, which asks for it in the statement.");
        if (proof.Differs(models.Structures, models.Definitions) is { } difference) return new ClaimResult(ClaimStatus.CodeChanged, difference);
        if (rounds.Except(Names(models)).FirstOrDefault() is { } missing)
            return new ClaimResult(ClaimStatus.CodeChanged, $"{claim.Theorem} speaks about {missing}, and {(missing.EndsWith(LeanNames.OneCall, StringComparison.Ordinal) ? "that method does not call itself" : "there is no such loop")}.");
        foreach ((MethodModel model, string name) in models.Methods)
        {
            found.Modeled.Add(name, ReplacedTest.UseOf(model.Method));
            if (model.HasConditions) found.Modeled.TryAdd(name + LeanNames.When, ReplacedTest.UseOf(model.Method));
        }
        found.Types = [.. models.Types];
        found.Stated = [.. models.Methods.Where(IsNamed).Select(static m => m.Model.Method)];
        found.Methods = [.. models.Methods.Select(m => new ProvedMethod(m.Model.Method.Assembly.ModuleId, MetadataTokens.GetToken(m.Model.Method.Handle), m.Model.Method.Display,
            IsNamed(m), m.Model.Method.Context.OfType.Count + m.Model.Method.TypeArguments.Count > 0))];
        return LeftOut(claim, statement, found, code) is { } left
            ? new ClaimResult(ClaimStatus.DoesNotReplace, left)
            : new ClaimResult(ClaimStatus.Proved, $"{claim.Theorem} is proved for the code that is loaded. {proof.CheckedBy}");

        static bool IsOf(string model, string type) => model == type || model.StartsWith(type + ".", StringComparison.Ordinal);

        bool IsNamed((MethodModel Model, string Name) method) => statement.Named.Contains(method.Name) || (method.Model.HasConditions && statement.Named.Contains(method.Name + LeanNames.When));
    }

    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    private LoadedCode CodeIn(AssemblyLoadContext context)
    {
        if (_codes.TryGetValue(context, out LoadedCode? known)) return known;
        var code = new LoadedCode();
        _codes.Add(context, code);
        return code;
    }

    /// <summary>
    /// Adds the model with a name, if there is a method or a type for it. A model that is right for some calls only may be among them, because the methods with these calls need it.
    /// </summary>
    private static bool AddOther(string name, CodeModels models, LoadedCode code, CodeAssembly[] assemblies)
    {
        if (code.Find(name, assemblies) is { } method) models.AddWithCallees(method);
        // When it needs no condition any more, there is no such name, and the statement is about other code.
        else if (name.EndsWith(LeanNames.When, StringComparison.Ordinal) && code.Find(LeanNames.WithoutCondition(name), assemblies) is { } asking) return models.AddWithCondition(asking) == name;
        else if (code.FindRecord(name, assemblies) is { } fields) models.Add(fields);
        else return false;
        return true;
    }

    /// <summary>
    /// Looks at a claim as <see cref="Check(CodeClaim)"/> does, and then runs <see cref="CodeClaim.Otherwise"/> once, to find every method of the project that runs with it. So it also finds
    /// methods that the test reaches through reflection, or that .NET calls for it, as <c>CompareTo</c> while a list is sorted. It takes as long as the old test and a few seconds more, and is
    /// meant for the day on which a proof takes its place.
    /// </summary>
    /// <remarks>
    /// The test runs in a process of its own, without the test framework and without anything that other tests have left. Give it as a lambda that uses no variables, such as <c>static _ => OldTest()</c>, and
    /// let it also call what the framework calls before and after the test.
    /// </remarks>
    /// <returns><see cref="ClaimStatus.DoesNotReplace"/> with the methods that the theorem's models leave out, or what <see cref="Check(CodeClaim)"/> found.</returns>
    /// <exception cref="CodeProofException">The old test cannot be run in this way, it does something that cannot be seen, or it fails. Then the message has what it has thrown.</exception>
    /// <exception cref="IOException">The proof file could not be read.</exception>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresDynamicCode("The project's assemblies are loaded in another process.")]
    [RequiresUnreferencedCode("The project's assemblies are loaded in another process.")]
    public ClaimResult CheckByRunning(CodeClaim claim)
    {
        var found = new Found { IsRun = true };
        ClaimResult result = Check(claim, found);
        if (result.Status != ClaimStatus.Proved) return result;
        if (claim.Otherwise is null) throw new ArgumentException("The claim names no old test.", nameof(claim));
        try
        {
            using LoadedCode code = new();
            ProjectAssemblies project = ProjectOf(claim, found);
            IReadOnlyCollection<CodeUse> ran = WatchedTest.Run(claim.Otherwise, "It is run once to see which methods it needs.", project, code);
            IReadOnlyList<string> models;
            lock (_asking) models = _checked.Value.Proof!.Statement(claim.Theorem)!.Models;
            return Left(claim, ran, models, found, code) is { } left ? new ClaimResult(ClaimStatus.DoesNotReplace, left) : result;
        }
        catch (Exception problem) when (problem is CodeNotReadException or NotModeledException)
        {
            throw new CodeProofException(problem.Message, problem);
        }
    }

    /// <summary>What the old test calls and the theorem says nothing about, in a sentence, or null when there is no such thing.</summary>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private static string? LeftOut(CodeClaim claim, StatementAboutCode statement, Found found, LoadedCode code)
    {
        if (claim.Otherwise is null) return null;
        IReadOnlyCollection<CodeUse> uses;
        try
        {
            uses = code.UsedBy(claim.Otherwise, ProjectOf(claim, found), [.. claim.About.Select(m => code.MethodOf(m.Method)), .. found.Named, .. found.Stated], found.IsRun);
        }
        catch (Exception problem) when (problem is CodeNotReadException or NotModeledException)
        {
            return $"{NoReplacement(claim)}What the test calls cannot be seen: {problem.Message}{(found.IsRun ? "" : " " + ByRunning)}";
        }
        // Whatever the code leaves open, the run decides, and it says so when the test calls nothing.
        if (found.IsRun) return Left(claim, [.. uses.Where(static u => !u.IsUnread && !u.IsPerhaps)], statement.Named, found, code);
        string? left = Left(claim, uses, statement.Named, found, code);
        return uses.Any(static u => !u.IsUnread) ? left : $"{(left is null ? NoReplacement(claim) : left + "\n")}As far as its code shows, the test calls no method of the project. {ByRunning}";
    }

    private const string ByRunning = "CheckByRunning runs the test once and sees what it calls.";

    /// <param name="claim">What the old test is said to be replaced by.</param>
    /// <param name="uses">What it uses.</param>
    /// <param name="models">The models that the theorem speaks about.</param>
    /// <param name="found">What each model was made of.</param>
    /// <param name="code">The code of the project.</param>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    private static string? Left(CodeClaim claim, IReadOnlyCollection<CodeUse> uses, IReadOnlyList<string> models, Found found, LoadedCode code)
    {
        CodeUse[] proved = [.. models.Where(found.Modeled.ContainsKey).Select(m => found.Modeled[m])];
        ModelRecord[] structures = [.. found.Types.Where(t => models.Contains(t.Name))];
        HashSet<string> apart = [.. claim.Apart.Select(m => ReplacedTest.UseOf(code.MethodOf(m.Method)).Key)];
        HashSet<string> owners = [.. claim.ApartTypes.Select(ReplacedTest.OwnerOf)];
        // Two assemblies can have a method of the same name. So what is proved or set apart goes first, and only then the names decide.
        string[] left = [.. uses.Where(u => !proved.Any(u.Is) && !structures.Any(u.IsIn) && !apart.Contains(u.Key) && !owners.Contains(u.Owner) && !u.IsSaidByOthers(uses))
            .Select(static u => u.Text).Distinct().Order(StringComparer.Ordinal)];
        string unread = uses.Any(u => (u.IsUnread || u.IsPerhaps) && left.Contains(u.Text)) ? $"Of some of these the code alone does not say whether they run, or what runs there. {ByRunning}\n" : "";
        if (Array.Exists(left, static l => l.EndsWith(AroundATest.Around, StringComparison.Ordinal))) unread += $"{AroundATest.Advice}\n";
        return left.Length == 0 ? null : $"""
            {NoReplacement(claim)}The test uses this, and the theorem says nothing about it:
              {string.Join("\n  ", left)}
            {unread}Prove something about it too. What the test needs only to make its input or to compare results belongs in Apart or ApartTypes, where a reader sees it.
            """;
    }

    private static string NoReplacement(CodeClaim claim) => $"{claim.Theorem} is proved, but it does not replace the old test. ";

    [RequiresAssemblyFiles("The list of the project's assemblies is a file beside that of the test.")]
    private static ProjectAssemblies ProjectOf(CodeClaim claim, Found found)
        => new(claim.Otherwise!.Method.Module.Assembly, AssembliesOf(claim), found.Named.Select(static m => m.Assembly.Name));

    private static Assembly[] AssembliesOf(CodeClaim claim)
        => [.. claim.About.Select(static m => m.Method.Module.Assembly).Concat(claim.AboutTypes.Select(static t => t.Assembly)).Distinct()];

    private static IEnumerable<string> Names(CodeModels models)
        => models.Structures.Select(static s => s.Name).Concat(models.Definitions.Select(static d => d.Name));

    /// <summary>
    /// Whether two texts of a statement are the same. Where a line ends is up to the file of the test. In which order the definitions come behind the statement is up to the proof file, and another
    /// theorem in it can change that.
    /// </summary>
    internal static bool SameText(string a, string b) => Parts(a).SequenceEqual(Parts(b));

    /// <summary>The statement, and then its definitions in the order of the alphabet.</summary>
    private static IEnumerable<string> Parts(string text)
    {
        var parts = new List<StringBuilder> { new() };
        foreach (string word in text.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries))
        {
            if (word == "where") parts.Add(new());
            else parts[^1].Append(word).Append(' ');
        }
        return parts.Skip(1).Select(static p => p.ToString()).Order(StringComparer.Ordinal).Prepend(parts[0].ToString());
    }
}

/// <summary>What a test claims, and which theorem proves it.</summary>
public sealed class CodeClaim
{
    /// <summary>The name of the theorem in the proof file.</summary>
    public required string Theorem { get; init; }

    /// <summary>
    /// What the theorem states, as people have agreed to it. A test that fails because of this text prints the right one.
    /// Below the statement are the definitions that it uses, apart from Lean's own and the models.
    /// </summary>
    public required string States { get; init; }

    /// <summary>
    /// The fingerprint of the exact statement, since the text leaves out what a reader can see from the rest. It covers all
    /// definitions behind the statement. The code itself counts by the names of its methods.
    /// </summary>
    public required string Fingerprint { get; init; }

    /// <summary>The methods the claim is about, as in <c>[Pricing.Clamp]</c> or <c>[new Cart().Add]</c>. The theorem has to speak about each of them.</summary>
    public IReadOnlyList<Delegate> About { get; init; } = [];

    /// <summary>
    /// The same for methods that C# cannot name here, such as those of an internal class: <c>["System.Collections.HashHelpers.FastMod"]</c>. If there are several
    /// of that name, the message lists them, and the text goes on with the types of the parameters, the assembly, or both:
    /// <c>"Shop.Pricing.Clamp(int, int), Shop"</c>. A name that fits no method or several is an error, and the old test does not run in its place.
    /// </summary>
    public IReadOnlyList<string> AboutNames { get; init; } = [];

    /// <summary>
    /// Types the claim is about, as in <c>[typeof(Cart)]</c>: for constructors and properties, which <see cref="About"/> cannot name. The theorem has to speak about each type or
    /// something in it.
    /// </summary>
    public IReadOnlyList<Type> AboutTypes { get; init; } = [];

    /// <summary>
    /// Methods that <see cref="Otherwise"/> calls and the theorem does not speak about, because the old test uses them only to make its input or to look at a result.
    /// A fault in one of them is not noticed any more.
    /// </summary>
    public IReadOnlyList<Delegate> Apart { get; init; } = [];

    /// <summary>The same for everything in a type: for constructors, properties and fields, which <see cref="Apart"/> cannot name.</summary>
    public IReadOnlyList<Type> ApartTypes { get; init; } = [];

    /// <summary>
    /// What runs in place of the proof when the code has changed since, or is written in a way for which there is no model: the old test. It is
    /// given the reason, for its output. It does not run when the proof itself is wrong.
    /// Its compiled code is read each time: a claim that says nothing about a method of the project that it calls is not one that replaces it.
    /// </summary>
    public Action<string>? Otherwise { get; init; }
}

/// <summary>What was found about a claim.</summary>
public enum ClaimStatus
{
    /// <summary>The proof file, the theorem or its statement is not what the test asks for. The code may be right.</summary>
    NotProved = 0,

    /// <summary>The theorem holds, but it is about other code than the code that is loaded.</summary>
    CodeChanged = 1,

    /// <summary>The theorem is proved for the code that is loaded, but the old test also uses code that it says nothing about.</summary>
    DoesNotReplace = 2,

    /// <summary>The kernel has checked the theorem, it states what the claim says, and it is about the code that is loaded, with everything that the old test uses.</summary>
    Proved = 3,
}

/// <summary>The answer to one claim.</summary>
public sealed class ClaimResult
{
    internal ClaimResult(ClaimStatus status, string message)
    {
        Status = status;
        Message = message;
    }

    /// <summary>What was found.</summary>
    public ClaimStatus Status { get; }

    /// <summary>Why, in sentences for a person to read, with what to do next where that is known.</summary>
    public string Message { get; }

    /// <summary>
    /// How many of the two kernels of Diesis have accepted every proof in the file. It is 2, or 1 when the second one could not finish. If one of them rejects what the other
    /// accepts, nothing is proved. It is 0 when the file is not accepted.
    /// </summary>
    public int Kernels { get; private init; }

    internal ClaimResult By(int kernels) => new(Status, Message) { Kernels = kernels };
}

/// <summary>A claim about code is not proved.</summary>
public sealed class CodeProofException : Exception
{
    /// <summary>Creates the exception.</summary>
    public CodeProofException()
    {
    }

    /// <summary>Creates the exception with a message.</summary>
    public CodeProofException(string message) : base(message)
    {
    }

    /// <summary>Creates the exception with a message and what caused it.</summary>
    public CodeProofException(string message, Exception innerException) : base(message, innerException)
    {
    }
}
