// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text;
using System.Threading;
using Diesis.Cli.Compare;
using Diesis.Cli.Project;
using Diesis.Cli.Session;
using Diesis.Load.Compiled;

namespace Diesis.Cli.Server;

/// <summary>
/// What an agent can ask about a Lean project: is it proved, does this new proof hold, what does this say and rest on.
/// </summary>
/// <remarks>
/// The tools read the folder they were given, its packages and the Lean it was built with. They start no
/// program, write nothing but the record of <see cref="ProjectCheck"/>, and use no network. Each answer begins with
/// one word, and PASS is said of nothing but theorems with a complete proof.
/// </remarks>
/// <param name="keptLimit">How many seconds the second kernel may take for what is kept for <c>try</c> and <c>about</c>. Usually it is not asked, as an agent waits for each answer.</param>
internal sealed class ProjectTools(string folder, Func<string, string?> setting, int jobs, double keptLimit = 0)
{
    /// <summary>How many theorems an answer shows.</summary>
    private const int Shown = 8;

    private const string Usual = "lake env lean -o";

    public const string Instructions =
        "Checks Lean proofs with a kernel that is independent of Lean's. The first word of an answer is the verdict. " +
        "PASS means that every theorem named has a complete proof. REFUSED means that something is unproved (sorry, an axiom) or out of date, " +
        "REJECTED that a proof is wrong, DECLINED that there is no verdict. Build with Lean first: these tools read compiled modules and run nothing.";

    private readonly ProjectSession _session = new(jobs, keptLimit);

    public IReadOnlyList<ServerTool> All =>
    [
        new ServerTool("check",
            "Checks every theorem of the project after `lake build`. Says which is unproved, wrong or not compiled, with file and line. Use it when a proof is finished.",
            [new ToolArgument("module", "Only this module and those below it, such as MyProject.Basic, or a .lean file. The whole project if left out.", Required: false),
             new ToolArgument("second", "Has a second, slow kernel check the same, for at most this time: 10s, any other number of seconds, or all for no limit. Not asked if left out. Use it once, for a final answer.", Required: false)],
            Check),
        new ServerTool("try",
            $"Checks the theorems of one file that is not part of the project. What it imports is checked once and kept, so the next try is faster. Compile it first: `{Usual} Try.olean Try.lean`. Says what each theorem states and rests on.",
            [new ToolArgument("file", "The .lean file with its .olean beside it, or the .olean. Relative to the project folder.", Required: true)],
            Try),
        new ServerTool("about",
            "Says what a theorem or definition of the project, or of anything it imports, states and which axioms it rests on, and checks it. Use it before you rely on a lemma.",
            [new ToolArgument("name", "The full name, such as Nat.add_comm.", Required: true)],
            About),
    ];

    /// <summary>The base that is kept, for tests.</summary>
    internal ProjectSession Session => _session;

    // ---- the tools

    private ToolAnswer Check(IReadOnlyDictionary<string, string> arguments, CancellationToken cancelled) => Guarded((project, stop) =>
    {
        string[] modules = arguments.TryGetValue("module", out string? module) && module.Length > 0
            ? [module.EndsWith(".lean", StringComparison.Ordinal) ? Path.GetFullPath(module, project.Folder) : module]
            : [];
        // Without `second` what the project uses from outside is checked once and kept. With it everything is checked anew, as by the command.
        double limit = 0;
        ProjectSession? kept = _session;
        if (arguments.TryGetValue("second", out string? second) && second.Length > 0)
        {
            if (SecondOpinion.ParseLimit(second) is not { } asked) return NoAnswer($"'{second}' is no time for the second kernel.", "write a number of seconds such as 10s, or all");
            limit = asked;
            kept = null;
        }
        Answer answer = ProjectCheck.Run(project, new ProjectRequest(modules, jobs, null, TextWriter.Null) { Stop = stop, SecondLimit = limit, Kept = kept });
        ToolAnswer said = Say(answer);
        // PASS says how many kernels there were. Why it was only one is said here.
        return answer.ExitCode != CheckExport.ExitAccepted || answer.CheckedTwice ? said
            : said with { Text = said.Text + "  Second kernel: " + SafeText.Of(answer.SecondOpinion ?? "not asked, the argument 'second' does that.") + "\n" };
    }, cancelled);

    private ToolAnswer Try(IReadOnlyDictionary<string, string> arguments, CancellationToken cancelled) => Guarded((project, stop) =>
    {
        string asked = arguments["file"], path = Path.GetFullPath(asked, project.Folder);
        if (!LeanProject.IsBelow(path, project.Folder)) return NoAnswer($"{asked} is not in the folder {project.Folder}, and nothing outside of it is read.", "put the file into the project folder");
        string? source = null, compiled = path;
        switch (Path.GetExtension(path))
        {
            case ".lean":
                source = path;
                compiled = Path.ChangeExtension(path, ".olean");
                break;
            case ".olean":
                if (File.Exists(Path.ChangeExtension(path, ".lean"))) source = Path.ChangeExtension(path, ".lean");
                break;
            default:
                return NoAnswer($"{asked} is neither a .lean nor an .olean file.", $"write the theorem into a file such as Try.lean and run `{Usual} Try.olean Try.lean`");
        }
        string compile = $"run `{Usual} {ShownPath(project, compiled)} {ShownPath(project, source ?? Path.ChangeExtension(path, ".lean"))}`. If Lean reports an error, correct it first";
        if (source is not null && !File.Exists(source)) return NoAnswer($"There is no file {asked}.", null);
        if (!File.Exists(compiled)) return NoAnswer($"{ShownPath(project, source ?? compiled)} is not compiled: there is no {ShownPath(project, compiled)}.", compile);
        if (source is not null && File.GetLastWriteTimeUtc(source) > File.GetLastWriteTimeUtc(compiled))
            return Refused($"{ShownPath(project, source)} was changed after it was compiled.", [], compile);

        // A module of the project goes by its own name, and any other one by that of its file.
        string? home = project.OwnFolders.FirstOrDefault(own => LeanProject.IsBelow(compiled, own));
        using var library = new CompiledLibrary(home is null ? [Path.GetDirectoryName(compiled)!, .. project.AllFolders] : [.. project.AllFolders]) { ProjectLean = ProjectCheck.LeanOf(project) };
        CompiledModule module = library.Load(home is null
            ? Path.GetFileNameWithoutExtension(compiled)
            : Path.ChangeExtension(Path.GetRelativePath(home, compiled), null).Replace(Path.DirectorySeparatorChar, '.'));

        CompiledNotes places = CompiledNotes.Of(module, library.Names);
        var stated = new List<int>();
        var constants = new List<int>();
        for (int i = 0; i < module.ConstantCount; i++)
        {
            CompiledConstant constant = module.Constant(i, library.Names, out int name);
            if (constant.Safety != CompiledSafety.Safe) continue;
            constants.Add(name);
            if (constant.Kind == CompiledKind.Theorem && places.Ranges.ContainsKey(name)) stated.Add(name);
        }
        SessionAnswer answer = _session.Ask(library, m => m != module && IsOutside(project, m), constants, stop);
        string file = ShownPath(project, source ?? compiled);
        List<string> notes = OutOfDate(project, library);
        if (NotAccepted(answer, file) is { } failure) return failure;
        if (stated.Count == 0) return Refused($"There is no theorem in {file}. The kernel accepts its {ReportText.Count(constants.Count, "declaration")}.", [], null);

        var texts = new CompiledNameTexts(library.Names);
        List<(SessionConstant Theorem, int Line)> theorems =
            [.. stated.Select(name => (Theorem: answer.Named[texts.Of(name)], places.Ranges[name].Line)).OrderBy(static t => t.Theorem.IsProved).ThenBy(static t => t.Line)];
        int proved = theorems.Count(static t => t.Theorem.IsProved);
        var lines = theorems.Select(t => $"{file}:{t.Line}  {t.Theorem.Name} : {t.Theorem.Text}{(t.Theorem.IsProved ? "" : "  (rests on " + Foreign(t.Theorem) + ")")}").ToList();
        if (proved < theorems.Count)
        {
            return Refused($"{ReportText.Count(theorems.Count - proved, "theorem")} of {theorems.Count} in {file} {(theorems.Count - proved == 1 ? "is" : "are")} not proved.", [.. lines, .. notes],
                theorems[0].Theorem.Axioms.Any(static a => a.Name == "sorryAx")
                    ? "finish the first one and compile the file again"
                    : "prove the first one without that axiom (native_decide makes one of its own) and compile the file again");
        }
        string[] axioms = [.. theorems.SelectMany(static t => t.Theorem.Axioms).Select(static a => a.Name).Distinct().Order(StringComparer.Ordinal)];
        return new ToolAnswer(Text("PASS", $"{ReportText.Count(proved, "theorem")} in {file}: one kernel checked {(proved == 1 ? "it and all it rests on" : "them and all they rest on")}. {Lean(axioms)}", [.. lines, .. notes], null));
    }, cancelled);

    private ToolAnswer About(IReadOnlyDictionary<string, string> arguments, CancellationToken cancelled) => Guarded((project, stop) =>
    {
        string asked = arguments["name"].Trim();
        using var library = new CompiledLibrary([.. project.AllFolders]) { ProjectLean = ProjectCheck.LeanOf(project) };
        foreach (EditedModule edited in Edited(project))
        {
            if (edited.Own && edited.Source is not null) library.Load(edited.Name);
        }
        if (library.Modules.Count == 0) return NoAnswer("This project has no compiled modules.", "run `lake build`");

        // A private name is _private.MODULE.0.NAME in the kernel and NAME in the source. It is found by its end.
        var texts = new CompiledNameTexts(library.Names);
        if (!texts.TryFind(library, asked, out CompiledModule home, out int number, out int constant))
        {
            List<string> alike = [.. library.Modules.SelectMany(module => Enumerable.Range(0, module.ConstantCount).Select(i => texts.Of(library.Names.Of(module.ConstantName(i)))))
                .Where(text => ("." + text).EndsWith("." + asked, StringComparison.OrdinalIgnoreCase)).Distinct().Take(Shown)];
            return NoAnswer($"Neither the project nor what it imports declares {asked}.", alike.Count == 0 ? "look the name up in the source, with its namespace" : $"ask for one of {string.Join(", ", alike)}");
        }
        // One name can be written in several ways, with « and » or without.
        asked = texts.Of(constant);
        if (home.Constant(number, library.Names, out _).Safety != CompiledSafety.Safe)
            return NoAnswer($"{asked} is unsafe or partial code, which no kernel looks at.", null);

        SessionAnswer answer = _session.Ask(library, m => IsOutside(project, m), [constant], stop);
        if (NotAccepted(answer, asked) is { } failure) return failure;
        SessionConstant it = answer.Named[asked];
        var lines = new List<string> { $"{it.Name} : {it.Text}" };
        if (CompiledNotes.Of(home, library.Names).Ranges.TryGetValue(constant, out SourceRange place)) lines.Add($"stands in {home.Name}, line {place.Line}");
        lines.AddRange(OutOfDate(project, library));
        List<(string Place, string Text)> open = OpenBelow(project, library, texts, constant, it);
        lines.AddRange(open.Select(static o => $"{o.Place}  {o.Text}"));
        string kind = ReportText.KindText(it.Kind);
        string[] axioms = [.. it.Axioms.Select(static a => a.Name)];
        if (it.Kind == ConstantKind.Theorem)
        {
            return it.IsProved
                ? new ToolAnswer(Text("PASS", $"{asked} is proved: one kernel checked it and all it rests on. {Lean(axioms)}", lines, null))
                : Refused($"{asked} is not proved: it rests on {Foreign(it)}.", lines,
                    open.Count == 0 ? "use `check` to see where that comes in" : $"prove what is at {open[0].Place}{(open.Count == 1 ? "" : " first, which rests on none of the others")}");
        }
        string rests = it.Kind == ConstantKind.Axiom ? "It is assumed and not proved." : axioms.Length == 0 ? "It rests on no axioms." : $"It rests on {string.Join(", ", axioms)}.";
        return new ToolAnswer(Text("NO THEOREM", $"{asked} is {ReportText.Article(kind)}, and the kernel accepts it. {rests}", lines, null));
    }, cancelled);

    // Where the declarations of the project below a constant (and itself) bring in what is no proof: those that name
    // `sorry` or a foreign axiom themselves, and the axioms the project declares. What others rest on comes first.
    // This is read off the compiled modules and only says where to go on. The kernel has given the verdict.
    private static List<(string Place, string Text)> OpenBelow(LeanProject project, CompiledLibrary library, CompiledNameTexts texts, int constant, SessionConstant asked)
    {
        var open = new List<(string, string)>();
        HashSet<string> foreign = [.. asked.Axioms.Where(static a => !a.IsStandard).Select(static a => a.Name)];
        if (foreign.Count == 0) return open;
        var sources = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (EditedModule edited in Edited(project))
            if (edited.Source is not null) sources[edited.Compiled] = edited.Source;
        var notes = new Dictionary<CompiledModule, CompiledNotes>();
        var uses = new UsedConstants(library.Names);
        var said = new HashSet<int>();
        var met = new HashSet<int> { constant };
        var waiting = new Stack<(int Name, bool Below)>([(constant, false)]);
        while (waiting.TryPop(out (int Name, bool Below) next))
        {
            if (!library.TryFind(next.Name, out CompiledModule module, out int number) || !sources.TryGetValue(module.Path, out string? source)) continue;
            List<int> named = Named(module.Constant(number, library.Names, out _));
            if (!next.Below)
            {
                waiting.Push((next.Name, true));
                for (int i = named.Count - 1; i >= 0; i--)
                    if (met.Add(named[i])) waiting.Push((named[i], false));
                continue;
            }
            if (!notes.TryGetValue(module, out CompiledNotes? places)) notes.Add(module, places = CompiledNotes.Of(module, library.Names));
            // What Lean made for a declaration has no place of its own, and stands where that one does.
            int owner = next.Name;
            while (owner != CompiledNames.Anonymous && !places.Ranges.ContainsKey(owner)) owner = library.Names.Parts(owner).Prefix;
            if (owner == CompiledNames.Anonymous) continue;
            if (texts.Of(owner) == "sorryAx") continue;
            string? why = owner == next.Name && foreign.Contains(texts.Of(owner)) ? "is an axiom, assumed and not proved"
                : named.Select(texts.Of).FirstOrDefault(foreign.Contains) is not { } axiom ? null
                : axiom == "sorryAx" ? "uses `sorry`"
                : IsWritten(axiom) ? null : $"rests on the axiom {axiom}";
            if (why is not null && said.Add(owner))
                open.Add(($"{ShownPath(project, source)}:{places.Ranges[owner].Line}", $"{texts.Of(owner)} {why}"));
        }
        return open;

        List<int> Named(CompiledConstant c)
        {
            List<int> all = uses.In(c.Type);
            if (c.Kind is CompiledKind.Definition or CompiledKind.Opaque or CompiledKind.Theorem) all.AddRange(uses.In(c.Value));
            if (c.Kind == CompiledKind.Inductive) all.AddRange(c.Field(4).List().Select(library.Names.Of));
            return all;
        }

        // An axiom that stands in the source of the project is named itself.
        bool IsWritten(string axiom)
            => texts.TryFind(library, axiom, out CompiledModule module, out _, out int name) && sources.ContainsKey(module.Path)
                && CompiledNotes.Of(module, library.Names).Ranges.ContainsKey(name);
    }

    // ---- shared parts

    private ToolAnswer Guarded(Func<LeanProject, CheckCancellation, ToolAnswer> answer, CancellationToken cancelled)
    {
        var stop = new CheckCancellation();
        using CancellationTokenRegistration asked = cancelled.Register(() => stop.Request());
        try
        {
            // Read anew each time: the project can have another Lean or other packages by now.
            if (LeanProject.Find(folder, setting) is not { } project)
                return NoAnswer($"There is no Lean project (a folder with a lakefile) at {folder} or above.", "start the server in the project's folder, or as `diesis mcp FOLDER`");
            if (ProjectCheck.WrongLean(project) is { } wrong) return Say(wrong);
            return answer(project, stop);
        }
        catch (ProjectSession.BaseNotAcceptedException ex)
        {
            return NotAccepted(ex.Answer, "What the project imports")!;
        }
        catch (CompiledClashException ex)
        {
            return Refused(ex.Reason, [], "give one of the two declarations another name");
        }
        catch (CompiledFileException ex)
        {
            return Refused($"A compiled module cannot be used: {ex.Path}: {ex.Reason}.", [], "run `lake build`, and compile the file again");
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            return NoAnswer($"A file cannot be read: {ex.Message}", null);
        }
    }

    private static ToolAnswer Say(Answer answer)
        => new(answer.ToText(all: false), IsError: answer.ExitCode >= CheckExport.ExitUsage);

    private static ToolAnswer? NotAccepted(SessionAnswer answer, string what) => answer.Verdict switch
    {
        QuestionVerdict.Accepted => null,
        QuestionVerdict.Rejected => new ToolAnswer(Text("REJECTED", $"{what}: the kernel does not accept {answer.FailedDeclaration ?? "it"}: {answer.Reason}", [],
            "look at how it was made: a tactic, an option or a macro put it there without Lean's kernel, or one of the two kernels is wrong")),
        _ => new ToolAnswer(Text("DECLINED", $"{what}: no verdict{(answer.FailedDeclaration is { } at ? " on " + at : "")}: {answer.Reason}", [], null)),
    };

    private static ToolAnswer Refused(string summary, IReadOnlyList<string> lines, string? next) => new(Text("REFUSED", summary, lines, next));

    private static ToolAnswer NoAnswer(string summary, string? next) => new(Text("NO ANSWER", summary, [], next), IsError: true);

    private static string Text(string word, string summary, IReadOnlyList<string> lines, string? next)
    {
        var text = new StringBuilder();
        text.Append(word).Append("  ").Append(SafeText.Of(summary)).Append('\n');
        foreach (string line in lines.Take(Shown)) text.Append("  ").Append(SafeText.Of(line)).Append('\n');
        if (lines.Count > Shown) text.Append(CultureInfo.InvariantCulture, $"  and {lines.Count - Shown} more\n");
        if (next is not null) text.Append("Next: ").Append(SafeText.Of(next)).Append('\n');
        return text.ToString();
    }

    private static string Lean(string[] axioms) => axioms.Length == 0 ? "No axioms." : $"Only Lean's own axioms: {string.Join(", ", axioms)}.";

    private static string Foreign(SessionConstant constant)
        => string.Join(", ", constant.Axioms.Where(static a => !a.IsStandard).Select(static a => a.Name == "sorryAx" ? "sorry" : $"the axiom {a.Name}"));

    private static bool IsOutside(LeanProject project, CompiledModule module)
        => !project.EditedFolders.Any(edited => LeanProject.IsBelow(module.Path, edited.Compiled));

    private static IEnumerable<EditedModule> Edited(LeanProject project)
        => project.EditedFolders.SelectMany(edited => EditedModule.In(edited.Compiled, edited.Source, project.OwnFolders.Contains(edited.Compiled), path => ShownPath(project, path)));

    // The answer is about the compiled modules. If one that was used has another source by now, that is said.
    private static List<string> OutOfDate(LeanProject project, CompiledLibrary library)
    {
        var used = library.Modules.Select(static m => m.Path).ToHashSet(StringComparer.Ordinal);
        return [.. Edited(project).Where(e => used.Contains(e.Compiled) && e.Problem is not null).Select(static e => $"note: {e.Problem!.Text}; the answer is about the compiled module. `lake build` brings it up to date")];
    }

    private static string ShownPath(LeanProject project, string path)
        => LeanProject.IsBelow(path, project.Folder) ? Path.GetRelativePath(project.Folder, path).Replace('\\', '/') : path;
}
