// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Diesis.Cli.Compare;
using Diesis.Cli.Server;
using Diesis.Load;
using Diesis.Load.Compiled;

namespace Diesis.Cli.Project;

/// <summary>What was asked: which modules, and how to go about it.</summary>
/// <param name="Modules">Names of modules or paths of source files. All of the project when there are none.</param>
/// <param name="Report">Where the kernel's own report goes.</param>
internal sealed record ProjectRequest(IReadOnlyList<string> Modules, int Jobs, IResourceBudget? Budget, TextWriter Report)
{
    /// <summary>How many seconds of processor time the second kernel may take. Nothing when it is 0.</summary>
    public double SecondLimit { get; init; } = SecondOpinion.UsualLimit;

    /// <summary>A request to end the check without an answer, or null when nobody makes one.</summary>
    public CheckCancellation? Stop { get; init; }

    /// <summary>
    /// What was checked before and is kept, or null for a check of everything. It can only help to accept: what is not
    /// accepted on top of it is checked whole.
    /// </summary>
    public ProjectSession? Kept { get; init; }

    /// <summary>Where somebody who waits reads that the first kernel is done. Null when nobody does.</summary>
    public TextWriter? Waiting { get; init; }
}

/// <summary>
/// Checks the theorems of a built Lake project: finds them, makes sure that what was compiled is what the
/// source files say, and gives them with all they rest on to the kernel.
/// </summary>
/// <remarks>
/// <para>
/// The verdict on the declarations is the kernel's alone. Everything here can only keep an answer
/// from being PASS, or say more about it.
/// </para>
/// <para>
/// What a person takes a PASS for is that the theorems in the source files are proved. The kernel
/// sees compiled modules. So each way in which the two can differ is looked for, and named or refused.
/// </para>
/// </remarks>
internal sealed class ProjectCheck : IDisposable
{
    private readonly LeanProject _project;
    private readonly ProjectRequest _request;
    private readonly CompiledLibrary _library;
    private readonly UsedConstants _uses;
    private readonly List<EditedModule> _edited = [];
    private readonly List<string> _notes = [];

    // Names as text, made in a table of their own.
    private readonly NameTable _texts = new();
    private readonly Dictionary<int, NameId> _textOf = [];

    // The modules the answer is about, and where their declarations stand.
    private readonly List<OwnModule> _own = [];
    private readonly Dictionary<int, OwnDeclaration> _declared = [];
    private readonly HashSet<int> _clashing = [];

    private readonly List<CheckedTheorem> _theorems = [];
    private readonly List<Finding> _restOn = [];

    // How many other theorems of the project rest on what a finding is about.
    private readonly Dictionary<Finding, int> _restingOnIt = [];
    private bool _decidedByRunning;

    // What each declaration of the source means, to compare with the last run that passed.
    private readonly Dictionary<int, KeptDeclaration> _kept = [];
    private bool _checkedTwice;
    private string? _secondOpinion;
    private SinceLastAccepted? _since;
    private readonly List<EmptyTheorem> _sayNothing = [];

    private ProjectCheck(LeanProject project, ProjectRequest request)
    {
        _project = project;
        _request = request;
        _library = new CompiledLibrary([.. project.AllFolders]);
        _uses = new UsedConstants(_library.Names);
    }

    private sealed record OwnModule(EditedModule Edited, CompiledModule Compiled, CompiledNotes Notes);

    private readonly record struct OwnDeclaration(OwnModule Module, CompiledConstant Constant);

    public static Answer Run(LeanProject project, ProjectRequest request)
    {
        using var check = new ProjectCheck(project, request);
        try
        {
            return check.Run();
        }
        catch (CompiledClashException ex)
        {
            return check.Refuse("Two modules cannot be checked together.", [new Finding(FindingKind.NameClash, ex.Reason, ex.Declaration, check.SourceOf(ex.Other))],
                $"give one of them another name, or check one module at a time, as in `diesis {ex.One.Name}`");
        }
        catch (CompiledFileException ex)
        {
            return check.Refuse("A compiled module cannot be used.",
                [new Finding(FindingKind.CompiledFile, ex.Reason, File: check.Shown(ex.Path))],
                "remove that file and run `lake build`. If the project keeps its compiled files elsewhere, run `lake env diesis`");
        }
    }

    public void Dispose() => _library.Dispose();

    private Answer Run()
    {
        if (WrongLean(_project) is { } wrong) return wrong;
        _library.ProjectLean = LeanOf(_project);
        foreach ((string source, string compiled) in _project.EditedFolders)
            _edited.AddRange(EditedModule.In(compiled, source, _project.OwnFolders.Contains(compiled), Shown));
        if (!_edited.Exists(module => module.Own))
        {
            return new Answer
            {
                ExitCode = CheckExport.ExitNoInput,
                Summary = "This project has no compiled modules.",
                Findings = [new Finding(FindingKind.NotCompiled, "nothing was found where Lake puts them", File: Shown(Path.Combine(_project.Folder, ".lake", "build", "lib", "lean")))],
                Next = "run `lake build`, then this command again",
            };
        }

        if (Choose(out List<EditedModule> chosen) is { } notFound) return notFound;
        if (OutOfDate(chosen) is { Count: > 0 } early) return Refuse("What was compiled is not what the source files say.", early, "run `lake build`, then this command again");

        foreach (EditedModule module in chosen) _library.Load(module.Name);
        if (Against() is { Count: > 0 } old) return Refuse("What was compiled is not what the source files say.", old, "run `lake build`, then this command again");

        foreach (EditedModule module in chosen)
        {
            CompiledModule compiled = _library.Module(module.Name)!;
            _own.Add(new OwnModule(module, compiled, CompiledNotes.Of(compiled, _library.Names)));
        }
        List<int> roots = Declarations();
        if (Missing() is { Count: > 0 } missing)
            return Refuse("The source states theorems that Lean left out of the compiled module.", missing, "prove or remove them, run `lake build`, then this command again");
        return Check(roots);
    }

    // ---- which Lean

    /// <summary>The version and commit of the project's Lean, as the first file of its library says.</summary>
    internal static (string Version, string Commit) LeanOf(LeanProject project)
    {
        using CompiledFile first = CompiledFile.Open(Path.Combine(project.LeanFolder!, "lib", "lean", "Init.olean"), new OpenFiles());
        return (first.LeanVersion, first.LeanGitHash);
    }

    /// <summary>What to say when this is not the kernel for the project's Lean, or null when it is.</summary>
    public static Answer? WrongLean(LeanProject project)
    {
        if (project.LeanFolder is null)
        {
            return new Answer
            {
                ExitCode = CheckExport.ExitNoInput,
                Summary = project.Toolchain is { } wanted
                    ? $"The Lean this project asks for, {wanted}, was not found on this machine."
                    : "This project has no lean-toolchain file, so nothing says which Lean it was built with.",
                Next = project.Toolchain is null
                    ? "run `lake env diesis`, and Lake says which Lean it is"
                    : "run `lake build`, which fetches it. If Lean is installed in another way than with elan, run `lake env diesis`",
            };
        }

        (string version, string commit) = LeanOf(project);
        if (CompiledLibrary.IsForThisKernel(version, commit)) return null;
        if (CompiledLibrary.AskedFor is { } asked && asked != version)
        {
            return new Answer
            {
                ExitCode = CheckExport.ExitDeclined,
                LeanVersion = version,
                Summary = $"This project uses Lean {version}, and --lean asks for {asked}.",
                Next = "run `diesis` without --lean, and it goes by the project",
            };
        }
        bool known = Array.IndexOf(LeanTool.Versions, version) >= 0;
        return new Answer
        {
            ExitCode = CheckExport.ExitDeclined,
            LeanVersion = version,
            Summary = version == LeanProfile.Version
                ? $"This project uses a Lean {version} of its own ({commit}), and this is the kernel of the release ({LeanProfile.GitHash})."
                : $"This project uses Lean {version}, and this is the kernel of Lean {LeanProfile.Version}.",
            Next = version == LeanProfile.Version ? "use the release of Lean for this project" : known
                ? "run `dotnet tool update --global Diesis` once and then `diesis` here: it picks the kernel by the project"
                : $"there is no Diesis for Lean {version}; there is one for {string.Join(", ", LeanTool.Versions)}",
        };
    }

    // ---- which modules

    // What was asked for, or every module of the project that still has its source.
    private Answer? Choose(out List<EditedModule> chosen)
    {
        List<EditedModule> own = _edited.FindAll(module => module.Own);
        chosen = [];
        foreach (string asked in _request.Modules)
        {
            string? path = asked.EndsWith(".lean", StringComparison.Ordinal) ? Path.GetFullPath(asked) : null;
            List<EditedModule> found = own.FindAll(module => path is null
                ? module.Name == asked || module.Name.StartsWith(asked + ".", StringComparison.Ordinal)
                : module.Source == path);
            if (found.Count > 0)
            {
                foreach (EditedModule module in found)
                    if (!chosen.Contains(module)) chosen.Add(module);
                continue;
            }
            return new Answer
            {
                ExitCode = CheckExport.ExitNoInput,
                Summary = path is not null && !File.Exists(path) ? $"There is no file {asked}." : $"This project has no compiled module {asked}.",
                Next = $"name one of {ReportText.JoinNames([.. own.Take(8).Select(module => module.Name)], own.Count)}, or run `lake build {(path is null ? asked : Shown(path))}`",
            };
        }
        if (chosen.Count > 0) return null;

        chosen = own.FindAll(module => module.Source is not null || module.Problem is not null);
        List<string> gone = [.. own.Except(chosen).Select(module => module.Name)];
        if (gone.Count > 0) _notes.Add($"left out, because the source file is gone: {Several(gone)}");
        return null;
    }

    // ---- is what was compiled what the source says

    private List<Finding> OutOfDate(List<EditedModule> chosen)
    {
        var findings = new List<Finding>();
        foreach (EditedModule module in chosen)
        {
            if (module.Problem is { } problem) findings.Add(problem);
            else if (module.Source is null) findings.Add(new Finding(FindingKind.CompiledFile, $"the source file of {module.Name} is gone", File: Shown(module.Compiled)));
        }
        if (_request.Modules.Count == 0) findings.AddRange(NotCompiled(chosen));
        return findings;
    }

    // Source files without a compiled module. Below a library that was compiled they are refused: Lean may
    // have failed on them, or nothing imports them. Elsewhere, as for a script, they are named.
    private List<Finding> NotCompiled(List<EditedModule> chosen)
    {
        var compiled = new HashSet<string>(chosen.Select(module => module.Source!).Where(source => source is not null), StringComparer.Ordinal);
        var libraries = new HashSet<string>(StringComparer.Ordinal);
        foreach (EditedModule module in chosen)
            if (module.SourceRoot is { } root) libraries.Add(Path.Combine(root, module.Name.Split('.')[0]));
        var findings = new List<Finding>();
        var others = new List<string>();
        var folders = new Stack<string>([_project.Folder]);
        while (folders.TryPop(out string? folder))
        {
            foreach (string inner in Directory.EnumerateDirectories(folder).OrderDescending(StringComparer.Ordinal))
                // A link can lead back to a folder above.
                if (!Path.GetFileName(inner).StartsWith('.') && !LeanProject.IsPackage(inner) && new DirectoryInfo(inner).LinkTarget is null) folders.Push(inner);
            foreach (string file in Directory.EnumerateFiles(folder, "*.lean").Order(StringComparer.Ordinal))
            {
                if (compiled.Contains(file) || Path.GetFileName(file) == "lakefile.lean") continue;
                string bare = Path.ChangeExtension(file, null);
                if (libraries.Any(library => bare == library || LeanProject.IsBelow(bare, library)))
                    findings.Add(new Finding(FindingKind.NotCompiled, "was not compiled: Lean reported errors in it, or nothing imports it", File: Shown(file)));
                else others.Add(Shown(file));
            }
        }
        if (others.Count > 0) _notes.Add($"not compiled, so not looked at: {Several(others)}");
        return findings;
    }

    // Every loaded module that is edited here, not only those the answer is about: they rest on the others.
    private List<Finding> Against()
    {
        var findings = new List<Finding>();
        var byPath = _edited.ToDictionary(module => module.Compiled, StringComparer.Ordinal);
        foreach (CompiledModule module in _library.Modules)
        {
            if (!byPath.TryGetValue(module.Path, out EditedModule? edited)) continue;
            if (edited.Source is null) findings.Add(new Finding(FindingKind.CompiledFile, $"{edited.Name} is still imported, and its source file is gone", File: Shown(edited.Compiled)));
            else if (edited.CompareWith(module, HashOf, Shown) is { } finding) findings.Add(finding);
        }
        return findings;
    }

    // Lake keeps a record for the modules of the packages as well. There is none for Lean's own.
    private List<Finding> NotAsBuilt(IEnumerable<CompiledModule> modules)
    {
        var findings = new List<Finding>();
        var edited = new HashSet<string>(_edited.Select(module => module.Compiled), StringComparer.Ordinal);
        foreach (CompiledModule module in modules)
        {
            string path = Path.ChangeExtension(module.Path, ".trace");
            if (edited.Contains(module.Path) || !File.Exists(path)) continue;
            try
            {
                if (!BuildRecord.Read(path).IsAbout(module)) findings.Add(new Finding(FindingKind.CompiledFile, $"{module.Name} is not the one Lake's record is about", File: Shown(module.Path)));
            }
            catch (InvalidDataException ex)
            {
                findings.Add(new Finding(FindingKind.CompiledFile, $"Lake's record of {module.Name} cannot be read: {ex.Message}", File: Shown(path)));
            }
        }
        return findings;
    }

    // The hash that Lake gives to the files of a module that another one can import, under the name it has for them.
    private ulong? HashOf(string module, string files)
    {
        if (_library.Module(module) is not { } compiled) return null;
        ulong hash = LeanHash.Mix(LeanHash.Nil, compiled.Files[0].ContentHash());
        bool parts = compiled.Files.Count > 1;
        switch (files)
        {
            case "importArts":
                return hash;
            case "importAllArts" when parts:
                hash = LeanHash.Mix(LeanHash.Mix(hash, compiled.Files[1].ContentHash()), compiled.Files[2].ContentHash());
                return LeanHash.Mix(LeanHash.Mix(hash, Code(".ir.sig")), Code(".ir"));
            case "importArts (meta)" when parts:
                return LeanHash.Mix(LeanHash.Mix(hash, Code(".ir.sig")), Code(".ir"));
            case "importArts (leanir)" when parts:
                return LeanHash.Mix(hash, Code(".ir.sig"));
            case "importAllArts" or "importArts (meta)" or "importArts (leanir)":
                return hash;
            default:
                throw new CompiledFileException(compiled.Path, $"Lake's record of a module that imports it speaks of its '{files}', which this Diesis does not know");
        }

        // Compiled code is not looked at here, but it is part of the hash.
        ulong Code(string ending) => LeanHash.OfFile(Path.ChangeExtension(compiled.Path, null) + ending);
    }

    // ---- what is declared

    // The numbers of the names of everything the modules declare, except what the kernel must not be given.
    private List<int> Declarations()
    {
        CompiledNames names = _library.Names;
        var roots = new List<int>();
        var unsafeOnes = new List<string>();
        var recursive = new List<int>();
        int unsafeRecursion = names.Of("_unsafe_rec");
        string recursion = names.Parts(unsafeRecursion).Text!;
        foreach (OwnModule module in _own)
        {
            for (int i = 0; i < module.Compiled.ConstantCount; i++)
            {
                CompiledConstant constant = module.Compiled.Constant(i, names, out int name);
                _declared.TryAdd(name, new OwnDeclaration(module, constant));
                if (constant.Safety == CompiledSafety.Safe)
                {
                    if (constant.Kind == CompiledKind.Theorem || !IsClash(name)) roots.Add(name);
                }
                else if (names.Parts(name) is (var of, { } last, _) && last == recursion) recursive.Add(of);
                else if (module.Notes.Ranges.ContainsKey(name)) unsafeOnes.Add(Text(name));
            }
        }
        if (_clashing.Count > 0) _notes.Add($"declared in two modules with two meanings, so not looked at: {Several(_clashing.Select(Text))}");
        if (unsafeOnes.Count > 0) _notes.Add($"unsafe, so the kernel does not look at it: {Several(unsafeOnes)}");
        // Lean makes unsafe code for every recursive definition. Of a partial one the kernel has the type alone.
        List<string> partialOnes = [.. recursive.Where(name => _declared.TryGetValue(name, out OwnDeclaration declaration) && declaration.Constant.Kind == CompiledKind.Opaque).Select(Text)];
        if (partialOnes.Count > 0) _notes.Add($"partial, so theorems know its type and nothing of what it computes: {Several(partialOnes)}");
        List<string> replaced = [.. _own.SelectMany(module => module.Notes.ReplacedBy).Where(pair => _declared.ContainsKey(pair.Key) && !IsLeansOwn(pair.Key, pair.Value)).Select(pair => $"{Text(pair.Key)} (runs {Text(pair.Value)})")];
        replaced.AddRange(_own.SelectMany(module => module.Notes.External).Where(_declared.ContainsKey).Select(name => $"{Text(name)} (runs code outside of Lean)"));
        if (replaced.Count > 0) _notes.Add($"theorems speak of the definition, and other code runs: {Several(replaced)}");
        return roots;

        // Two programs in one project each have a `main`. That matters only when a theorem speaks of
        // it, and then the search for what the theorem rests on refuses it.
        bool IsClash(int name)
        {
            try
            {
                _library.TryFind(name, out _, out _);
                return false;
            }
            catch (CompiledClashException)
            {
                _clashing.Add(name);
                return true;
            }
        }

        // Lean gives every inductive type a T.ctorIdx, and code for it.
        bool IsLeansOwn(int definition, int code)
        {
            (int of, string? made, _) = names.Parts(code);
            return of == definition && made == "_impl" && names.Parts(definition).Text == "ctorIdx";
        }
    }

    // Theorems in the text that no declaration of the compiled module stands for.
    private List<Finding> Missing()
    {
        var findings = new List<Finding>();
        int examples = 0;
        foreach (OwnModule module in _own)
        {
            List<StatedTheorem> stated = SourceScan.Theorems(module.Edited.Text, out int here);
            examples += here;
            if (stated.Count == 0) continue;
            // Lean can keep the place of a declaration it then failed on.
            var there = new List<(SourceRange Range, string Name)>();
            foreach ((int name, SourceRange range) in module.Notes.Ranges)
                if (_declared.TryGetValue(name, out OwnDeclaration declaration) && declaration.Module == module) there.Add((range, Text(name)));
            foreach (StatedTheorem theorem in stated)
            {
                string name = theorem.Name.StartsWith("_root_.", StringComparison.Ordinal) ? theorem.Name[7..] : theorem.Name;
                if (there.Exists(one => one.Range.Covers(theorem.Line, theorem.Column) && EndsWith(one.Name, name))) continue;
                if (!theorem.IsCertain)
                {
                    _notes.Add($"no lemma {name} was compiled at {Shown(module.Edited.Source!)}:{theorem.Line}, if that line is meant to state one");
                    continue;
                }
                findings.Add(new Finding(FindingKind.TheoremMissing, $"theorem {name} is in the text and not in the compiled module, so Lean did not accept it",
                    name, Shown(module.Edited.Source!), theorem.Line));
            }
        }
        if (examples > 0) _notes.Add($"{ReportText.Count(examples, "example")} in the text; Lean stores none, so the kernel cannot check them");
        return findings;

        static bool EndsWith(string whole, string end)
            => whole.EndsWith(end, StringComparison.Ordinal) && (whole.Length == end.Length || whole[^(end.Length + 1)] == '.');
    }

    // ---- the kernel

    private Answer Check(List<int> roots)
    {
        if (_request.Kept is { } kept)
        {
            int notes = _notes.Count;
            if (kept.Accepts(_library, module => !_project.EditedFolders.Any(edited => LeanProject.IsBelow(module.Path, edited.Compiled)), roots, _request.Stop, sources => NotAsBuilt(sources).Count == 0, Inspect) is { } on)
                return Accepted(on.Declarations, $"{ReportText.Count(on.Declarations, "declaration")} on top of {ReportText.Count(on.Kept, "constant")} that it checked once and kept");
            ForgetInspection(notes);
        }
        var export = new ExportInMemory();
        CompiledExport taken = CompiledExport.Write(_library, roots, export);
        int written = taken.Declarations;
        if (NotAsBuilt(taken.Sources) is { Count: > 0 } damaged)
            return Refuse("A compiled module of a package is not as it was built.", damaged, "remove that file and run `lake build`");
        var host = new ProjectHost(export, _request.Report, (file, checker) => Inspect(CheckedDeclarations.OfWhole(file, checker)), _request.SecondLimit, _request.Stop, _request.Waiting);
        int exit = CheckExport.RunFor(host, "the compiled modules", _request.Jobs, _request.Budget);
        (_checkedTwice, _secondOpinion) = (host.CheckedTwice, host.SecondOpinion);
        if (exit is CheckExport.ExitRejected or CheckExport.ExitDeclined) return NotAccepted(exit, host, written);
        if (exit != CheckExport.ExitAccepted || !host.WasAccepted) throw new InvalidOperationException($"The check of the project ended with status {exit}.");
        return Accepted(written, ReportText.Count(written, "declaration"));
    }

    // Everything was accepted. Is it a PASS?
    private Answer Accepted(int written, string checkedOnes)
    {
        if (_restOn.Count > 0)
        {
            string next = _restOn[0].Kind == FindingKind.Sorry ? $"finish the proof {Place(_restOn[0])}, run `lake build`, then this command again"
                : _decidedByRunning ? "prove it without `native_decide`, for example with `decide` or `simp`, run `lake build`, then this command again"
                : "prove it as a theorem or do without it, run `lake build`, then this command again";
            if (_restOn.Count > Answer.ShownFindings)
                next += (_restingOnIt[_restOn[0]] > 0 ? ". No other has more theorems resting on it" : "") + ". To see only what one goal needs, ask about its module alone";
            return Refuse("The kernel accepts every step, but not everything is proved.", _restOn, next, written);
        }
        if (_theorems.Count == 0)
            return Refuse($"The kernel accepts {ReportText.Count(written, "declaration")}, and there is no theorem among those of {Where()}.", [], null, written);

        KeepForNextRun();
        string[] axioms = [.. _theorems.SelectMany(theorem => theorem.Axioms).Distinct(StringComparer.Ordinal).Order(StringComparer.Ordinal)];
        return new Answer
        {
            ExitCode = CheckExport.ExitAccepted,
            Summary = $"{ReportText.Count(_theorems.Count, "theorem")} in {Where()}: {(_checkedTwice ? "two kernels" : "one kernel")} checked {(_theorems.Count == 1 ? "it and all it rests on" : "them and all they rest on")}, {checkedOnes}. " +
                      (axioms.Length == 0 ? "No axioms." : $"Only Lean's own axioms: {string.Join(", ", axioms)}.") +
                      (_sayNothing.Count == 0 ? "" : $" But {_sayNothing.Count} of them {(_sayNothing.Count == 1 ? "says" : "say")} nothing."),
            SayNothing = _sayNothing,
            Next = _sayNothing.Count == 0 ? null : $"look at the hypotheses of {_sayNothing[0].Name}: change them so that they can hold together, or do without the theorem",
            Since = _since,
            CheckedTwice = _checkedTwice,
            SecondOpinion = _secondOpinion,
            Notes = _notes,
            LeanVersion = _library.LeanVersion,
            Modules = ModuleNames(),
            Theorems = _theorems,
            Declarations = written,
        };
    }

    private Answer NotAccepted(int exit, ProjectHost host, int written)
    {
        bool rejected = exit == CheckExport.ExitRejected;
        FindingKind kind = rejected ? FindingKind.Rejected : FindingKind.Declined;
        var places = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (int name in _declared.Keys) places.TryAdd(LeanName.Format(_texts, TextId(name)), name);
        var findings = new List<Finding>();
        // What the first kernel said about single declarations is part of the contradiction, and no finding of its own.
        IEnumerable<(string, string)> problems = host.Contradiction is { } contradiction ? contradiction.Declaration is { } named ? [(named, contradiction.Reason)] : [] : host.Problems;
        foreach ((string declaration, string reason) in problems)
            findings.Add(places.TryGetValue(declaration, out int name) ? At(kind, name, $"{Text(name)}: {reason}") : new Finding(kind, $"{declaration}, which the project uses: {reason}", declaration));
        if (findings.Count == 0) findings.Add(new Finding(kind, host.Contradiction?.Reason ?? host.ReaderProblem ?? "the check ended without a reason"));
        return new Answer
        {
            ExitCode = exit,
            Summary = rejected
                ? "The kernel does not accept a declaration that Lean stored."
                : host.Contradiction is not null ? "The two kernels of Diesis do not agree, so there is no verdict."
                : "The kernel could not finish, so there is no verdict.",
            Findings = findings,
            Next = rejected ? "look at how the first one was made: a tactic, an option or a macro put it there without Lean's kernel, or one of the two kernels is wrong"
                : host.Contradiction is not null ? "one of them has a fault: please report it with the project at https://github.com/michaelreaton/Diesis/issues" : null,
            CheckedTwice = _checkedTwice,
            SecondOpinion = _secondOpinion,
            Notes = _notes,
            LeanVersion = _library.LeanVersion,
            Modules = ModuleNames(),
            Declarations = written,
        };
    }

    /// <summary>For the tests: runs at the end of each inspection, and may fail as that can.</summary>
    internal static Action? InspectedForTesting { get; set; }

    // An inspection on what is kept can run out of memory or of room for terms when it has written down a part of
    // what it found. The whole is then checked and inspected from the start, and nothing may be there twice.
    private void ForgetInspection(int notes)
    {
        _theorems.Clear();
        _restOn.Clear();
        _restingOnIt.Clear();
        _kept.Clear();
        _sayNothing.Clear();
        _notes.RemoveRange(notes, _notes.Count - notes);
        _decidedByRunning = false;
        _since = null;
    }

    // The kernel accepted everything. Which axioms do the theorems rest on, and who brought them in?
    private void Inspect(CheckedDeclarations accepted)
    {
        (ExportFile file, TypeChecker checker) = (accepted.File, accepted.Checker);
        var ids = new Dictionary<int, NameId>();
        var standard = new Dictionary<NameId, bool>();
        var restingOn = new Dictionary<NameId, List<string>>();
        foreach ((int name, OwnDeclaration declaration) in _declared)
        {
            if (declaration.Constant.Safety != CompiledSafety.Safe) continue;
            NameId id = Id(name);
            if (_clashing.Contains(name)) continue;
            if (checker.Environment.Find(id) is not { } known || (known.Kind == ConstantKind.Theorem) != (declaration.Constant.Kind == CompiledKind.Theorem))
                throw new InvalidOperationException($"The kernel accepted the file and does not know {Text(name)}.");
            bool stated = IsStated(name, declaration);
            if (declaration.Module.Notes.Ranges.ContainsKey(name) && (stated ? accepted.MeaningOf(id) : accepted.MeaningOfDeclaration(id)) is { } meaning)
                _kept[name] = new KeptDeclaration(LeanName.Format(_texts, TextId(name)), declaration.Module.Edited.Name, stated, meaning.ToString());
            var axioms = new List<string>();
            foreach (NameId axiom in accepted.AxiomsOf(id))
            {
                string text = LeanName.Format(file.Names, axiom);
                axioms.Add(text);
                if (!standard.TryGetValue(axiom, out bool isStandard))
                    standard[axiom] = isStandard = StandardAxioms.IsStandard(text) && accepted.StatementOf(axiom) == StandardAxioms.Statement(text);
                if (isStandard) continue;
                if (!restingOn.TryGetValue(axiom, out List<string>? theorems)) restingOn[axiom] = theorems = [];
                if (stated) theorems.Add(Text(name));
            }
            if (!stated) continue;
            axioms.Sort(StringComparer.Ordinal);
            _theorems.Add(new CheckedTheorem(Text(name), Shown(declaration.Module.Edited.Source!), declaration.Module.Notes.Ranges[name].Line, axioms));
        }
        _theorems.Sort((x, y) => string.CompareOrdinal(x.File, y.File) is not 0 and var byFile ? byFile : x.Line.CompareTo(y.Line));
        foreach ((NameId axiom, List<string> theorems) in restingOn) Explain(axiom, theorems);
        SortByUse(_restOn, _restingOnIt);
        _since = SinceLastAccepted();
        FindEmpty();
        InspectedForTesting?.Invoke();

        // Last, because it puts new questions to the kernel, each as a theorem of its own.
        void FindEmpty()
        {
            var search = new HypothesisCheck(file, checker);
            var texts = file.Declarations.OfType<ExportedTheorem>().ToDictionary(theorem => theorem.Name);
            foreach ((int name, KeptDeclaration kept) in _kept.OrderBy(pair => pair.Value.Module, StringComparer.Ordinal).ThenBy(pair => _declared[pair.Key].Module.Notes.Ranges[pair.Key].Line))
            {
                // A proof of False by `sorry` or by an axiom of the project says nothing about the hypotheses.
                if (!kept.IsTheorem || !texts.TryGetValue(Id(name), out ExportedTheorem? theorem) || !accepted.AxiomsOf(theorem.Name).All(axiom => standard[axiom])) continue;
                if (search.ContradictionIn(theorem) is { } hypotheses)
                    _sayNothing.Add(new EmptyTheorem(Text(name), Shown(_declared[name].Module.Edited.Source!), _declared[name].Module.Notes.Ranges[name].Line, [.. HypothesisNames(name, hypotheses)]));
            }
        }

        NameId Id(int name)
        {
            if (name == CompiledNames.Anonymous) return NameId.Anonymous;
            if (ids.TryGetValue(name, out NameId id)) return id;
            (int prefix, string? text, ulong number) = _library.Names.Parts(name);
            return ids[name] = text is null ? file.Names.Num(Id(prefix), checked((long)number)) : file.Names.Str(Id(prefix), text);
        }

        void Explain(NameId axiom, List<string> theorems)
        {
            string text = LeanName.Format(file.Names, axiom);
            string resting = theorems.Count == 0 ? "" : $"; {(theorems.Count == 1 ? "this theorem rests" : $"{theorems.Count} theorems rest")} on it: {Several(theorems)}";
            int number = _declared.Keys.FirstOrDefault(name => Id(name) == axiom, -1);
            bool unfinished = text == "sorryAx";
            bool byRunning = !unfinished && (text.Contains("native_decide", StringComparison.Ordinal) || text is "Lean.ofReduceBool" or "Lean.ofReduceNat" or "Lean.trustCompiler");
            if (!unfinished && !byRunning && number >= 0 && _declared[number].Module.Notes.Ranges.ContainsKey(number))
            {
                string borrowed = StandardAxioms.IsStandard(text) ? ", and not the one Lean has under this name" : "";
                if (theorems.Count > 0) Add(At(FindingKind.Axiom, number, $"{Text(number)} is an axiom, assumed and not proved{borrowed}{resting}"), theorems.Count);
                else _notes.Add($"{Text(number)} is an axiom, and no theorem rests on it");
                return;
            }
            _decidedByRunning |= byRunning;
            string says = unfinished ? "is not finished: it uses `sorry`"
                : byRunning ? "is decided by running compiled code, which no kernel checks"
                : $"rests on the axiom {text}, which is none of Lean's three";
            Dictionary<int, List<int>> users = Users(axiom, out List<int> causes);
            foreach (int cause in causes)
            {
                int owner = Owner(cause);
                string name = Text(owner);
                List<string> others = [.. RestingOn(cause, users).Where(theorem => theorem != name)];
                string more = others.Count == 0 ? "" : $"; {(others.Count == 1 ? "one more theorem rests" : $"{others.Count} more theorems rest")} on it: {Several(others)}";
                Finding finding = _declared.ContainsKey(owner)
                    ? At(unfinished ? FindingKind.Sorry : FindingKind.Axiom, owner, $"{name} {says}{more}")
                    : new Finding(unfinished ? FindingKind.Sorry : FindingKind.Axiom, $"{name}{ModuleOf(owner)} {says}{more}", name);
                if (!_restOn.Exists(known => known.Declaration == finding.Declaration && known.Kind == finding.Kind)) Add(finding, others.Count);
            }
        }

        void Add(Finding finding, int resting)
        {
            _restOn.Add(finding);
            _restingOnIt[finding] = resting;
        }

        // Who uses whom among all that rests on the axiom, followed from the declarations of the project,
        // and the declarations that name the axiom themselves.
        Dictionary<int, List<int>> Users(NameId axiom, out List<int> causes)
        {
            var users = new Dictionary<int, List<int>>();
            causes = [];
            var waiting = new Queue<int>();
            foreach ((int name, OwnDeclaration declaration) in _declared)
                if (declaration.Constant.Safety == CompiledSafety.Safe && !_clashing.Contains(name) && RestsOn(name, axiom) && users.TryAdd(name, [])) waiting.Enqueue(name);
            while (waiting.TryDequeue(out int name))
            {
                foreach (int one in UsedBy(name, withProof: true))
                {
                    if (Id(one) == axiom) causes.Add(name);
                    else if (RestsOn(one, axiom))
                    {
                        if (users.TryAdd(one, [])) waiting.Enqueue(one);
                        users[one].Add(name);
                    }
                }
            }
            return users;
        }

        bool RestsOn(int name, NameId axiom) => Id(name) != axiom && accepted.AxiomsOf(Id(name)).Contains(axiom);

        List<string> RestingOn(int cause, Dictionary<int, List<int>> users)
        {
            var seen = new HashSet<int> { cause };
            var waiting = new Queue<int>([cause]);
            var theorems = new List<int>();
            while (waiting.TryDequeue(out int name))
            {
                if (_declared.TryGetValue(name, out OwnDeclaration declaration) && IsStated(name, declaration)) theorems.Add(name);
                foreach (int user in users[name])
                    if (seen.Add(user)) waiting.Enqueue(user);
            }
            return [.. theorems.Select(Text)];
        }
    }

    /// <summary>
    /// What most theorems wait for comes first, so that it is among the findings shown and is the next to be done.
    /// Those that are alike in this stay in the order of the files.
    /// </summary>
    internal static void SortByUse(List<Finding> findings, IReadOnlyDictionary<Finding, int> resting)
        => findings.Sort((x, y) => resting[y].CompareTo(resting[x]) is not 0 and var byUse ? byUse
            : string.CompareOrdinal(x.File, y.File) is not 0 and var byFile ? byFile : x.Line.CompareTo(y.Line));

    // The constants a declaration names: in its type, in its value and, for an inductive type, its constructors.
    private HashSet<int> UsedBy(int name, bool withProof)
    {
        if (!_library.TryFind(name, out CompiledModule module, out int number)) return [];
        var constant = new CompiledConstant(module.Constant(number));
        var used = new HashSet<int>(_uses.In(constant.Type));
        if (constant.Kind is CompiledKind.Definition or CompiledKind.Opaque || (withProof && constant.Kind == CompiledKind.Theorem)) used.UnionWith(_uses.In(constant.Value));
        if (constant.Kind == CompiledKind.Inductive) used.UnionWith(constant.Field(4).List().Select(_library.Names.Of));
        return used;
    }

    // The names a theorem's text gives to the hypotheses at some places. Lean marks those it made up itself.
    private List<string> HypothesisNames(int theorem, IReadOnlyList<int> places)
    {
        var names = new List<string>();
        CompiledValue type = CompiledTerm.Bare(_declared[theorem].Constant.Type, out int kind);
        for (int place = 0; kind == CompiledTerm.ForAll; place++, type = CompiledTerm.Bare(type.Pointer(2), out kind))
        {
            if (!places.Contains(place)) continue;
            string name = LeanName.Format(_texts, TextId(_library.Names.Of(type.Pointer(0))));
            if (name.Length > 0 && !name.Contains("_@", StringComparison.Ordinal) && !name.Contains('✝') && !name.StartsWith("inst", StringComparison.Ordinal)) names.Add(name);
        }
        return names;
    }

    // ---- since the last run that passed

    private SinceLastAccepted? SinceLastAccepted()
    {
        if (LastAccepted.Read(_project.Folder) is not { } last) return null;
        Dictionary<string, KeptDeclaration> before = new(StringComparer.Ordinal);
        foreach (KeptDeclaration one in last.Declarations) before[one.Name] = one;
        // With another Lean its own library is another one, and nearly every statement would count as changed.
        bool sameLean = last.LeanVersion == _library.LeanVersion;
        var changed = new HashSet<int>();
        var added = new List<int>();
        foreach ((int name, KeptDeclaration now) in _kept)
        {
            if (!before.TryGetValue(now.Name, out KeptDeclaration? then) || then.IsTheorem != now.IsTheorem) added.Add(name);
            else if (sameLean && then.Meaning != now.Meaning) changed.Add(name);
        }
        List<int> restated = InOrder(changed.Where(name => _kept[name].IsTheorem));
        var gone = new List<string>();
        if (_request.Modules.Count == 0)
        {
            var now = new HashSet<string>(_kept.Values.Where(one => one.IsTheorem).Select(one => one.Name), StringComparer.Ordinal);
            gone.AddRange(last.Declarations.Where(one => one.IsTheorem && !now.Contains(one.Name)).Select(one => AsInSource(one.Name)));
        }
        return new SinceLastAccepted(last.When, [.. InOrder(added.Where(name => _kept[name].IsTheorem)).Select(Text)], [.. restated.Select(Text)], [.. InOrder(Causes(restated, changed)).Select(Text)], gone);

        List<int> InOrder(IEnumerable<int> names)
            => [.. names.OrderBy(name => _declared[name].Module.Edited.Name, StringComparer.Ordinal).ThenBy(name => _declared[name].Module.Notes.Ranges[name].Line)];
    }

    // The changed definitions that changed statements lead to, as far as they do not only use another one.
    private HashSet<int> Causes(List<int> restated, HashSet<int> changed)
    {
        var causes = new HashSet<int>();
        var seen = new HashSet<int>(restated);
        var waiting = new Queue<int>(restated);
        while (waiting.TryDequeue(out int name))
        {
            bool leadsOn = false;
            var parts = new HashSet<int> { name };
            var open = new Stack<int>([name]);
            while (open.TryPop(out int part))
            {
                foreach (int used in UsedBy(part, withProof: false))
                {
                    int owner = Owner(used);
                    if (owner == name)
                    {
                        if (parts.Add(used)) open.Push(used);
                    }
                    else if (changed.Contains(owner))
                    {
                        leadsOn = true;
                        if (seen.Add(owner)) waiting.Enqueue(owner);
                    }
                }
            }
            if (!leadsOn && !_kept[name].IsTheorem) causes.Add(name);
        }
        return causes;
    }

    private void KeepForNextRun()
    {
        var kept = new List<KeptDeclaration>(_kept.Values);
        if (_request.Modules.Count > 0 && LastAccepted.Read(_project.Folder) is { } last && last.LeanVersion == _library.LeanVersion)
        {
            var asked = new HashSet<string>(ModuleNames(), StringComparer.Ordinal);
            var now = new HashSet<string>(kept.Select(one => one.Name), StringComparer.Ordinal);
            kept.AddRange(last.Declarations.Where(one => !asked.Contains(one.Module) && !now.Contains(one.Name)));
        }
        kept.Sort((x, y) => string.CompareOrdinal(x.Name, y.Name));
        new LastAccepted { When = DateTime.UtcNow, LeanVersion = _library.LeanVersion, Declarations = kept }.Write(_project.Folder);
    }

    // Whether it is a theorem that stands in the source, and none that Lean made on the way.
    private static bool IsStated(int name, OwnDeclaration declaration)
        => declaration.Constant.Kind == CompiledKind.Theorem && declaration.Module.Notes.Ranges.ContainsKey(name);

    // ---- names and places

    // What Lean makes for a declaration has the declaration's name and more. A person knows only the declaration.
    private int Owner(int name)
    {
        for (int at = name; at != CompiledNames.Anonymous; at = _library.Names.Parts(at).Prefix)
            if (_declared.TryGetValue(at, out OwnDeclaration declaration) && declaration.Module.Notes.Ranges.ContainsKey(at)) return at;
        return name;
    }

    private Finding At(FindingKind kind, int name, string text)
    {
        int owner = Owner(name);
        if (!_declared.TryGetValue(owner, out OwnDeclaration declaration)) return new Finding(kind, text, Text(name));
        int line = declaration.Module.Notes.Ranges.TryGetValue(owner, out SourceRange range) ? range.Line : 0;
        return new Finding(kind, text, Text(name), Shown(declaration.Module.Edited.Source!), line);
    }

    private string ModuleOf(int name) => _library.TryFind(name, out CompiledModule module, out _) ? $" in {module.Name}" : "";

    private static string Place(Finding finding) => finding.File is null ? $"of {finding.Declaration}" : $"at {finding.File}:{finding.Line}";

    private NameId TextId(int name)
    {
        if (name == CompiledNames.Anonymous) return NameId.Anonymous;
        if (_textOf.TryGetValue(name, out NameId id)) return id;
        (int prefix, string? text, ulong number) = _library.Names.Parts(name);
        return _textOf[name] = text is null ? _texts.Num(TextId(prefix), checked((long)ulong.Min(number, long.MaxValue))) : _texts.Str(TextId(prefix), text);
    }

    // A private name is _private.MODULE.0.NAME in the kernel and NAME in the source.
    private string Text(int name) => AsInSource(LeanName.Format(_texts, TextId(name)));

    private static string AsInSource(string text)
    {
        if (!text.StartsWith("_private.", StringComparison.Ordinal)) return text;
        int own = text.IndexOf(".0.", StringComparison.Ordinal);
        return own < 0 ? text : text[(own + 3)..];
    }

    private string SourceOf(CompiledModule module)
        => Shown(_edited.Find(edited => edited.Compiled == module.Path)?.Source ?? module.Path);

    private string Shown(string path) => LeanProject.IsBelow(path, _project.Folder) ? Path.GetRelativePath(_project.Folder, path).Replace('\\', '/') : path;

    private static string Several(IEnumerable<string> names)
    {
        string[] different = [.. names.Distinct(StringComparer.Ordinal)];
        return ReportText.JoinNames([.. different.Take(5)], different.Length);
    }

    private string[] ModuleNames() => [.. _own.Select(module => module.Edited.Name)];

    private string Where()
    {
        string[] names = ModuleNames();
        return names.Length == 1 ? names[0]
            : names.Length <= 4 ? $"{string.Join(", ", names[..^1])} and {names[^1]}"
            : ReportText.Count(names.Length, "module");
    }

    private Answer Refuse(string summary, List<Finding> findings, string? next, int written = 0) => new()
    {
        ExitCode = CheckExport.ExitRefused,
        Summary = summary,
        Findings = findings,
        SayNothing = _sayNothing,
        Since = _since,
        Notes = _notes,
        Next = next,
        LeanVersion = _library.Modules.Count > 0 ? _library.LeanVersion : null,
        Modules = ModuleNames(),
        Theorems = _theorems,
        Declarations = written,
    };
}
