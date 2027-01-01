// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Security.Cryptography;
using Diesis.Cli.Project;
using Diesis.Cli.Session;
using Diesis.Load;
using Diesis.Load.Compiled;

namespace Diesis.Cli.Server;

/// <summary>
/// Keeps what a project takes from its packages and from Lean, checked once, and checks
/// declarations of compiled modules on top of it.
/// </summary>
/// <remarks>
/// <para>
/// The project's own modules change from one question to the next, and what they import hardly
/// ever does. So the constants of a question are written with all they rest on in the project, and
/// what they take from outside is left to the base, which has it already.
/// </para>
/// <para>
/// A constant is left out of a question only if the base has it from the same file, unchanged since: the
/// same path, length and times, and beside it the same record of Lake's, which has the hash of each file that Lake
/// compiled or fetched. A file that is another one now gives up the whole base. This guards against
/// a build in between, and not against someone who forges files. The answer is about the terms the
/// kernel had in either case, and names, statements and axioms in it are read off these.
/// </para>
/// <para>
/// What a question takes from outside and the base does not have comes with the question and is checked with it.
/// The base is made anew, with all that was asked for so far, once more was checked in that way than the base holds.
/// So at most twice the work is done that a base with everything from the start would have needed.
/// </para>
/// </remarks>
/// <param name="secondLimit">How many seconds the second kernel may take for a check. It is asked about what is kept, and not about a question.</param>
internal sealed class ProjectSession(int jobs, double secondLimit)
{
    /// <summary>How many characters of a statement are written.</summary>
    public const int StatementWidth = 400;

    private const string NoAgreement = "the two kernels of Diesis do not agree: ";

    private sealed record Kept(CheckedBase Base, IReadOnlyDictionary<string, FileState> Files, IReadOnlyDictionary<string, string?> Records);

    private readonly record struct FileState(long Length, DateTime Made, DateTime Written)
    {
        public static FileState Of(CompiledFile file) => new(file.Length, file.Times.Made, file.Times.Written);
    }

    // What Lake wrote down beside a compiled module, by the hash of it, or null where there is no record, as in Lean's own folder.
    // The times do not tell everything: some systems do not say when a file was made, and a program that unpacks files can set the time of the last change.
    private static string? RecordOf(CompiledModule module)
    {
        string path = Path.ChangeExtension(module.Path, ".trace");
        return File.Exists(path) ? Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(path))) : null;
    }

    private static bool IsAnother(Kept kept, CompiledModule module)
        => module.Files.Any(f => kept.Files.TryGetValue(f.Path, out FileState was) && was != FileState.Of(f))
            || (kept.Records.TryGetValue(module.Path, out string? record) && record != RecordOf(module));

    /// <summary>What the base could not be made of, for a question that then has no answer.</summary>
    internal sealed class BaseNotAcceptedException(SessionAnswer answer) : Exception(answer.Reason)
    {
        public SessionAnswer Answer { get; } = answer;
    }

    private Kept? _kept;

    // What was asked for from outside of the project so far, by the name of its module.
    private readonly HashSet<(string Module, string Name)> _wanted = [];
    private int _again;

    /// <summary>How often a base was made, for tests.</summary>
    public int BasesMade { get; private set; }

    /// <summary>How many constants the base has, or zero when there is none.</summary>
    public int Count => _kept?.Base.Count ?? 0;

    /// <summary>Checks constants of compiled modules with everything they rest on, and describes them.</summary>
    /// <param name="library">Has the module they are in, and those it imports, loaded.</param>
    /// <param name="isOutside">Whether a module is of a package or of Lean, and not of the project.</param>
    /// <param name="constants">The numbers of their names in the library.</param>
    /// <returns>If it is accepted, the constants under their names.</returns>
    /// <exception cref="BaseNotAcceptedException">What the project takes from outside is not accepted by itself.</exception>
    public SessionAnswer Ask(CompiledLibrary library, Func<CompiledModule, bool> isOutside, IReadOnlyList<int> constants, CheckCancellation stop)
    {
        var texts = new CompiledNameTexts(library.Names);
        Question question = Prepare(library, isOutside, constants, texts, stop);
        string[] names = [.. constants.Select(texts.Of)];
        var limits = new QuestionLimits { Stop = stop, TextWidth = StatementWidth };
        SessionAnswer answer = _kept!.Base.Ask(() => Read(question.Export), names, limits);
        if (answer.Verdict != QuestionVerdict.Rejected) return answer;

        // The base can hold a name that these modules do not import, and may so declare in another way. Lean has
        // accepted almost everything that is asked here, so a rejection is rare, and the whole check decides it.
        var whole = new ExportInMemory();
        CompiledExport.Write(library, constants, whole);
        CheckedBase? alone = Check(whole, stop, out SessionAnswer verdict);
        return alone is null ? verdict : new SessionAnswer { Verdict = verdict.Verdict, Reason = verdict.Reason, Named = alone.Describe(names, limits) };
    }

    /// <summary>
    /// Checks constants on top of what is kept, and shows the caller the checker that accepted them. Null when they were not all
    /// accepted there, or when there is less to gain than to lose: then nothing is said about them, and they have to be checked whole.
    /// </summary>
    /// <param name="library">Has the modules they are in, and those these import, loaded.</param>
    /// <param name="isOutside">Whether a module is of a package or of Lean, and not of the project.</param>
    /// <param name="constants">The numbers of their names in the library.</param>
    /// <param name="mayUse">Asked about the modules from which something is taken, before anything is checked.</param>
    /// <param name="inspect">Called once, when all of them were accepted.</param>
    public (int Declarations, int Kept)? Accepts(CompiledLibrary library, Func<CompiledModule, bool> isOutside, IReadOnlyList<int> constants, CheckCancellation? stop,
        Func<IReadOnlyCollection<CompiledModule>, bool> mayUse, Action<CheckedDeclarations> inspect)
    {
        Question question;
        try
        {
            question = Prepare(library, isOutside, constants, new CompiledNameTexts(library.Names), stop);
        }
        catch (BaseNotAcceptedException ex) when (!ex.Answer.Reason.StartsWith(NoAgreement, StringComparison.Ordinal))
        {
            return null;
        }
        // A question is checked on one thread, and a whole file on as many as there are. A project that is larger than all it uses gains nothing here.
        if (question.Written.Declarations > _kept!.Base.Count) return null;
        HashSet<CompiledModule> sources = [.. question.Written.Sources, .. library.Modules.Where(module => _kept.Files.ContainsKey(module.Path))];
        if (!mayUse(sources)) return null;
        SessionAnswer answer = _kept.Base.Ask(() => Read(question.Export), [], new QuestionLimits { Stop = stop }, inspect);
        return answer.Verdict == QuestionVerdict.Accepted ? (question.Written.Declarations, _kept.Base.Count) : null;
    }

    // The question for these constants on a base that fits the files as they are now.
    private Question Prepare(CompiledLibrary library, Func<CompiledModule, bool> isOutside, IReadOnlyList<int> constants, CompiledNameTexts texts, CheckCancellation? stop)
    {
        if (_kept is { } old && library.Modules.Any(module => IsAnother(old, module))) Forget();

        Question question = Take();
        if (_kept is null || _again + question.New.Count > _kept.Base.Count)
        {
            Renew(library, question.New, texts, stop);
            question = Take();
        }
        _again += question.New.Count;
        return question;

        Question Take()
        {
            var export = new ExportInMemory();
            var added = new List<(CompiledModule Module, int Name)>();
            var known = new Dictionary<int, bool>();
            Func<string, bool>? has = _kept?.Base.Knows();
            CompiledExport written = CompiledExport.Write(library, constants, export, name =>
            {
                if (known.TryGetValue(name, out bool answered)) return answered;
                bool leave = false;
                if (library.TryFind(name, out CompiledModule module, out _) && isOutside(module))
                {
                    leave = has is null || (_kept!.Files.ContainsKey(module.Path) && has(texts.Of(name)));
                    if (has is null || !leave) added.Add((module, name));
                }
                return known[name] = leave;
            });
            return new Question(export, written, added);
        }
    }

    private sealed record Question(ExportInMemory Export, CompiledExport Written, List<(CompiledModule Module, int Name)> New);

    private static ExportFile Read(ExportInMemory export)
    {
        using Stream text = export.OpenRead();
        return new ExportReader(CheckedBase.ReaderOptions).Read(text);
    }

    /// <summary>Gives up the base. The next question makes another.</summary>
    public void Forget()
    {
        _kept = null;
        _wanted.Clear();
        _again = 0;
    }

    private void Renew(CompiledLibrary library, List<(CompiledModule Module, int Name)> asked, CompiledNameTexts texts, CheckCancellation? stop)
    {
        bool more = _wanted.Count > 0;
        foreach ((CompiledModule module, int name) in asked) _wanted.Add((module.Name, texts.Of(name)));
        _kept = null;
        if (more)
        {
            try
            {
                // What earlier questions asked for can be in modules that this one does not import.
                using var together = new CompiledLibrary(library.Folders) { ProjectLean = library.ProjectLean };
                _kept = Make(together, stop);
                return;
            }
            catch (Exception ex) when (ex is CompiledFileException or BaseNotAcceptedException)
            {
                // They cannot be together, or something else that was asked for is wrong. What this question needs is enough.
                _wanted.Clear();
                foreach ((CompiledModule module, int name) in asked) _wanted.Add((module.Name, texts.Of(name)));
            }
        }
        try
        {
            _kept = Make(library, stop);
        }
        catch (Exception ex) when (ex is CompiledFileException or BaseNotAcceptedException)
        {
            // The answer to this question, and no burden on the next.
            Forget();
            throw;
        }
    }

    private Kept Make(CompiledLibrary library, CheckCancellation? stop)
    {
        foreach (string module in _wanted.Select(static w => w.Module).Distinct().Order(StringComparer.Ordinal)) library.Load(module);
        var export = new ExportInMemory();
        var texts = new CompiledNameTexts(library.Names);
        var roots = new List<int>();
        foreach (string text in _wanted.Select(static w => w.Name).Distinct().Order(StringComparer.Ordinal))
            if (texts.TryFind(library, text, out _, out _, out int name)) roots.Add(name);
        CompiledExport written = CompiledExport.Write(library, roots, export);
        Dictionary<string, string?> records = written.Sources.ToDictionary(static m => m.Path, RecordOf, StringComparer.Ordinal);
        CheckedBase kept = Check(export, stop, out SessionAnswer verdict) ?? throw new BaseNotAcceptedException(verdict);
        _again = 0;
        BasesMade++;
        return new Kept(kept, written.Sources.SelectMany(static m => m.Files).ToDictionary(static f => f.Path, FileState.Of, StringComparer.Ordinal), records);
    }

    // The check of a whole file, whose checker is kept when it accepts.
    private CheckedBase? Check(ExportInMemory export, CheckCancellation? stop, out SessionAnswer verdict)
    {
        CheckedBase? kept = null;
        ProjectHost host = null!;
        host = new ProjectHost(export, TextWriter.Null, (file, checker) => kept = new CheckedBase(file, checker, host.ThrowIfStopped), secondLimit, stop);
        int exit = CheckExport.RunFor(host, "the compiled modules", jobs, null);
        if (exit == CheckExport.ExitAccepted && host.WasAccepted && kept is not null)
        {
            verdict = new SessionAnswer { Verdict = QuestionVerdict.Accepted, Reason = CheckExport.WhatWasCheckedSentence(kept.Count) };
            return kept;
        }
        if (exit is not (CheckExport.ExitRejected or CheckExport.ExitDeclined)) throw new InvalidOperationException($"The check ended with status {exit}.");
        if (host.Contradiction is { } contradiction)
        {
            verdict = new SessionAnswer
            {
                Verdict = QuestionVerdict.Declined,
                Reason = NoAgreement + contradiction.Reason,
                FailedDeclaration = contradiction.Declaration,
            };
            return null;
        }
        verdict = new SessionAnswer
        {
            Verdict = exit == CheckExport.ExitRejected ? QuestionVerdict.Rejected : QuestionVerdict.Declined,
            Reason = host.Problems.Count > 0 ? host.Problems[0].Reason : host.ReaderProblem ?? "The check ended without a reason.",
            FailedDeclaration = host.Problems.Count > 0 ? host.Problems[0].Declaration : null,
        };
        return null;
    }
}

/// <summary>The names of compiled modules as <see cref="LeanName"/> writes them.</summary>
internal sealed class CompiledNameTexts(CompiledNames names)
{
    private readonly NameTable _table = new();
    private readonly Dictionary<int, NameId> _entered = [];
    private readonly Dictionary<int, string> _texts = [];

    public string Of(int name)
    {
        if (_texts.TryGetValue(name, out string? text)) return text;
        text = LeanName.Format(_table, Entered(name));
        _texts.Add(name, text);
        return text;
    }

    /// <summary>The number of the constant with this name in the loaded modules of the library the names are of.</summary>
    public bool TryFind(CompiledLibrary library, string text, out CompiledModule module, out int number, out int name)
    {
        module = null!;
        number = name = 0;
        if (!LeanName.TryParse(_table, text, out NameId id)) return false;
        var parts = new Stack<string>();
        for (NameId at = id; !at.IsAnonymous;)
        {
            _table.TryDecompose(at, out NameId prefix, out string? part, out _);
            // A name with a number in it is one that Lean made. There are few, and they are looked for one by one.
            if (part is null) return Search(library, text, out module, out number, out name);
            parts.Push(part);
            at = prefix;
        }
        name = names.Of([.. parts]);
        return library.TryFind(name, out module, out number);
    }

    private bool Search(CompiledLibrary library, string text, out CompiledModule module, out int number, out int name)
    {
        foreach (CompiledModule each in library.Modules)
        {
            for (int i = 0; i < each.ConstantCount; i++)
            {
                name = names.Of(each.ConstantName(i));
                if (Of(name) == text) return library.TryFind(name, out module, out number);
            }
        }
        module = null!;
        number = name = 0;
        return false;
    }

    private NameId Entered(int name)
    {
        if (name == CompiledNames.Anonymous) return NameId.Anonymous;
        var open = new Stack<int>();
        NameId at = NameId.Anonymous;
        for (; name != CompiledNames.Anonymous && !_entered.TryGetValue(name, out at); name = names.Parts(name).Prefix) open.Push(name);
        if (name == CompiledNames.Anonymous) at = NameId.Anonymous;
        while (open.TryPop(out int next))
        {
            (_, string? text, ulong number) = names.Parts(next);
            _entered[next] = at = text is null ? _table.Num(at, new BigInteger(number)) : _table.Str(at, text);
        }
        return at;
    }
}
