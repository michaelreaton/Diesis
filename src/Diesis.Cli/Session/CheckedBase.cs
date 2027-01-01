// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Runtime.ExceptionServices;
using System.Threading;
using Diesis.Cli.Compare;
using Diesis.Cli.Project;
using Diesis.Load;

namespace Diesis.Cli.Session;

/// <summary>What the kernel says about the declarations of one question.</summary>
internal enum QuestionVerdict
{
    /// <summary>No verdict: a limit, the stack or the memory was reached.</summary>
    Declined = 0,

    Rejected = 1,

    /// <summary>Every declaration of the question was checked.</summary>
    Accepted = 2,
}

/// <summary>A constant of the base or of a question that was accepted.</summary>
/// <param name="Text">What it states, written much as Lean writes it, if <see cref="QuestionLimits.TextWidth"/> asks for it.</param>
internal sealed record SessionConstant(string Name, ConstantKind Kind, Fingerprint Statement, IReadOnlyList<SessionAxiom> Axioms, string? Text)
{
    /// <summary>Whether it is a theorem that rests on nothing but Lean's three axioms.</summary>
    internal bool IsProved
    {
        get
        {
            if (Kind != ConstantKind.Theorem) return false;
            foreach (SessionAxiom axiom in Axioms)
                if (!axiom.IsStandard) return false;
            return true;
        }
    }
}

/// <summary>An axiom that something rests on, and whether it is one of Lean's three.</summary>
internal sealed record SessionAxiom(string Name, Fingerprint Statement, bool IsStandard);

/// <summary>The answer to one question.</summary>
internal sealed class SessionAnswer
{
    internal required QuestionVerdict Verdict { get; init; }

    internal required string Reason { get; init; }

    /// <summary>The declaration that was rejected or could not be finished, if one was.</summary>
    internal string? FailedDeclaration { get; init; }

    /// <summary>
    /// What an accepted question declares, in its order, constructors and recursors after their
    /// types. Empty unless it was accepted.
    /// </summary>
    internal IReadOnlyList<SessionConstant> Declared { get; init; } = [];

    /// <summary>The constants asked about by name, of the question or its base, by the text asked with.</summary>
    internal IReadOnlyDictionary<string, SessionConstant> Named { get; init; } = new Dictionary<string, SessionConstant>();
}

/// <summary>What bounds one question.</summary>
internal sealed record QuestionLimits
{
    /// <summary>The most steps the kernel takes for one declaration, or null for no bound.</summary>
    internal long? Steps { get; init; }

    internal CheckCancellation? Stop { get; init; }

    /// <summary>How many characters of a statement are written for a reader, or zero for none.</summary>
    internal int TextWidth { get; init; }
}

/// <summary>
/// A library that this process has checked from its first declaration to its last, and that
/// stays: further declarations are checked on top of it, question after question.
/// </summary>
/// <remarks>
/// <para>
/// The base is closed (<see cref="TypeChecker.Close"/>): from then on nothing is written to
/// it. Each question gets a branch of its own (<see cref="TypeChecker.Branch"/>), is read into
/// it, checked there in the order it states, and dropped with it. So a question sees the base
/// and itself, and never another question. That holds whatever became of the other, and
/// however many are asked at the same time.
/// </para>
/// <para>
/// The check is the one a file gets that goes on with these declarations after the last one of
/// the base, on one thread. A name of the base cannot be declared again. A question may repeat
/// a declaration of the base word for word, which is passed over (<see cref="KnownDeclarations"/>).
/// </para>
/// </remarks>
internal sealed class CheckedBase
{
    private readonly ExportFile _file;
    private readonly TypeChecker _checker;
    private readonly KnownDeclarations _declarations;
    private readonly AxiomSets _axioms;
    private readonly Lazy<SessionStatements> _statements, _meanings;
    private readonly QuotNames _quotNames;

    /// <summary>For tests: called on the thread of a question before each of its declarations.</summary>
    internal Action<string>? BeforeDeclarationForTesting { get; set; }

    /// <summary>
    /// Takes over the file and the checker of a check that accepted every declaration
    /// (<see cref="CheckHost.Accepted"/>). Neither may be used for anything else afterwards.
    /// </summary>
    internal CheckedBase(ExportFile file, TypeChecker checker, Action throwIfStopped)
    {
        ArgumentNullException.ThrowIfNull(file);
        ArgumentNullException.ThrowIfNull(checker);
        if (!ReferenceEquals(file.Exprs, checker.Arena))
            throw new ArgumentException("The checker did not check this file.", nameof(checker));
        CheckExport.NamesKnownToKernel(file.Names);
        file.Names.FromParts("u");
        checker.Close();
        _file = file;
        _checker = checker;
        _quotNames = CheckExport.QuotNamesOf(file.Names);
        // The table of names is closed by its first branch.
        file.Names.Branch();
        _declarations = new KnownDeclarations(file);
        _axioms = new AxiomSets(file, checker.Environment, throwIfStopped);
        _statements = new Lazy<SessionStatements>(() => new SessionStatements(file, _declarations, checker.Environment));
        _meanings = new Lazy<SessionStatements>(() => new SessionStatements(file, _declarations, checker.Environment, withProofs: false));
    }

    /// <summary>How many constants the base has.</summary>
    internal int Count => _checker.Environment.Count;

    /// <summary>The Lean version and exporter the base came from.</summary>
    internal ExportMetadata Metadata => _file.Metadata;

    /// <summary>The checker of the base, for tests that compare its state.</summary>
    internal TypeChecker CheckerForTesting => _checker;

    internal ExportFile FileForTesting => _file;

    /// <summary>
    /// Says of names, as <see cref="LeanName"/> writes them, whether the base declares them. For one
    /// thread: the names it is asked for are entered into a table of its own.
    /// </summary>
    internal Func<string, bool> Knows()
    {
        NameTable names = _file.Names.Branch();
        return name => LeanName.TryParse(names, name, out NameId id) && _declarations.NumberOf(id) >= 0;
    }

    /// <summary>
    /// Checks the declarations of a file on top of the base. The answer is the kernel's, after
    /// a check of everything the file declares.
    /// </summary>
    /// <param name="question">
    /// Reads the question: a file with tables of its own, which may name
    /// any constant of the base.
    /// </param>
    /// <param name="names">Constants to describe if the question is accepted, by name.</param>
    /// <param name="limits">What bounds the check.</param>
    /// <param name="inspect">
    /// Called if everything was accepted, while the branch still stands, in place of a description of all that was declared.
    /// Whatever it adds to the branch goes with it.
    /// </param>
    /// <exception cref="OperationCanceledException">The caller stopped the question.</exception>
    /// <exception cref="CheckExport.CheckerFaultException">The checker failed, which is no verdict.</exception>
    internal SessionAnswer Ask(Func<ExportFile> question, IReadOnlyCollection<string> names, QuestionLimits limits, Action<CheckedDeclarations>? inspect = null)
    {
        // Reading does not recurse. On the thread of the caller its buffers serve the next question too.
        ExportFile file;
        try
        {
            file = question();
            // What stands on a base goes by the rules of the Lean that the base is from, whatever its own first line says.
            NativeEvaluation.Decline(file, Metadata.LeanVersion);
        }
        catch (ExportFormatException ex)
        {
            bool other = CheckExport.ReportUnreadable(ex, System.IO.TextWriter.Null) == CheckExport.ExitDeclined;
            return new SessionAnswer { Verdict = other ? QuestionVerdict.Declined : QuestionVerdict.Rejected, Reason = ex.Message };
        }
        return OnThread(() => new Question(this, limits).Answer(file, names, inspect));
    }

    /// <summary>How a question is read: by the same rules as a file that is checked whole.</summary>
    internal static ExportReaderOptions ReaderOptions { get; } = new() { RequireMatchingToolchain = true, RequireSequentialIndices = false, SmallBlocks = true };

    /// <summary>What is known about constants of the base. A name it does not declare is left out.</summary>
    internal IReadOnlyDictionary<string, SessionConstant> Describe(IReadOnlyCollection<string> names, QuestionLimits limits)
        => OnThread(() => new Question(this, limits).Describe(names));

    // The kernel recurses as deep as a term is, on a thread whose stack is as large as it can be.
    // Only what is touched of it takes memory.
    private static T OnThread<T>(Func<T> work)
    {
        T result = default!;
        ExceptionDispatchInfo? failure = null;
        var thread = new Thread(
            () =>
            {
                try
                {
                    // The numbers in a reason are written the same way whatever the caller's language.
                    CultureInfo.CurrentCulture = CultureInfo.InvariantCulture;
                    result = work();
                }
                catch (Exception ex)
                {
                    failure = ExceptionDispatchInfo.Capture(ex);
                }
            },
            maxStackSize: int.MaxValue) { IsBackground = true };
        thread.Start();
        thread.Join();
        failure?.Throw();
        return result;
    }

    /// <summary>One question: a branch of the base, and what is made in it. Used once, on one thread.</summary>
    private sealed class Question
    {
        private readonly CheckedBase _base;
        private readonly CheckCancellation _stop;
        private readonly TypeChecker _checker;
        private readonly NameTable _names;
        private readonly TermText? _text;

        internal Question(CheckedBase below, QuestionLimits limits)
        {
            _base = below;
            _stop = new CheckCancellation(limits.Stop);
            _checker = below._checker.Branch(_stop);
            _names = below._file.Names.Branch();
            if (limits.TextWidth > 0) _text = new TermText(_checker.Arena, _names, name => _checker.Environment.Find(name)?.Type, limits.TextWidth);
            if (limits.Steps is { } steps)
            {
                _checker.FuelPerDeclaration = steps;
                _checker.MaxTraverseStepsPerDeclaration = steps;
            }
        }

        // A question of more terms than this has a checker with the tables of a whole file, which
        // take a time of their own to make. Which of the two it is changes no answer.
        private const int ManyTerms = 1 << 16;

        private void ThrowIfStopped()
        {
            if (_stop.Requested) throw new OperationCanceledException("The caller stopped the question.");
        }

        internal SessionAnswer Answer(ExportFile from, IReadOnlyCollection<string> names, Action<CheckedDeclarations>? inspect)
        {
            string? at = null;
            try
            {
                ThrowIfStopped();
                var copy = new TermCopy(from, _names, _checker.Arena, ThrowIfStopped);
                _checker.ShortChecks = from.Exprs.Count < ManyTerms;
                var declarations = new List<ExportedDeclaration>(from.Declarations.Count);
                foreach (ExportedDeclaration declaration in from.Declarations) declarations.Add(copy.Copied(declaration));

                var fresh = new List<ExportedDeclaration>();
                var repeated = new HashSet<NameId>();
                foreach (ExportedDeclaration declaration in declarations)
                {
                    ThrowIfStopped();
                    at = LeanName.Format(_names, declaration.Name);
                    _base.BeforeDeclarationForTesting?.Invoke(at);
                    if (_base._declarations.Has(declaration, _checker.Arena))
                    {
                        if (!repeated.Add(declaration.Name)) throw new TypeCheckException($"Constant #{declaration.Name.Value} is already declared.");
                    }
                    else
                    {
                        Admit(declaration);
                        fresh.Add(declaration);
                    }
                    if (ReferenceEquals(declaration, declarations[^1])) _checker.CheckQuotients(_base._quotNames);
                }

                at = null;
                var question = new ExportFile(from.Metadata, _names, _checker.Arena.Levels, _checker.Arena, fresh);
                return Accepted(question, declarations, names, inspect);
            }
            catch (BudgetExceededException ex)
            {
                return new SessionAnswer { Verdict = QuestionVerdict.Declined, Reason = KernelMessage.WithNames(ex.Message, _names), FailedDeclaration = at };
            }
            catch (Exception ex) when (ex is TypeCheckException or InductiveException)
            {
                return new SessionAnswer { Verdict = QuestionVerdict.Rejected, Reason = KernelMessage.WithNames(ex.Message, _names), FailedDeclaration = at };
            }
            catch (OutOfMemoryException)
            {
                return new SessionAnswer
                {
                    Verdict = QuestionVerdict.Declined, Reason = "There was not enough memory to finish the check.", FailedDeclaration = at,
                };
            }
            catch (Exception ex) when (ex is not OperationCanceledException)
            {
                throw new CheckExport.CheckerFaultException(at ?? "a question", 1, from.Declarations.Count, ex);
            }
            finally
            {
                _checker.EndBranch();
            }
        }

        private void Admit(ExportedDeclaration declaration)
        {
            switch (declaration)
            {
                case ExportedAxiom d:
                    _checker.AddDeclaration(ConstantKind.Axiom, d.Name, d.LevelParams, d.Type, null);
                    break;
                case ExportedTheorem d:
                    _checker.AddDeclaration(ConstantKind.Theorem, d.Name, d.LevelParams, d.Type, d.Value);
                    break;
                case ExportedDefinition d:
                    _checker.AddDeclaration(ConstantKind.Definition, d.Name, d.LevelParams, d.Type, d.Value,
                        CheckExport.ReducibilityOf(d.Hints), CheckExport.HeightOf(d.Hints));
                    break;
                case ExportedOpaque d:
                    _checker.AddDeclaration(ConstantKind.Opaque, d.Name, d.LevelParams, d.Type, d.Value, ReducibilityKind.Opaque);
                    break;
                case ExportedQuot d:
                    CheckExport.RequireQuotientLevels(d, _names);
                    _checker.AddQuot(_base._quotNames, (QuotConstant)(int)d.Kind, d.Name, d.LevelParams, d.Type);
                    break;
                case ExportedInductive d:
                    AdmitFamily(d);
                    break;
                default:
                    throw new InvalidOperationException($"Unknown declaration kind {declaration.GetType().Name}.");
            }
        }

        private void AdmitFamily(ExportedInductive family)
        {
            CheckExport.ValidateFamilyRecord(family);
            CheckExport.RefuseNestedPrefix(family, _names.FromParts("_nested"), _checker.Arena, _names);
            CheckExport.GeneratedFamilyPlan plan = CheckExport.BuildFamilyPlan(family, _names);
            _checker.MotiveUniverse = CheckExport.MotiveUniverseOf(plan.Declarations[0].LevelParams, _names);
            (InductiveAdmission opened, RecursorMeta[] derived) = StatedFamily.Admit(_checker, plan, _names);
            using InductiveAdmission admission = opened;
            foreach (RecursorInfo stated in StatedFamily.RecursorsOf(family, _checker, derived, _names))
                if (StatedFamily.Difference(_checker, _checker.Arena, _names, stated, out _, out _) is { } difference)
                    throw StatedFamily.Mismatch(_names, stated, difference);
            admission.Commit();
        }

        // The question has only what is new in it. What is stated can also be of the base, where it was checked.
        private SessionAnswer Accepted(ExportFile question, List<ExportedDeclaration> stated, IReadOnlyCollection<string> names, Action<CheckedDeclarations>? inspect)
        {
            var axioms = new AxiomSets(_base._axioms, question.Declarations, _checker.Environment, _checker.Arena, ThrowIfStopped);
            if (inspect is not null)
            {
                var statedOnes = new Lazy<Fingerprinter>(() => _base._statements.Value.OfQuestion(question, ThrowIfStopped));
                var meanings = new Lazy<Fingerprinter>(() => _base._meanings.Value.OfQuestion(question, ThrowIfStopped));
                inspect(new CheckedDeclarations(new ExportFile(question.Metadata, _names, question.Levels, question.Exprs, stated), _checker, axioms.Of,
                    name => Statement(name, _base._statements.Value, statedOnes), name => Statement(name, _base._meanings.Value, meanings),
                    name => IsOfBase(name) ? _base._meanings.Value.OfBaseDeclaration(name, ThrowIfStopped)
                        : meanings.Value.TryGetDeclaration(name, out Fingerprint found) ? found : null));
                return new SessionAnswer { Verdict = QuestionVerdict.Accepted, Reason = CheckExport.WhatWasCheckedSentence(stated.Count) };
            }
            Fingerprinter own = _base._statements.Value.OfQuestion(question, ThrowIfStopped);
            Func<ConstantInfo, Fingerprint> statements = constant => own.OfStatement(constant.LevelParams, constant.Type);
            var declared = new List<SessionConstant>();
            foreach (ExportedDeclaration declaration in stated)
                foreach (int name in Fingerprinter.NamesOf(declaration))
                    declared.Add(Describe(new NameId(name), axioms, statements));
            return new SessionAnswer
            {
                Verdict = QuestionVerdict.Accepted,
                Reason = CheckExport.WhatWasCheckedSentence(stated.Count),
                Declared = declared,
                Named = Named(names, axioms, statements),
            };
        }

        private Dictionary<string, SessionConstant> Named(
            IReadOnlyCollection<string> names, AxiomSets? axioms, Func<ConstantInfo, Fingerprint>? statements)
        {
            var found = new Dictionary<string, SessionConstant>();
            foreach (string text in names)
                if (LeanName.TryParse(_names, text, out NameId id) && _checker.Environment.Find(id) is not null)
                    found[text] = Describe(id, axioms ?? _base._axioms, statements);
            return found;
        }

        internal Dictionary<string, SessionConstant> Describe(IReadOnlyCollection<string> names)
        {
            try { return Named(names, null, null); }
            finally { _checker.EndBranch(); }
        }

        private SessionConstant Describe(NameId name, AxiomSets axioms, Func<ConstantInfo, Fingerprint>? statements)
        {
            ConstantInfo constant = _checker.Environment.Get(name);
            var used = new List<SessionAxiom>();
            foreach (NameId axiom in axioms.Of(name))
            {
                string text = LeanName.Format(_names, axiom);
                Fingerprint states = StatementOf(_checker.Environment.Get(axiom), statements);
                used.Add(new SessionAxiom(text, states,
                    StandardAxioms.IsStandard(text) && states == StandardAxioms.Statement(text)));
            }
            used.Sort(static (x, y) => string.CompareOrdinal(x.Name, y.Name));
            return new SessionConstant(LeanName.Format(_names, name), constant.Kind, StatementOf(constant, statements), used,
                _text?.Write(constant.Type, new Scope(), full: false).Text);
        }

        private bool IsOfBase(NameId name) => _base._checker.Environment.Contains(name);

        private Fingerprint? Statement(NameId name, SessionStatements ofBase, Lazy<Fingerprinter> own)
            => IsOfBase(name) ? ofBase.OfBase(name, ThrowIfStopped)
                : _checker.Environment.Find(name) is { } constant ? own.Value.OfStatement(constant.LevelParams, constant.Type) : null;

        private Fingerprint StatementOf(ConstantInfo constant, Func<ConstantInfo, Fingerprint>? statements)
            => IsOfBase(constant.Name)
                ? _base._statements.Value.OfBase(constant.Name, ThrowIfStopped)
                : statements!(constant);
    }
}
