// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Diesis.Cli.Compare;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// An export of which the kernel has accepted every declaration, for a program that asks more of it than a
/// verdict: where a constant is declared, what its declaration rests on, and which axioms stand beneath it.
/// </summary>
/// <remarks>There is no object of this class for any other export. One object is not for several threads at a time.</remarks>
public sealed class AcceptedExport
{
    private readonly ExportSide _side;
    private readonly AxiomDependencies _axioms;
    private readonly StatementFingerprints _whatItSays, _asTheGate;

    private AcceptedExport(ExportFile file, TypeChecker checker, bool checkedTwice, string secondOpinion)
    {
        (CheckedTwice, SecondOpinion) = (checkedTwice, secondOpinion);
        _side = new ExportSide(file, new StructuralNumbers());
        _axioms = new AxiomDependencies(checker.Environment, file.Exprs, AxiomDependencies.ConstructorsOf(file));
        _whatItSays = new StatementFingerprints(_side, withProofs: false);
        _asTheGate = new StatementFingerprints(_side);
    }

    /// <summary>
    /// Gives every declaration of an export to the kernel, by the way of <c>--check-export</c>, and then to the second one, which may take as long as it needs.
    /// If the two do not agree, the export is not accepted.
    /// </summary>
    /// <param name="name">What messages call the export.</param>
    /// <param name="open">Opens its text. It may be called more than once and has to give the same text each time.</param>
    /// <param name="reason">Why there is no accepted export, else empty.</param>
    /// <param name="saidBefore">
    /// What the second kernel said when it accepted exactly this text, for a caller that knows this from an earlier check with the same build. It is not asked again then. The first kernel
    /// always checks everything.
    /// </param>
    public static AcceptedExport? Check(string name, Func<Stream> open, out string reason, string? saidBefore = null)
    {
        ArgumentNullException.ThrowIfNull(name);
        ArgumentNullException.ThrowIfNull(open);
        var host = new Host(open, saidBefore);
        int exit = CheckExport.RunFor(host, name, 1, null);
        AcceptedExport? accepted = exit == CheckExport.ExitAccepted ? host.Export : null;
        reason = accepted is not null ? "" : host.Reason ?? $"The check of {name} ended without a verdict (status {exit}).";
        return accepted;
    }

    /// <summary>The file as it was read. Nobody may change it.</summary>
    public ExportFile File => _side.File;

    /// <summary>
    /// Whether the second kernel, which shares no code with the first, has accepted every declaration too. Where the caller of <see cref="Check"/> gave <c>saidBefore</c>, this is what the caller
    /// says and not what a check has found now. Neither says anything about the first kernel, which has checked every declaration in both cases.
    /// </summary>
    public bool CheckedTwice { get; }

    /// <summary>What the second kernel said, or why it said nothing, for a person to read.</summary>
    public string SecondOpinion { get; }

    /// <summary>The place in the file of the declaration that introduces a constant, or -1.</summary>
    public int PlaceOf(NameId constant) => Find(constant) is { } found ? found.Declaration : -1;

    /// <summary>The type of a constant, or null when the file has none of that name.</summary>
    public ExprId? TypeOf(NameId constant) => Find(constant)?.Type;

    /// <summary>
    /// The constants of the file that the meaning of a declaration rests on directly. Of a theorem that is what it says and not its proof.
    /// </summary>
    /// <param name="declaration">Its place in the file.</param>
    public IEnumerable<NameId> NamedIn(int declaration)
        => _side.MeaningOf(declaration).Select(_side.Find).Where(static at => at >= 0).Select(at => _side.Constants[at].Name);

    /// <summary>The constants of the file that a declaration names anywhere, in the proof of a theorem too.</summary>
    /// <param name="declaration">Its place in the file.</param>
    public IEnumerable<NameId> UsedIn(int declaration)
        => _side.EverythingNamedBy(declaration).Select(_side.Find).Where(static at => at >= 0).Select(at => _side.Constants[at].Name);

    /// <summary>
    /// The fingerprint of the declaration that introduces a constant, or null when there is none. It covers everything the declaration means and rests on, a theorem only by what it says.
    /// </summary>
    public Fingerprint? FingerprintOf(NameId constant) => _whatItSays.OfDeclaration(constant);

    /// <summary>The axioms beneath a constant, without Lean's three. One that only has the name of such an axiom and states something else is among them.</summary>
    public IEnumerable<NameId> OwnAxiomsOf(NameId constant) => _axioms.Of(constant).Where(a => !IsStandard(a));

    private bool IsStandard(NameId axiom)
        => LeanName.Format(File.Names, axiom) is var name && StandardAxioms.IsStandard(name) && _asTheGate.Of(axiom) == StandardAxioms.Statement(name);

    private Constant? Find(NameId constant) => _side.Find(_side.NameNumber(constant)) is >= 0 and int at ? _side.Constants[at] : null;

    private sealed class Host(Func<Stream> open, string? saidBefore) : CheckHost(saidBefore is null ? double.PositiveInfinity : 0)
    {
        private bool _checkedTwice = saidBefore is not null;
        private string _secondOpinion = saidBefore ?? "";

        public override TextWriter Out => TextWriter.Null;

        public override TextWriter Error => TextWriter.Null;

        public override bool WantsReport => false;

        public override string? Setting(string variable) => null;

        public override PartialCheck? Part { get; } = new(open, null);

        // The size only tells whether reading fits into the time, and the time has no limit here.
        public override (Func<Stream> Open, long Bytes)? WholeText => (open, 0);

        public AcceptedExport? Export { get; private set; }

        public string? Reason { get; private set; }

        public override void Problem(string declaration, string reason) => Reason ??= $"{declaration}: {reason}";

        public override void Unreadable(ExportFormatException problem) => Reason ??= problem.Message;

        public override void NoInput(Exception problem) => Reason ??= problem.Message;

        public override void Second(bool confirmed, string said) => (_checkedTwice, _secondOpinion) = (confirmed, said);

        // Whatever the first kernel found is part of the text.
        public override void Disagreement(string? declaration, string reason) => Reason = reason;

        public override void Accepted(ExportFile file, TypeChecker checker, IResourceBudget? budget) => Export = new AcceptedExport(file, checker, _checkedTwice, _secondOpinion);
    }
}
