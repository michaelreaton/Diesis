// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.IO;
using Diesis.Cli;
using Diesis.Cli.Compare;
using Diesis.Cli.Session;
using Diesis.Load;

namespace Diesis.Kernel;

/// <summary>One call of <see cref="ProofChecker.Check"/>, as the driver sees it.</summary>
/// <remarks>
/// Everything a caller gets is text copied out of the export, so a result keeps neither the
/// file's terms nor the checker alive.
/// </remarks>
internal sealed class LibraryHost(string[] names, bool keepBase = false) : CheckHost
{
    public override TextWriter Out => TextWriter.Null;

    public override TextWriter Error => TextWriter.Null;

    public override bool WantsReport => false;

    public override string? Setting(string variable) => null;

    /// <summary>Whether a second kernel confirmed the verdict, and what it said or why it said nothing.</summary>
    public bool CheckedTwice { get; private set; }

    public string SecondOpinion { get; private set; } = "";

    public override CheckCancellation Stop { get; } = new();

    public bool WasAccepted { get; private set; }

    /// <summary>What was checked, ready for more, if the caller asked to keep it.</summary>
    public CheckedBase? Kept { get; private set; }

    public string? Reason { get; private set; }

    public string? FailedDeclaration { get; private set; }

    public Exception? InputFailure { get; private set; }

    public IReadOnlyList<AxiomInfo> Axioms { get; private set; } = [];

    /// <summary>The declarations that were asked for by name.</summary>
    public IReadOnlyDictionary<string, DeclarationInfo> Declarations { get; private set; } = new Dictionary<string, DeclarationInfo>();

    /// <summary>How many declarations the accepted file has, asked for or not.</summary>
    public int DeclarationCount { get; private set; }

    // The first one decides. A declined file has its first unfinished declaration before every
    // failure, since a failure before that one would have rejected it.
    public override void Problem(string declaration, string reason)
    {
        if (Reason is not null) return;
        FailedDeclaration = declaration;
        Reason = reason;
    }

    public override void Second(bool confirmed, string said) => (CheckedTwice, SecondOpinion) = (confirmed, said);

    // Whatever the first kernel found is part of the text.
    public override void Disagreement(string? declaration, string reason)
        => (FailedDeclaration, Reason, SecondOpinion) = (declaration, reason, reason);

    public override void Unreadable(ExportFormatException problem) => Reason = problem.Message;

    public override void NoInput(Exception problem) => InputFailure = problem;

    public override void Accepted(ExportFile file, TypeChecker checker, IResourceBudget? budget)
    {
        var statements = new StatementFingerprints(file);
        var axioms = new Dictionary<int, AxiomInfo>();
        foreach (ExportedDeclaration declaration in file.Declarations)
        {
            if (declaration is not ExportedAxiom axiom) continue;
            budget?.Check("reading the axioms", axioms.Count);
            ThrowIfStopped();
            string name = LeanName.Format(file.Names, axiom.Name);
            Fingerprint statement = StatementOf(axiom.Name);
            axioms.Add(axiom.Name.Value, new AxiomInfo(name, statement.ToHex(),
                StandardAxioms.IsStandard(name) && statement == StandardAxioms.Statement(name)));
        }

        var declarations = new Dictionary<string, DeclarationInfo>();
        if (names.Length > 0)
        {
            var dependencies = new AxiomDependencies(checker.Environment, file.Exprs, AxiomDependencies.ConstructorsOf(file));
            foreach (string text in names)
            {
                budget?.Check("following dependencies", declarations.Count);
                ThrowIfStopped();
                if (!LeanName.TryParse(file.Names, text, out NameId id) || checker.Environment.Find(id) is not { } info) continue;
                var used = new List<AxiomInfo>();
                foreach (NameId axiom in dependencies.Of(id)) used.Add(axioms[axiom.Value]);
                declarations[text] = new DeclarationInfo(LeanName.Format(file.Names, id), KindOf(info.Kind),
                    StatementOf(id).ToHex(), Sorted(used));
            }
        }

        Fingerprint StatementOf(NameId name)
            => statements.Of(name) ?? throw new InvalidOperationException("An accepted constant is not in its file.");

        Axioms = Sorted([.. axioms.Values]);
        Declarations = declarations.AsReadOnly();
        DeclarationCount = file.Declarations.Count;
        if (keepBase) Kept = new CheckedBase(file, checker, ThrowIfStopped);
        WasAccepted = true;
    }

    internal static ReadOnlyCollection<AxiomInfo> Sorted(List<AxiomInfo> axioms)
    {
        axioms.Sort(static (x, y) => string.CompareOrdinal(x.Name, y.Name));
        return axioms.AsReadOnly();
    }

    internal static DeclarationKind KindOf(ConstantKind kind) => kind switch
    {
        ConstantKind.Axiom => DeclarationKind.Axiom,
        ConstantKind.Definition => DeclarationKind.Definition,
        ConstantKind.Theorem => DeclarationKind.Theorem,
        ConstantKind.Opaque => DeclarationKind.Opaque,
        ConstantKind.Quot => DeclarationKind.Quotient,
        ConstantKind.Inductive => DeclarationKind.Inductive,
        ConstantKind.Constructor => DeclarationKind.Constructor,
        ConstantKind.Recursor => DeclarationKind.Recursor,
        _ => throw new InvalidOperationException($"Unknown kind {kind}."),
    };
}
