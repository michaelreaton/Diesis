// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Kernel;

/// <summary>What the kernel says about a whole file.</summary>
public enum CheckVerdict
{
    /// <summary>
    /// No verdict. The kernel neither vouches for the file nor condemns it: it is for another
    /// Lean version, or the check ran out of stack or memory. Treat it as not verified.
    /// </summary>
    Declined = 0,

    /// <summary>A declaration is not valid, or the file is not a well-formed export.</summary>
    Rejected = 1,

    /// <summary>
    /// Every declaration in the file was checked. This does not say which theorems the file
    /// contains or which axioms they rest on: see <see cref="CheckResult.Declarations"/>. A file
    /// without a declaration is accepted too, and <see cref="CheckResult.Reason"/> says so.
    /// </summary>
    Accepted = 2,
}

/// <summary>The answer to one check.</summary>
public sealed class CheckResult
{
    internal CheckResult(
        CheckVerdict verdict, string reason, string? failedDeclaration, bool checkedTwice, string secondOpinion,
        IReadOnlyList<AxiomInfo> axioms, IReadOnlyDictionary<string, DeclarationInfo> declarations)
    {
        Verdict = verdict;
        Reason = reason;
        FailedDeclaration = failedDeclaration;
        CheckedTwice = checkedTwice;
        SecondOpinion = secondOpinion;
        Axioms = axioms;
        Declarations = declarations;
    }

    /// <summary>What the kernel says about the file.</summary>
    public CheckVerdict Verdict { get; }

    /// <summary>
    /// Why, in one or more English sentences for a person to read. The wording can change between
    /// versions, and it can quote text from the file.
    /// </summary>
    public string Reason { get; }

    /// <summary>
    /// The first declaration that was rejected or could not be finished. Null when the file was
    /// accepted, or when no single declaration is the cause.
    /// </summary>
    public string? FailedDeclaration { get; }

    /// <summary>
    /// Whether a second kernel, which shares no code with the first, checked the whole file and came to
    /// the same verdict. It is not asked about large files. If the two contradict each other, the verdict
    /// is <see cref="CheckVerdict.Declined"/>. It is not asked about a question to a <see cref="ProofSession"/>,
    /// so this is false there.
    /// </summary>
    public bool CheckedTwice { get; }

    /// <summary>What the second kernel said, or why it said nothing, for a person to read. Can be empty.</summary>
    public string SecondOpinion { get; }

    /// <summary>
    /// For a question to a <see cref="ProofSession"/>: every axiom that anything it declares
    /// rests on, those of the base included. For a whole file: the axioms the file declares, in ordinal order of their names. Empty unless the file was accepted. A
    /// theorem of the file need not rest on all of them.
    /// </summary>
    public IReadOnlyList<AxiomInfo> Axioms { get; }

    /// <summary>
    /// What <see cref="CheckOptions.Names"/> asked for, under the text it was asked by. A name
    /// the file does not declare is not in it. For a question to a <see cref="ProofSession"/>
    /// also everything it declares, under its name. Empty unless the file was accepted.
    /// </summary>
    public IReadOnlyDictionary<string, DeclarationInfo> Declarations { get; }
}

/// <summary>An axiom that an accepted file declares.</summary>
public sealed class AxiomInfo
{
    internal AxiomInfo(string name, string statement, bool isStandard)
    {
        Name = name;
        Statement = statement;
        IsStandard = isStandard;
    }

    /// <summary>Its name.</summary>
    public string Name { get; }

    /// <summary>The fingerprint of what it states, as in <see cref="DeclarationInfo.Statement"/>.</summary>
    public string Statement { get; }

    /// <summary>
    /// Whether it is one of Lean's three standard axioms, <c>propext</c>, <c>Quot.sound</c> and
    /// <c>Classical.choice</c>, and states what Lean's own does. A file can declare an axiom of
    /// the same name that states something else, for example <c>False</c>. That one is not standard.
    /// </summary>
    public bool IsStandard { get; }
}

/// <summary>A declaration of an accepted file that the caller asked for.</summary>
public sealed class DeclarationInfo
{
    internal DeclarationInfo(string name, DeclarationKind kind, string statement, IReadOnlyList<AxiomInfo> axioms)
    {
        Name = name;
        Kind = kind;
        Statement = statement;
        Axioms = axioms;
    }

    /// <summary>Its name.</summary>
    public string Name { get; }

    /// <summary>What it is. Only <see cref="DeclarationKind.Theorem"/> is a proved proposition.</summary>
    public DeclarationKind Kind { get; }

    /// <summary>
    /// A SHA-256 fingerprint, in 64 hexadecimal digits, of its type and of every declaration the
    /// type depends on. Compare it with the fingerprint from a trusted copy to know that
    /// a theorem states what it should. It is the <c>statement</c> of the command-line report.
    /// </summary>
    public string Statement { get; }

    /// <summary>
    /// Whether it is a theorem that rests on no axiom but Lean's three standard ones. A theorem
    /// whose proof is unfinished, anywhere below it, is not proved, and neither is a definition.
    /// </summary>
    /// <remarks>
    /// This speaks about the proof, not about what is proved. Read the statement, or compare
    /// <see cref="Statement"/>.
    /// </remarks>
    public bool IsProved
    {
        get
        {
            if (Kind != DeclarationKind.Theorem) return false;
            foreach (AxiomInfo axiom in Axioms)
                if (!axiom.IsStandard) return false;
            return true;
        }
    }

    /// <summary>
    /// The axioms it rests on, directly or through anything it uses, in ordinal order of their
    /// names. An unfinished proof rests on <c>sorryAx</c>.
    /// </summary>
    public IReadOnlyList<AxiomInfo> Axioms { get; }
}

/// <summary>The kinds of declaration in a Lean file.</summary>
public enum DeclarationKind
{
    /// <summary>A statement assumed without proof.</summary>
    Axiom,

    /// <summary>A definition.</summary>
    Definition,

    /// <summary>A proposition with its proof.</summary>
    Theorem,

    /// <summary>A definition whose value the kernel does not unfold.</summary>
    Opaque,

    /// <summary>One of the four constants of quotient types.</summary>
    Quotient,

    /// <summary>An inductive type.</summary>
    Inductive,

    /// <summary>A constructor of an inductive type.</summary>
    Constructor,

    /// <summary>The recursor of an inductive type.</summary>
    Recursor,
}
