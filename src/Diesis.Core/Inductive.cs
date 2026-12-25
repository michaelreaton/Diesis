// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis;

/// <summary>A constructor as declared, before checking.</summary>
public sealed class ConstructorDecl(NameId name, ExprId type)
{
    public NameId Name { get; } = name;
    public ExprId Type { get; } = type;
}

/// <summary>The explicit choices of rules in a format 3.2 export. Validated during admission.</summary>
public readonly record struct InductiveFeatures(
    bool Impredicative, bool K, bool Projections, bool Eta, bool LargeElim);

/// <summary>An inductive family as declared, before checking.</summary>
public sealed class InductiveDecl(
    NameId name,
    NameId[] levelParams,
    ExprId type,
    uint numParams,
    uint numIndices,
    ConstructorDecl[] ctors, InductiveFeatures? features = null)
{
    public NameId Name { get; } = name;
    public NameId[] LevelParams { get; } = levelParams;
    public ExprId Type { get; } = type;
    public uint NumParams { get; } = numParams;
    public uint NumIndices { get; } = numIndices;
    public ConstructorDecl[] Ctors { get; } = ctors;
    public InductiveFeatures? Features { get; } = features;
}

/// <summary>
/// The recursor a caller will compare with the one derived. The kernel derives its own whatever
/// this says. Where a term it makes is, node for node, one that is already here, it uses that
/// one instead of a second copy, so that the comparison finds one term and not two equal ones.
/// </summary>
public sealed class StatedRecursor(ExprId type, ExprId[] rules)
{
    public ExprId Type { get; } = type;
    public ExprId[] Rules { get; } = rules;
}

/// <summary>What the kernel remembers about a constructor after checking.</summary>
public sealed class ConstructorMeta(NameId name, NameId inductiveName, uint cidx, uint numParams, uint numFields)
{
    public NameId Name { get; } = name;
    public NameId InductiveName { get; } = inductiveName;

    /// <summary>Position among the inductive's constructors.</summary>
    public uint Cidx { get; } = cidx;

    public uint NumParams { get; } = numParams;

    /// <summary>Arguments after the parameters.</summary>
    public uint NumFields { get; } = numFields;
}

/// <summary>What the kernel records about an inductive type once it has checked it.</summary>
/// <param name="All">The types declared together with it, itself included, in order.</param>
/// <param name="Constructors">Its constructors, in order.</param>
/// <param name="NumNested">
/// How many auxiliary members its family had: one for each distinct way the family occurs
/// inside another inductive.
/// </param>
public sealed record InductiveMeta(
    NameId Name,
    NameId[] LevelParams,
    uint NumParams,
    uint NumIndices,
    NameId[] All,
    NameId[] Constructors,
    uint NumNested, InductiveFeatures? Features = null)
{
    /// <summary>
    /// Whether a constructor of the family has a field whose type, as written, mentions a type
    /// of the family: Lean's <c>is_rec</c>.
    /// </summary>
    public bool IsRecursive { get; init; }
}

/// <summary>
/// What the kernel needs to perform iota reduction for a recursor.
/// </summary>
/// <remarks>
/// The reduct is built algorithmically at reduction time rather than stored as a term per
/// rule. The two are equivalent, and computing it keeps a single description of the
/// eliminator instead of one for generation and another for reduction that could drift.
/// </remarks>
/// <summary>What the universe of an inductive type says about whether its values are proofs.</summary>
internal enum ProofMajor : byte
{
    Never,

    /// <summary>It depends on the universe the type is used at.</summary>
    AtSomeUniverses,
    Always,
}

public sealed class RecursorMeta(
    NameId name,
    NameId inductiveName,
    uint numParams,
    uint numIndices,
    uint numMotives,
    uint numMinors,
    NameId[] ctorNames,
    uint[] ctorFieldCounts,
    int[][] recursiveFields,
    bool isK,
    uint? majorTypeParameterCount = null)
{
    public NameId Name { get; } = name;
    public NameId InductiveName { get; } = inductiveName;
    public uint NumParams { get; } = numParams;
    public uint NumIndices { get; } = numIndices;
    public uint NumMotives { get; } = numMotives;
    public uint NumMinors { get; } = numMinors;
    public NameId[] CtorNames { get; } = ctorNames;
    public uint[] CtorFieldCounts { get; } = ctorFieldCounts;

    /// <summary>Positions, within each constructor's fields, that recurse on the inductive.</summary>
    public int[][] RecursiveFields { get; } = recursiveFields;

    /// <summary>Whether this recursor eliminates by the subsingleton rule.</summary>
    public bool IsK { get; } = isK;

    /// <summary>
    /// Number of fields for a nonrecursive, unindexed structure admitting elimination
    /// into every sort. Zero disables the constant-minor rule, including for K. It is zero as well
    /// for a type that can be a proposition where the kernel leaves a proof whole (Lean 4.36).
    /// </summary>
    public int ConstantMinorArity { get; internal init; }

    /// <summary>
    /// Whether the major premise is a proof that stays as it is written
    /// (<see cref="LeanProfile.ProofMajorsAsWritten"/>).
    /// </summary>
    internal ProofMajor WrittenProof { get; init; }

    /// <summary>
    /// Whether a proof given as the major premise is taken apart into its projections: the type is
    /// a structure with eta, and the recursor eliminates into every sort. This excludes Exists.
    /// </summary>
    internal bool TakesProofsApart { get; init; }

    // Eta would supply projections for these binders. When beta discards them all,
    // neither the projections nor the head of the major are needed. A body with
    // outer bound variables also takes the ordinary path, so no shifting is needed.
    internal bool TryConstantMinor(ExprArena arena, ExprId minor, out ExprId body)
    {
        body = minor;
        if (ConstantMinorArity == 0) return false;
        for (int i = 0; i < ConstantMinorArity; i++)
        {
            if (arena.Kind(body) != ExprKind.Lam) return false;
            body = arena.BindingBody(body);
        }
        return arena.LooseBVars(body) == 0;
    }

    /// <summary>
    /// Number of leading arguments on the eliminated type former that are parameters rather than
    /// indices. For the members declared by name this equals <see cref="NumParams"/>. For the
    /// member that stands for a nested occurrence such as <c>List Tree</c> it is the container's
    /// parameter count, here one (<c>Tree</c>), whatever the family's own parameter count is.
    /// </summary>
    public uint MajorTypeParameterCount { get; } = majorTypeParameterCount ?? numParams;

    /// <summary>
    /// The right-hand side of each of this recursor's computation rules, in the order of
    /// <see cref="CtorNames"/>, as Lean states them. Derived by the kernel. The value kernel
    /// reduces with them, and the driver compares them with the rules an export states.
    /// </summary>
    public ExprId[] RuleRightHandSides { get; init; } = [];

    /// <summary>
    /// Generated mutual-family case layout, keyed by constructor name.
    /// </summary>
    /// <remarks>
    /// A constructor's <see cref="ConstructorMeta.Cidx"/> is local to its owning inductive. Mutual recursors instead share one minor-premise telescope, so reduction needs
    /// this global minor position and the recursor to use for each cross-member hypothesis.
    /// </remarks>
    public Dictionary<int, MutualRecursorCase>? MutualCases { get; init; }

    /// <summary>Index of the major premise within the recursor's argument list.</summary>
#if DIESIS_V5
    // Stored rather than summed on each read: the sum of four getters was
    // too large to inline once a big reducer had spent its inlining budget,
    // and TryReduceRec called it out of line at eight sites.
    public int MajorPosition { get; } = (int)(numParams + numMotives + numMinors + numIndices);
#else
    public int MajorPosition => (int)(NumParams + NumMotives + NumMinors + NumIndices);
#endif

    /// <summary>Total arguments the recursor needs before it can reduce.</summary>
    public int Arity => MajorPosition + 1;
}

/// <summary>One constructor's position and recursive calls in a generated mutual recursor.</summary>
public sealed class MutualRecursorCase(uint minorIndex, int[] fieldIndices, NameId[] targetRecursors)
{
    public uint MinorIndex { get; } = minorIndex;
    public int[] FieldIndices { get; } = fieldIndices;
    public NameId[] TargetRecursors { get; } = targetRecursors;
}

/// <summary>
/// Raised when an inductive declaration is malformed or unsound.
/// </summary>
/// <remarks>
/// Carries a code so the unsoundness corpus can assert <em>which</em> check rejected a
/// definition. A coincidental rejection masks a missing check, and for positivity in
/// particular that difference is the difference between a sound kernel and one that admits
/// a proof of False.
/// </remarks>
public sealed class InductiveException(InductiveErrorCode code, string message)
    : Exception($"{code}: {message}")
{
    public InductiveErrorCode Code { get; } = code;
}

public enum InductiveErrorCode
{
    /// <summary>The type former's telescope is too short for its declared parameters and indices.</summary>
    BadTelescope,

    /// <summary>The type former does not end in a universe.</summary>
    NotASort,

    /// <summary>A constructor's parameter prefix does not match the inductive's.</summary>
    ParameterMismatch,

    /// <summary>A constructor does not conclude in the inductive being declared.</summary>
    BadConclusion,

    /// <summary>The inductive occurs to the left of an arrow in a constructor argument.</summary>
    NotStrictlyPositive,

    /// <summary>A constructor argument lives in a universe larger than the declared one.</summary>
    UniverseTooLarge,

    /// <summary>Elimination into a larger universe than the inductive permits.</summary>
    BadElimination,

    /// <summary>
    /// The record describing a family contradicts itself: a constructor nobody owns, a member
    /// list that is not the family, a recursor that is not one the family has.
    /// </summary>
    MalformedRecord,

    /// <summary>A recursor the record states is not the one the kernel derives.</summary>
    RecursorMismatch,

    /// <summary>
    /// A constructor type mentions a type being declared without applying it to the
    /// declaration's own parameters and universe parameters.
    /// </summary>
    NonUniformOccurrence,
}

/// <summary>
/// An open admission of inductive declarations: what the kernel admits while it is open is
/// withdrawn again when it is disposed, unless it was committed.
/// </summary>
/// <remarks>Opened by <see cref="TypeChecker.OpenAdmission"/>. Admissions nest.</remarks>
public sealed class InductiveAdmission : IDisposable
{
    private readonly TypeChecker _checker;
    private readonly int _mark;
    private bool _committed;
    private bool _closed;

    internal InductiveAdmission(TypeChecker checker, int mark)
    {
        _checker = checker;
        _mark = mark;
    }

    /// <summary>Keeps what was admitted.</summary>
    public void Commit() => _committed = true;

    public void Dispose()
    {
        if (_closed) return;
        _closed = true;
        _checker.CloseAdmission(_mark, _committed);
    }
}

/// <summary>
/// The names of Lean's type annotation gadgets: <c>optParam</c>, <c>autoParam</c>,
/// <c>outParam</c> and <c>semiOutParam</c>.
/// </summary>
public sealed class TypeAnnotationNames
{
    public NameId OptParam { get; init; } = NameId.None;
    public NameId AutoParam { get; init; } = NameId.None;
    public NameId OutParam { get; init; } = NameId.None;
    public NameId SemiOutParam { get; init; } = NameId.None;
}

/// <summary>Which of the four quotient constants a declaration is.</summary>
public enum QuotConstant : byte
{
    Type = 0,
    Mk = 1,
    Lift = 2,
    Ind = 3,
}

/// <summary>
/// The fixed names of the quotient constants and of the equality they are stated with,
/// supplied by the caller because the kernel carries no name table.
/// </summary>
public sealed record QuotNames(NameId Quot, NameId Mk, NameId Lift, NameId Ind, NameId Eq, NameId EqRefl);
