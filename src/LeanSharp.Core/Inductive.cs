using System;
using System.Collections.Generic;

namespace LeanSharp;

/// <summary>A constructor as declared, before checking.</summary>
public sealed class ConstructorDecl(NameId name, ExprId type)
{
    public NameId Name { get; } = name;
    public ExprId Type { get; } = type;
}

/// <summary>An inductive family as declared, before checking.</summary>
public sealed class InductiveDecl(
    NameId name,
    NameId[] levelParams,
    ExprId type,
    uint numParams,
    uint numIndices,
    ConstructorDecl[] ctors)
{
    public NameId Name { get; } = name;
    public NameId[] LevelParams { get; } = levelParams;
    public ExprId Type { get; } = type;
    public uint NumParams { get; } = numParams;
    public uint NumIndices { get; } = numIndices;
    public ConstructorDecl[] Ctors { get; } = ctors;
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

/// <summary>
/// What the kernel needs to perform iota reduction for a recursor.
/// </summary>
/// <remarks>
/// The reduct is built algorithmically at reduction time rather than stored as a term per
/// rule. The two are equivalent, and computing it keeps a single description of the
/// eliminator instead of one for generation and another for reduction that could drift.
/// </remarks>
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
    bool isK)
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
    /// Reduction rules as supplied by the exporter, keyed by constructor name.
    /// </summary>
    /// <remarks>
    /// When present these are used in place of constructing induction hypotheses. For a
    /// nested inductive the hypotheses are not a simple re-application of the recursor —
    /// they range over the auxiliary types the nesting compiles to — so computing them
    /// requires performing that compilation. The exported right-hand side already encodes
    /// the answer, and using it is what lets a nested family reduce at all.
    ///
    /// A recursor admitted this way is <em>trusted rather than derived</em>, and the
    /// constants carrying it are reported in axiom closures so that the distinction is
    /// visible to anyone reading a proof's dependencies.
    /// </remarks>
    public Dictionary<int, (uint NFields, ExprId Rhs)>? Rules { get; init; }

    /// <summary>Index of the major premise within the recursor's argument list.</summary>
    public int MajorPosition => (int)(NumParams + NumMotives + NumMinors + NumIndices);

    /// <summary>Total arguments the recursor needs before it can reduce.</summary>
    public int Arity => MajorPosition + 1;
}

/// <summary>A constructor of a family admitted on the exporter's word.</summary>
public sealed class TrustedCtorSpec(NameId name, NameId[] levelParams, ExprId type,
    NameId inductiveName, uint cidx, uint numParams, uint numFields)
{
    public NameId Name { get; } = name;
    public NameId[] LevelParams { get; } = levelParams;
    public ExprId Type { get; } = type;
    public NameId InductiveName { get; } = inductiveName;
    public uint Cidx { get; } = cidx;
    public uint NumParams { get; } = numParams;
    public uint NumFields { get; } = numFields;
}

/// <summary>A recursor of a family admitted on the exporter's word, with its reduction rules.</summary>
public sealed class TrustedRecSpec(NameId name, NameId[] levelParams, ExprId type,
    NameId inductiveName, uint numParams, uint numIndices, uint numMotives, uint numMinors,
    (NameId Ctor, uint NFields, ExprId Rhs)[] rules, bool isK)
{
    public NameId Name { get; } = name;
    public NameId[] LevelParams { get; } = levelParams;
    public ExprId Type { get; } = type;
    public NameId InductiveName { get; } = inductiveName;
    public uint NumParams { get; } = numParams;
    public uint NumIndices { get; } = numIndices;
    public uint NumMotives { get; } = numMotives;
    public uint NumMinors { get; } = numMinors;
    public (NameId Ctor, uint NFields, ExprId Rhs)[] Rules { get; } = rules;
    public bool IsK { get; } = isK;
}

/// <summary>A type of a family admitted on the exporter's word.</summary>
public sealed class TrustedTypeSpec(NameId name, NameId[] levelParams, ExprId type,
    uint numParams, uint numIndices)
{
    public NameId Name { get; } = name;
    public NameId[] LevelParams { get; } = levelParams;
    public ExprId Type { get; } = type;
    public uint NumParams { get; } = numParams;
    public uint NumIndices { get; } = numIndices;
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
}
