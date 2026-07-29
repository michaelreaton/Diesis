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

    /// <summary>Index of the major premise within the recursor's argument list.</summary>
    public int MajorPosition => (int)(NumParams + NumMotives + NumMinors + NumIndices);

    /// <summary>Total arguments the recursor needs before it can reduce.</summary>
    public int Arity => MajorPosition + 1;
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
