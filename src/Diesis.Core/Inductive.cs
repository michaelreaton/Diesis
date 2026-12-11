using System;
using System.Collections.Generic;

namespace Diesis;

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
    uint NumNested);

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
    /// Number of leading arguments on the eliminated type former that are parameters rather than
    /// indices. For ordinary and mutual recursors this equals <see cref="NumParams"/>. A compiled
    /// nested auxiliary such as <c>List Tree</c> has one type-former parameter baked into its
    /// major premise even when the specialized recursor itself has no parameters.
    /// </summary>
    public uint MajorTypeParameterCount { get; } = majorTypeParameterCount ?? numParams;

    /// <summary>
    /// The right-hand side of each of this recursor's computation rules, in the order of
    /// <see cref="CtorNames"/>, as Lean states them. Derived by the kernel and used only to
    /// compare with the rules an export states.
    /// </summary>
    public ExprId[] RuleRightHandSides { get; init; } = [];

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

    /// <summary>
    /// Generated mutual-family case layout, keyed by constructor name.
    /// </summary>
    /// <remarks>
    /// A constructor's exported <see cref="ConstructorMeta.Cidx"/> is local to its owning
    /// inductive. Mutual recursors instead share one minor-premise telescope, so reduction needs
    /// this global minor position and the recursor to use for each cross-member hypothesis.
    /// </remarks>
    public Dictionary<int, MutualRecursorCase>? MutualCases { get; init; }

    /// <summary>Index of the major premise within the recursor's argument list.</summary>
    public int MajorPosition => (int)(NumParams + NumMotives + NumMinors + NumIndices);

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

    /// <summary>
    /// Algorithmically derived virtual-mutual cases. When present, exported rule right-hand sides
    /// are retained only as conformance metadata and are never used for reduction.
    /// </summary>
    public CertifiedRecursorCaseSpec[]? CertifiedCases { get; init; }

    /// <summary>Leading arguments on the eliminated type former, including baked-in containers.</summary>
    public uint? MajorTypeParameterCount { get; init; }
}

/// <summary>One certified virtual-mutual iota case for a nested recursor.</summary>
public sealed class CertifiedRecursorCaseSpec(
    NameId constructor,
    uint minorIndex,
    int[] fieldIndices,
    NameId[] targetRecursors)
{
    public NameId Constructor { get; } = constructor;
    public uint MinorIndex { get; } = minorIndex;
    public int[] FieldIndices { get; } = fieldIndices;
    public NameId[] TargetRecursors { get; } = targetRecursors;
}

/// <summary>A type of a family admitted on the exporter's word.</summary>
public sealed class TrustedTypeSpec(NameId name, NameId[] levelParams, ExprId type,
    uint numParams, uint numIndices, bool isRec)
{
    public NameId Name { get; } = name;
    public NameId[] LevelParams { get; } = levelParams;
    public ExprId Type { get; } = type;
    public uint NumParams { get; } = numParams;
    public uint NumIndices { get; } = numIndices;
    public bool IsRec { get; } = isRec;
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
    public NameId OptParam { get; init; }
    public NameId AutoParam { get; init; }
    public NameId OutParam { get; init; }
    public NameId SemiOutParam { get; init; }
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
