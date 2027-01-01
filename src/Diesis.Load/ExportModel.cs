// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Load;

/// <summary>Reduction hint attached to a definition.</summary>
public enum ReducibilityHintKind : byte
{
    Opaque = 0,
    Abbrev = 1,
    Regular = 2,
}

public readonly record struct ReducibilityHint(ReducibilityHintKind Kind, uint Height)
{
    public static readonly ReducibilityHint Opaque = new(ReducibilityHintKind.Opaque, 0);
    public static readonly ReducibilityHint Abbrev = new(ReducibilityHintKind.Abbrev, 0);
    public static ReducibilityHint Regular(uint height) => new(ReducibilityHintKind.Regular, height);
}

public enum DefinitionSafety : byte
{
    Safe = 0,
    Unsafe = 1,
    Partial = 2,
}

public enum QuotKind : byte
{
    Type = 0,
    Ctor = 1,
    Lift = 2,
    Ind = 3,
}

public abstract class ExportedDeclaration
{
    protected ExportedDeclaration(NameId name, NameId[] levelParams)
    {
        Name = name;
        LevelParams = levelParams;
    }

    public NameId Name { get; }
    public NameId[] LevelParams { get; }

    /// <summary>How many universe parameters it has.</summary>
    public int LevelParameterCount => LevelParams.Length;
}

public sealed class ExportedAxiom(NameId name, NameId[] levelParams, ExprId type, bool isUnsafe)
    : ExportedDeclaration(name, levelParams)
{
    public ExprId Type { get; } = type;
    public bool IsUnsafe { get; } = isUnsafe;
}

public sealed class ExportedDefinition(
    NameId name, NameId[] levelParams, ExprId type, ExprId value,
    ReducibilityHint hints, DefinitionSafety safety, NameId[] all)
    : ExportedDeclaration(name, levelParams)
{
    private NameId[]? _all = all;

    // A definition declared by itself, as nearly all are: its list is made when it is asked for.
    internal ExportedDefinition(
        NameId name, NameId[] levelParams, ExprId type, ExprId value, ReducibilityHint hints, DefinitionSafety safety)
        : this(name, levelParams, type, value, hints, safety, null!) { }

    public ExprId Type { get; } = type;
    public ExprId Value { get; } = value;
    public ReducibilityHint Hints { get; } = hints;
    public DefinitionSafety Safety { get; } = safety;
    public NameId[] All => _all ??= [Name];

    /// <summary><see cref="All"/> without keeping a list that had to be made, for one that several threads read.</summary>
    internal NameId[] AllUnkept => _all ?? [Name];
}

public sealed class ExportedTheorem(
    NameId name, NameId[] levelParams, ExprId type, ExprId value, NameId[] all)
    : ExportedDeclaration(name, levelParams)
{
    private NameId[]? _all = all;

    // A theorem declared by itself, as nearly all are: its list is made when it is asked for.
    internal ExportedTheorem(NameId name, NameId[] levelParams, ExprId type, ExprId value)
        : this(name, levelParams, type, value, null!) { }

    public ExprId Type { get; } = type;
    public ExprId Value { get; } = value;
    public NameId[] All => _all ??= [Name];

    /// <summary><see cref="All"/> without keeping a list that had to be made, for one that several threads read.</summary>
    internal NameId[] AllUnkept => _all ?? [Name];
}

public sealed class ExportedOpaque(
    NameId name, NameId[] levelParams, ExprId type, ExprId value, bool isUnsafe, NameId[] all)
    : ExportedDeclaration(name, levelParams)
{
    public ExprId Type { get; } = type;
    public ExprId Value { get; } = value;
    public bool IsUnsafe { get; } = isUnsafe;
    public NameId[] All { get; } = all;
}

public sealed class ExportedQuot(NameId name, NameId[] levelParams, ExprId type, QuotKind kind)
    : ExportedDeclaration(name, levelParams)
{
    public ExprId Type { get; } = type;
    public QuotKind Kind { get; } = kind;
}

public sealed class InductiveType(
    NameId name, NameId[] levelParams, ExprId type, uint numParams, uint numIndices,
    NameId[] all, NameId[] ctors, uint numNested, bool isRec, bool isUnsafe, bool isReflexive, InductiveFeatures? features = null)
{
    public NameId Name { get; } = name;
    public NameId[] LevelParams { get; } = levelParams;
    public ExprId Type { get; } = type;
    public uint NumParams { get; } = numParams;
    public uint NumIndices { get; } = numIndices;
    public NameId[] All { get; } = all;
    public NameId[] Ctors { get; } = ctors;
    public uint NumNested { get; } = numNested;
    public bool IsRec { get; } = isRec;
    public bool IsUnsafe { get; } = isUnsafe;
    public bool IsReflexive { get; } = isReflexive;
    public InductiveFeatures? Features { get; } = features;
}

public sealed class ConstructorInfo(
    NameId name, NameId[] levelParams, ExprId type, NameId induct,
    uint cidx, uint numParams, uint numFields, bool isUnsafe)
{
    public NameId Name { get; } = name;
    public NameId[] LevelParams { get; } = levelParams;
    public ExprId Type { get; } = type;
    public NameId Induct { get; } = induct;
    public uint Cidx { get; } = cidx;
    public uint NumParams { get; } = numParams;
    public uint NumFields { get; } = numFields;
    public bool IsUnsafe { get; } = isUnsafe;
}

public readonly record struct RecursorRule(NameId Ctor, uint NFields, ExprId Rhs);

public sealed class RecursorInfo(
    NameId name, NameId[] levelParams, ExprId type, NameId[] all,
    uint numParams, uint numIndices, uint numMotives, uint numMinors,
    RecursorRule[] rules, bool k, bool isUnsafe)
{
    public NameId Name { get; } = name;
    public NameId[] LevelParams { get; } = levelParams;
    public ExprId Type { get; } = type;
    public NameId[] All { get; } = all;
    public uint NumParams { get; } = numParams;
    public uint NumIndices { get; } = numIndices;
    public uint NumMotives { get; } = numMotives;
    public uint NumMinors { get; } = numMinors;
    public RecursorRule[] Rules { get; } = rules;
    public bool K { get; } = k;
    public bool IsUnsafe { get; } = isUnsafe;
}

/// <summary>
/// A (possibly mutual) inductive family, together with its constructors and the recursors
/// the exporter generated for it.
/// </summary>
/// <remarks>
/// The recursors are the interesting part. Because generation is deterministic, a checker
/// can regenerate them from the inductive specification and compare against these, which is
/// a free exact-match test covering every inductive in a library including the nested ones —
/// the hardest code in the kernel.
/// </remarks>
public sealed class ExportedInductive(InductiveType[] types, ConstructorInfo[] ctors, RecursorInfo[] recs)
    : ExportedDeclaration(types.Length > 0 ? types[0].Name : NameId.Anonymous,
                          types.Length > 0 ? types[0].LevelParams : [])
{
    public InductiveType[] Types { get; } = types;
    public ConstructorInfo[] Ctors { get; } = ctors;
    public RecursorInfo[] Recs { get; } = recs;

    /// <summary>The types that are declared together.</summary>
    public ReadOnlySpan<InductiveType> Members => Types;

    /// <summary>The constructors of all of them.</summary>
    public ReadOnlySpan<ConstructorInfo> Constructors => Ctors;
}

/// <summary>Provenance recorded in the export file's leading metadata record.</summary>
public sealed record ExportMetadata(
    string ExporterName,
    string ExporterVersion,
    string FormatVersion,
    string LeanVersion,
    string LeanGitHash);

/// <summary>The result of reading an export file.</summary>
public sealed class ExportFile(
    ExportMetadata metadata,
    NameTable names,
    LevelArena levels,
    ExprArena exprs,
    List<ExportedDeclaration> declarations)
{
    public ExportMetadata Metadata { get; } = metadata;
    public NameTable Names { get; } = names;
    public LevelArena Levels { get; } = levels;
    public ExprArena Exprs { get; } = exprs;
    public List<ExportedDeclaration> Declarations { get; } = declarations;

    /// <summary>The version of Lean that wrote the file.</summary>
    public string LeanVersion => Metadata.LeanVersion;

    /// <summary>How many declarations it has.</summary>
    public int Count => Declarations.Count;

    /// <summary>A declaration by its place in the file.</summary>
    public ExportedDeclaration this[int place] => Declarations[place];
}
