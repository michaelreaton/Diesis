// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Load;

/// <summary>Reduction hint attached to a definition.</summary>
internal enum ReducibilityHintKind : byte
{
    Opaque = 0,
    Abbrev = 1,
    Regular = 2,
}

internal readonly record struct ReducibilityHint(ReducibilityHintKind Kind, uint Height)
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

internal enum QuotKind : byte
{
    Type = 0,
    Ctor = 1,
    Lift = 2,
    Ind = 3,
}

public abstract class ExportedDeclaration
{
    private protected ExportedDeclaration(NameId name, NameId[] levelParams)
    {
        Name = name;
        LevelParams = levelParams;
    }

    public NameId Name { get; }
    internal NameId[] LevelParams { get; }

    /// <summary>How many universe parameters it has.</summary>
    public int LevelParameterCount => LevelParams.Length;
}

public sealed class ExportedAxiom : ExportedDeclaration
{
    internal ExportedAxiom(NameId name, NameId[] levelParams, ExprId type, bool isUnsafe)
        : base(name, levelParams)
    {
        (Type, IsUnsafe) = (type, isUnsafe);
    }

    public ExprId Type { get; }
    internal bool IsUnsafe { get; }
}

public sealed class ExportedDefinition : ExportedDeclaration
{
    internal ExportedDefinition(NameId name, NameId[] levelParams, ExprId type, ExprId value, ReducibilityHint hints, DefinitionSafety safety, NameId[] all)
        : base(name, levelParams)
    {
        (Type, Value, Hints, Safety, _all) = (type, value, hints, safety, all);
    }

    private NameId[]? _all;

    // A definition declared by itself, as nearly all are: its list is made when it is asked for.
    internal ExportedDefinition(
        NameId name, NameId[] levelParams, ExprId type, ExprId value, ReducibilityHint hints, DefinitionSafety safety)
        : this(name, levelParams, type, value, hints, safety, null!) { }

    public ExprId Type { get; }
    public ExprId Value { get; }
    internal ReducibilityHint Hints { get; }
    public DefinitionSafety Safety { get; }
    internal NameId[] All => _all ??= [Name];

    /// <summary><see cref="All"/> without keeping a list that had to be made, for one that several threads read.</summary>
    internal NameId[] AllUnkept => _all ?? [Name];
}

public sealed class ExportedTheorem : ExportedDeclaration
{
    internal ExportedTheorem(NameId name, NameId[] levelParams, ExprId type, ExprId value, NameId[] all)
        : base(name, levelParams)
    {
        (Type, Value, _all) = (type, value, all);
    }

    private NameId[]? _all;

    // A theorem declared by itself, as nearly all are: its list is made when it is asked for.
    internal ExportedTheorem(NameId name, NameId[] levelParams, ExprId type, ExprId value)
        : this(name, levelParams, type, value, null!) { }

    public ExprId Type { get; }
    public ExprId Value { get; }
    internal NameId[] All => _all ??= [Name];

    /// <summary><see cref="All"/> without keeping a list that had to be made, for one that several threads read.</summary>
    internal NameId[] AllUnkept => _all ?? [Name];
}

public sealed class ExportedOpaque : ExportedDeclaration
{
    internal ExportedOpaque(NameId name, NameId[] levelParams, ExprId type, ExprId value, bool isUnsafe, NameId[] all)
        : base(name, levelParams)
    {
        (Type, Value, IsUnsafe, All) = (type, value, isUnsafe, all);
    }

    public ExprId Type { get; }
    public ExprId Value { get; }
    internal bool IsUnsafe { get; }
    internal NameId[] All { get; }
}

public sealed class ExportedQuot : ExportedDeclaration
{
    internal ExportedQuot(NameId name, NameId[] levelParams, ExprId type, QuotKind kind)
        : base(name, levelParams)
    {
        (Type, Kind) = (type, kind);
    }

    public ExprId Type { get; }
    internal QuotKind Kind { get; }
}

public sealed class InductiveType
{
    internal InductiveType(NameId name, NameId[] levelParams, ExprId type, uint numParams, uint numIndices,
        NameId[] all, NameId[] ctors, uint numNested, bool isRec, bool isUnsafe, bool isReflexive, InductiveFeatures? features = null)
    {
        (Name, LevelParams, Type, NumParams, NumIndices, All, Ctors) = (name, levelParams, type, numParams, numIndices, all, ctors);
        (NumNested, IsRec, IsUnsafe, IsReflexive, Features) = (numNested, isRec, isUnsafe, isReflexive, features);
    }

    public NameId Name { get; }
    internal NameId[] LevelParams { get; }
    public ExprId Type { get; }
    public uint NumParams { get; }
    public uint NumIndices { get; }
    internal NameId[] All { get; }
    internal NameId[] Ctors { get; }
    internal uint NumNested { get; }
    internal bool IsRec { get; }
    public bool IsUnsafe { get; }
    internal bool IsReflexive { get; }
    internal InductiveFeatures? Features { get; }
}

public sealed class ConstructorInfo
{
    internal ConstructorInfo(NameId name, NameId[] levelParams, ExprId type, NameId induct, uint cidx, uint numParams, uint numFields, bool isUnsafe)
    {
        (Name, LevelParams, Type, Induct, Cidx, NumParams, NumFields, IsUnsafe) = (name, levelParams, type, induct, cidx, numParams, numFields, isUnsafe);
    }

    public NameId Name { get; }
    internal NameId[] LevelParams { get; }
    public ExprId Type { get; }
    internal NameId Induct { get; }
    internal uint Cidx { get; }
    internal uint NumParams { get; }
    internal uint NumFields { get; }
    internal bool IsUnsafe { get; }
}

internal readonly record struct RecursorRule(NameId Ctor, uint NFields, ExprId Rhs);

internal sealed class RecursorInfo(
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
public sealed class ExportedInductive : ExportedDeclaration
{
    internal ExportedInductive(InductiveType[] types, ConstructorInfo[] ctors, RecursorInfo[] recs)
        : base(types.Length > 0 ? types[0].Name : NameId.Anonymous, types.Length > 0 ? types[0].LevelParams : [])
    {
        (Types, Ctors, Recs) = (types, ctors, recs);
    }

    internal InductiveType[] Types { get; }
    internal ConstructorInfo[] Ctors { get; }
    internal RecursorInfo[] Recs { get; }

    /// <summary>The types that are declared together.</summary>
    public ReadOnlySpan<InductiveType> Members => Types;

    /// <summary>The constructors of all of them.</summary>
    public ReadOnlySpan<ConstructorInfo> Constructors => Ctors;
}

/// <summary>Provenance recorded in the export file's leading metadata record.</summary>
internal sealed record ExportMetadata(
    string ExporterName,
    string ExporterVersion,
    string FormatVersion,
    string LeanVersion,
    string LeanGitHash);

/// <summary>The result of reading an export file.</summary>
public sealed class ExportFile
{
    internal ExportFile(ExportMetadata metadata, NameTable names, LevelArena levels, ExprArena exprs, List<ExportedDeclaration> declarations)
    {
        (Metadata, Names, Levels, Exprs, Declarations) = (metadata, names, levels, exprs, declarations);
    }

    internal ExportMetadata Metadata { get; }
    public NameTable Names { get; }
    internal LevelArena Levels { get; }
    public ExprArena Exprs { get; }
    internal List<ExportedDeclaration> Declarations { get; }

    /// <summary>The version of Lean that wrote the file.</summary>
    public string LeanVersion => Metadata.LeanVersion;

    /// <summary>How many declarations it has.</summary>
    public int Count => Declarations.Count;

    /// <summary>A declaration by its place in the file.</summary>
    public ExportedDeclaration this[int place] => Declarations[place];
}
