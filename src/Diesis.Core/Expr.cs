// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.InteropServices;

namespace Diesis;

public enum ExprKind : byte
{
    /// <summary>Bound variable. A = de Bruijn index.</summary>
    BVar = 0,

    /// <summary>Free variable in a local context. A = free-variable id.</summary>
    FVar = 1,

    /// <summary>Metavariable. A = id. Must never reach AddDeclaration.</summary>
    MVar = 2,

    /// <summary>A universe. A = LevelId.</summary>
    Sort = 3,

    /// <summary>Constant. A = NameId, B = index into the level-list table.</summary>
    Const = 4,

    /// <summary>Application. A = function, B = argument, C = the non-application head.</summary>
    App = 5,

    /// <summary>
    /// Lambda. A = binder type, B = body, C = binder name, which is not part of identity.
    /// </summary>
    Lam = 6,

    /// <summary>
    /// Dependent function type. A = binder type, B = body, C = binder name, which is not part
    /// of identity.
    /// </summary>
    ForallE = 7,

    /// <summary>Let binding. A = type, B = value, C = body. Binder name lives in a side table.</summary>
    LetE = 8,

    /// <summary>Literal. A = index into the literal side table.</summary>
    Lit = 9,

    /// <summary>Structure projection. A = structure NameId, B = field index, C = struct expr.</summary>
    Proj = 10,
}

public enum BinderInfo : byte
{
    Default = 0,
    Implicit = 1,
    StrictImplicit = 2,
    InstImplicit = 3,
}

[Flags]
public enum ExprTraits : ushort
{
    None = 0,
    HasFVar = 1 << 0,
    HasMVar = 1 << 1,
    HasLevelParam = 1 << 2,
    HasLevelMVar = 1 << 3,

    // Internal bits 4..15 stored inline in Node.Flags (never exposed by ExprArena.Flags):
    // bits 4..14 record exact loose-bvar presence for BVar(0)..BVar(10) (with bit 4 also set
    // conservatively when SupportWideBit is active); bit 15 (InlineSupportOverflow) is set iff
    // any BVar(>= 11) occurs loose so SupportMask must read _supportBlocks.
    PublicMask = HasFVar | HasMVar | HasLevelParam | HasLevelMVar,
    InlineUsesBVar0 = 1 << 4,
    InlineSupportOverflow = 1 << 15,
}

/// <summary>Index into an <see cref="ExprArena"/>.</summary>
public readonly record struct ExprId(uint Value);

/// <summary>
/// One term node. Exactly 20 bytes and free of managed references.
/// </summary>
/// <remarks>
/// <para>
/// The absence of references is the property the whole design rests on. An array of
/// pointer-free structs is a single object to the GC and is never traced into, so an arena
/// of 10^8 nodes costs nothing during collection. Add a string, an object, or a BigInteger
/// here and the GC begins walking every element on each gen2 collection.
/// </para>
/// <para>
/// Consequently names, universe-level lists and literals all live in side tables addressed
/// by index. <see cref="Unmanaged.RequireUnmanaged{T}"/> enforces this at compile time.
/// </para>
/// </remarks>
[StructLayout(LayoutKind.Sequential, Pack = 4)]
public readonly struct Node
{
    public readonly ExprKind Tag;
    public readonly BinderInfo Binder;
    public readonly ExprTraits Flags;

    /// <summary>One past the largest loose de Bruijn index, or 0 when the term is closed.</summary>
    /// <remarks>
    /// The most valuable cached field in the arena: it lets substitution stop descending
    /// into closed subterms, which is the single biggest win in the hottest operation.
    /// </remarks>
    public readonly uint LooseBVars;

    public readonly uint A;
    public readonly uint B;
    public readonly uint C;

    public Node(ExprKind tag, BinderInfo binder, ExprTraits flags, uint looseBVars, uint a, uint b, uint c)
    {
        Tag = tag;
        Binder = binder;
        Flags = flags;
        LooseBVars = looseBVars;
        A = a;
        B = b;
        C = c;
    }
}

/// <summary>Compile-time guard for the pointer-free invariant.</summary>
public static class Unmanaged
{
    /// <summary>
    /// Fails the build if <typeparamref name="T"/> contains any managed reference.
    /// </summary>
    public static void RequireUnmanaged<T>() where T : unmanaged { }

    /// <summary>
    /// Referenced by nothing at runtime; exists so that adding a reference field to
    /// <see cref="Node"/> is a compile error rather than a silent performance collapse
    /// discovered at Mathlib scale.
    /// </summary>
    public static void Guard()
    {
        RequireUnmanaged<Node>();
        RequireUnmanaged<ExprId>();
        RequireUnmanaged<LevelId>();
        RequireUnmanaged<NameId>();
    }
}
