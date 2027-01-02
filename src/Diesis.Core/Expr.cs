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
internal enum ExprTraits : ushort
{
    None = 0,
    HasFVar = 1 << 0,
    HasMVar = 1 << 1,
    HasLevelParam = 1 << 2,
    HasLevelMVar = 1 << 3,
    PublicMask = HasFVar | HasMVar | HasLevelParam | HasLevelMVar,
}

/// <summary>The number of a term of an <see cref="ExprArena"/>, which alone gives them out.</summary>
/// <remarks>
/// A later term has a higher number, but the next one need not be one higher: see
/// <see cref="ExprArena.IndexOf"/> for the place among all terms.
/// </remarks>
public readonly record struct ExprId(uint Value);

/// <summary>
/// One term node. Exactly 24 bytes and free of managed references.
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
[StructLayout(LayoutKind.Sequential, Pack = 8)]
internal readonly struct Node
{
    public readonly ExprKind Tag;

    // The traits in the low four bits, the binder annotation in the two above. A pair of kind and
    // annotation is compared as one 16-bit word, so nothing else may be kept here.
    private readonly byte _rest;

    // LooseBVars, or Most where that is more than fits.
    private readonly ushort _loose;

    /// <summary>See <see cref="ExprKind"/>. A leaf holds its own id here, as an application does its head.</summary>
    public readonly uint C;

    // One bit for each loose variable below 63: a set bit k says that BVar(k) occurs loose. The last
    // bit says that a later one does, or did before binders brought it near: it goes only when the term
    // is closed. While it is set the others may miss such a variable. Where LooseBVars does not fit in
    // its own bits it is in bits 31 to 62, and the first 31 are zero.
    internal readonly ulong Reads;

    public readonly uint A;
    public readonly uint B;

    /// <summary>In <see cref="Reads"/>: a variable after the 63rd may occur loose. The others may not be all.</summary>
    internal const ulong Far = 1UL << 63;

    // The least LooseBVars that is not kept in 16 bits.
    internal const uint Most = ushort.MaxValue;

    public BinderInfo Binder => (BinderInfo)(_rest >> 4);

    public ExprTraits Flags => (ExprTraits)(_rest & 15);

    /// <summary>One past the largest loose de Bruijn index, or 0 when the term is closed.</summary>
    /// <remarks>
    /// The most valuable cached field in the arena: it lets substitution stop descending
    /// into closed subterms, which is the single biggest win in the hottest operation.
    /// </remarks>
    public uint LooseBVars => _loose != Most ? _loose : (uint)(Reads >> 31);

    /// <summary>
    /// The words of 64 variables in the set of a term that is not closed. <see cref="LooseBVars"/> can be
    /// the largest number there is, so nothing is added to it.
    /// </summary>
    internal static int WordsFor(uint loose) => (int)((loose - 1) >> 6) + 1;

    /// <summary>
    /// <see cref="LooseBVars"/>, or <see cref="Most"/> for more. Exact in a term without
    /// <see cref="Far"/>, and cheaper wherever the number is compared with a small one. No plan
    /// is made for a term with so many variables, so whatever runs one may use it, too.
    /// </summary>
    internal uint Loose => _loose;

    /// <summary>As <see cref="ExprArena.SupportMask"/>.</summary>
    internal uint Support => ((uint)Reads & ~ExprArena.SupportWideBit) | ((Reads >> 31) != 0 ? ExprArena.SupportWideBit : 0u);

    // Reads of a term in which this one is the body of a binder. A body without any but its own
    // variable adds nothing, whatever lies deep inside it.
    internal ulong ReadsUnder => _loose <= 1 ? 0 : _loose == Most ? Far : ((Reads & ~Far) >> 1) | (Reads & Far);

    /// <summary>
    /// The reads are those of the parts together, see <see cref="ReadsUnder"/> for a body.
    /// </summary>
    internal Node(ExprKind tag, BinderInfo binder, ExprTraits flags, uint looseBVars, ulong reads, uint a, uint b, uint c)
    {
        Tag = tag;
        _rest = (byte)(((uint)flags & 15) | ((uint)binder << 4));
        _loose = (ushort)Math.Min(looseBVars, Most);
        Reads = looseBVars < Most ? reads : Far | ((ulong)looseBVars << 31);
        A = a;
        B = b;
        C = c;
    }
}

/// <summary>Compile-time guard for the pointer-free invariant.</summary>
internal static class Unmanaged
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
