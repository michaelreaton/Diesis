// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis;

/// <summary>
/// The names of the constants the kernel gives a meaning of its own, and of the constants their
/// checks are stated with.
/// </summary>
/// <remarks>
/// <para>
/// Supplied by the caller because the kernel carries no name table. Registering them trusts
/// nothing: a name listed under "reserved" may afterwards enter the environment only as the
/// declaration Lean's core library gives it, which the kernel checks when it is admitted (see
/// <see cref="TypeChecker.ReserveBuiltins"/>), and the kernel computes with a built-in only after
/// that check has passed.
/// </para>
/// <para>
/// The names under "stated with" are not reserved and not trusted. They occur in the terms the
/// checks compare a declaration with, so what they mean is whatever the environment says; each
/// is pinned down by the checks themselves wherever its behaviour matters.
/// </para>
/// </remarks>
internal sealed class BuiltinNames
{
    // ---- reserved: inductive types and their constructors ----------------

    /// <summary><c>Nat</c>, the type of numeric literals.</summary>
    public NameId Nat { get; init; }
    public NameId NatZero { get; init; }
    public NameId NatSucc { get; init; }

    /// <summary><c>Bool</c>, which <c>Nat.beq</c> and <c>Nat.ble</c> compute into.</summary>
    public NameId Bool { get; init; }
    public NameId BoolFalse { get; init; }
    public NameId BoolTrue { get; init; }

    // ---- reserved: definitions the kernel computes or relies on ----------

    public NameId NatAdd { get; init; }
    public NameId NatSub { get; init; }
    public NameId NatMul { get; init; }
    public NameId NatDiv { get; init; }
    public NameId NatMod { get; init; }
    public NameId NatPow { get; init; }
    public NameId NatGcd { get; init; }
    public NameId NatBeq { get; init; }
    public NameId NatBle { get; init; }
    public NameId NatLand { get; init; }
    public NameId NatLor { get; init; }
    public NameId NatXor { get; init; }
    public NameId NatShiftLeft { get; init; }
    public NameId NatShiftRight { get; init; }

    /// <summary><c>Nat.pred</c>, which the check of <c>Nat.sub</c> is stated with.</summary>
    public NameId NatPred { get; init; }

    /// <summary><c>Nat.bitwise</c>, of which <c>Nat.land</c>, <c>Nat.lor</c> and <c>Nat.xor</c> are instances.</summary>
    public NameId NatBitwise { get; init; }

    /// <summary><c>Char.ofNat</c>, which a string literal's characters are built with.</summary>
    public NameId CharOfNat { get; init; }

    /// <summary><c>String.ofList</c>, which a string literal stands for applied to its characters.</summary>
    public NameId StringOfList { get; init; }

    /// <summary>The four type annotations a recursor's binder types are stripped of.</summary>
    public NameId OptParam { get; init; }
    public NameId AutoParam { get; init; }
    public NameId OutParam { get; init; }
    public NameId SemiOutParam { get; init; }

    // ---- stated with: not reserved, not trusted --------------------------

    /// <summary><c>String</c>, the type of string literals.</summary>
    public NameId StringType { get; init; }
    public NameId CharType { get; init; }
    public NameId ListType { get; init; }
    public NameId ListNil { get; init; }
    public NameId ListCons { get; init; }
    public NameId ByteArrayMk { get; init; }
    public NameId ArrayMk { get; init; }
    public NameId ByteType { get; init; }
    public NameId UInt8OfNat { get; init; }

    public NameId Not { get; init; }
    public NameId Eq { get; init; }
    public NameId LeLe { get; init; }
    public NameId InstLENat { get; init; }
    public NameId NatDecLe { get; init; }
    public NameId NatDecEq { get; init; }
    public NameId BoolDecEq { get; init; }
    public NameId Ite { get; init; }
    public NameId Dite { get; init; }
    public NameId DecidableDecide { get; init; }
    public NameId NatDivGo { get; init; }
    public NameId NatModCoreGo { get; init; }
    public NameId WellFoundedNatFix { get; init; }
}
