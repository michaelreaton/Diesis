// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

[Flags]
public enum ByteMarks : byte
{
    None = 0,
    First = 1,
    Second = 2,
    FirstTwo = 3,
    Sign = 0x80,
    FirstAndSign = 0x81,
    All = 0xFF,
}

[Flags]
public enum SByteMarks : sbyte
{
    None = 0,
    First = 1,
    Second = 2,
    FirstTwo = 3,
    Sign = unchecked((sbyte)0x80),
    FirstAndSign = unchecked((sbyte)0x81),
    All = -1,
}

[Flags]
public enum ShortMarks : short
{
    None = 0,
    First = 1,
    Second = 2,
    FirstTwo = 3,
    Sign = unchecked((short)0x8000),
    FirstAndSign = unchecked((short)0x8001),
    All = -1,
}

[Flags]
public enum UShortMarks : ushort
{
    None = 0,
    First = 1,
    Second = 2,
    FirstTwo = 3,
    Sign = 0x8000,
    FirstAndSign = 0x8001,
    All = 0xFFFF,
}

[Flags]
public enum IntMarks : int
{
    None = 0,
    First = 1,
    Second = 2,
    FirstTwo = 3,
    Third = 4,
    Fourth = 8,
    Sign = unchecked((int)0x80000000),
    FirstAndSign = unchecked((int)0x80000001),
    All = -1,
}

[Flags]
public enum UIntMarks : uint
{
    None = 0,
    First = 1,
    Second = 2,
    FirstTwo = 3,
    Sign = 0x80000000u,
    FirstAndSign = 0x80000001u,
    All = 0xFFFFFFFFu,
}

[Flags]
public enum LongMarks : long
{
    None = 0,
    First = 1,
    Second = 2,
    FirstTwo = 3,
    Sign = unchecked((long)0x8000000000000000UL),
    FirstAndSign = unchecked((long)0x8000000000000001UL),
    All = -1L,
}

[Flags]
public enum ULongMarks : ulong
{
    None = 0,
    First = 1,
    Second = 2,
    FirstTwo = 3,
    Sign = 0x8000000000000000UL,
    FirstAndSign = 0x8000000000000001UL,
    All = 0xFFFFFFFFFFFFFFFFUL,
}

[Flags]
public enum OtherIntMarks : int
{
    None = 0,
    First = 1,
    Second = 2,
}

public sealed class FlagHolder(IntMarks value, IntMarks mask)
{
    private readonly IntMarks _value = value;
    private readonly IntMarks _mask = mask;

    public bool MatchesFields() => _value.HasFlag(_mask);
}

public readonly struct FlagPair(ShortMarks value, ShortMarks mask)
{
    private readonly ShortMarks _value = value;
    private readonly ShortMarks _mask = mask;

    public bool MatchesFields() => _value.HasFlag(_mask);
}

internal static class GenericFlagHelpers
{
    public static bool HasFlag<T>(T value, T flag) where T : struct, Enum => value.HasFlag(flag);

    public static bool EnumConstraint<T>(T value, T flag) where T : Enum => value.HasFlag(flag);

    public static bool ArrayHasFlag<T>(T[] values, int index, T flag) where T : struct, Enum => values[index].HasFlag(flag);

    public static bool RefHasFlag<T>(ref T value, in T flag) where T : struct, Enum => value.HasFlag(flag);
}

/// <summary>Calls of <see cref="Enum.HasFlag"/> over all eight underlying enum types and common call shapes.</summary>
public static class EnumFlags
{
    public static bool OfByte(ByteMarks value, ByteMarks flag) => value.HasFlag(flag);

    public static bool OfSByte(SByteMarks value, SByteMarks flag) => value.HasFlag(flag);

    public static bool OfShort(ShortMarks value, ShortMarks flag) => value.HasFlag(flag);

    public static bool OfUShort(UShortMarks value, UShortMarks flag) => value.HasFlag(flag);

    public static bool OfInt(IntMarks value, IntMarks flag) => value.HasFlag(flag);

    public static bool OfUInt(UIntMarks value, UIntMarks flag) => value.HasFlag(flag);

    public static bool OfLong(LongMarks value, LongMarks flag) => value.HasFlag(flag);

    public static bool OfULong(ULongMarks value, ULongMarks flag) => value.HasFlag(flag);

    public static bool ZeroFlag(SByteMarks value) => value.HasFlag(SByteMarks.None);

    public static bool ZeroFlagLong(LongMarks value) => value.HasFlag(LongMarks.None);

    public static bool ConstantFlag(IntMarks value) => value.HasFlag(IntMarks.First | IntMarks.Sign);

    public static bool ConstantValue(ULongMarks flag) => (ULongMarks.First | ULongMarks.Sign).HasFlag(flag);

    public static bool InLocals(ShortMarks first, ShortMarks second)
    {
        ShortMarks value = first;
        ShortMarks flag = second;
        return value.HasFlag(flag);
    }

    public static bool InClassFields(FlagHolder holder) => holder.MatchesFields();

    public static bool InStructFields(FlagPair pair) => pair.MatchesFields();

    public static bool InArray(IntMarks[] values, int first, int second) => values[first].HasFlag(values[second]);

    public static bool InAndCondition(UIntMarks value, UIntMarks flag, bool active)
        => active && value.HasFlag(flag) && value.HasFlag(UIntMarks.First);

    public static int CountInLoop(ByteMarks[] values, ByteMarks required)
    {
        int found = 0;
        for (int i = 0; i < values.Length; i++)
            if (values[i].HasFlag(required)) found++;
        return found;
    }

    public static bool ConditionalFlag(IntMarks value, IntMarks first, IntMarks second, bool choose)
        => value.HasFlag(choose ? first : second);

    public static bool SwitchFlag(IntMarks value, int which, IntMarks first, IntMarks second, IntMarks third)
        => value.HasFlag(which switch { 0 => first, 1 => second, _ => third });

    public static bool ByRef(ref LongMarks value, in LongMarks flag) => value.HasFlag(flag);

    public static bool NullableValue(IntMarks? value, IntMarks flag) => value.HasValue && value.Value.HasFlag(flag);

    public static bool CastByte(int first, int second) => ((ByteMarks)first).HasFlag((ByteMarks)second);

    public static bool CastSByte(int first, int second) => ((SByteMarks)first).HasFlag((SByteMarks)second);

    public static bool CastShort(int first, int second) => ((ShortMarks)first).HasFlag((ShortMarks)second);

    public static bool CastUShort(int first, int second) => ((UShortMarks)first).HasFlag((UShortMarks)second);

    public static bool ClosedGenericInt(IntMarks value, IntMarks flag) => GenericFlagHelpers.HasFlag(value, flag);

    public static bool ClosedGenericUInt(UIntMarks value, UIntMarks flag) => GenericFlagHelpers.HasFlag(value, flag);

    public static bool ClosedGenericLong(LongMarks value, LongMarks flag) => GenericFlagHelpers.HasFlag(value, flag);

    public static bool ClosedGenericULong(ULongMarks value, ULongMarks flag) => GenericFlagHelpers.HasFlag(value, flag);

    public static bool ClosedGenericClassConstraint(IntMarks value, IntMarks flag) => GenericFlagHelpers.EnumConstraint(value, flag);

    public static bool ClosedGenericArray(IntMarks[] values, int index, IntMarks flag) => GenericFlagHelpers.ArrayHasFlag(values, index, flag);

    public static bool ClosedGenericRef(ref LongMarks value, in LongMarks flag) => GenericFlagHelpers.RefHasFlag(ref value, in flag);

    public static bool NewInByte(ByteMarks next, ByteMarks before, ByteMarks flag) => (next & ~before).HasFlag(flag);

    public static bool OneOfByte(ByteMarks next, ByteMarks before, ByteMarks flag) => (next ^ before).HasFlag(flag);

    public static bool AnyOfByte(ByteMarks next, ByteMarks before, ByteMarks flag) => (next | before | ByteMarks.First).HasFlag(flag | ByteMarks.Sign);

    public static bool NewInSByte(SByteMarks next, SByteMarks before, SByteMarks flag) => (next & ~before).HasFlag(flag);

    public static bool OneOfSByte(SByteMarks next, SByteMarks before, SByteMarks flag) => (next ^ before).HasFlag(flag);

    public static bool AnyOfSByte(SByteMarks next, SByteMarks before, SByteMarks flag) => (next | before | SByteMarks.First).HasFlag(flag | SByteMarks.Sign);

    public static bool NewInShort(ShortMarks next, ShortMarks before, ShortMarks flag) => (next & ~before).HasFlag(flag);

    public static bool OneOfShort(ShortMarks next, ShortMarks before, ShortMarks flag) => (next ^ before).HasFlag(flag);

    public static bool AnyOfShort(ShortMarks next, ShortMarks before, ShortMarks flag) => (next | before | ShortMarks.First).HasFlag(flag | ShortMarks.Sign);

    public static bool NewInUShort(UShortMarks next, UShortMarks before, UShortMarks flag) => (next & ~before).HasFlag(flag);

    public static bool OneOfUShort(UShortMarks next, UShortMarks before, UShortMarks flag) => (next ^ before).HasFlag(flag);

    public static bool AnyOfUShort(UShortMarks next, UShortMarks before, UShortMarks flag) => (next | before | UShortMarks.First).HasFlag(flag | UShortMarks.Sign);

    public static bool NoneOfSByte(SByteMarks value, SByteMarks flag) => (~value).HasFlag(~flag);

    public static bool NoneOfByte(ByteMarks value, ByteMarks flag) => (~value).HasFlag(~flag);

    public static bool HasFlagItself(byte a, byte b)
        => ((IntMarks)(a % 16)).HasFlag((IntMarks)(b % 16)) == ((a % 16 & b % 16) == b % 16);
}

/// <summary>Calls of <see cref="Enum.HasFlag"/> that must remain refused by name.</summary>
public static class RefusedEnumFlags
{
    private static Enum MakeEnum() => IntMarks.First;

    private static bool GenericEnumConstraint<T>(T value, T flag) where T : Enum => value.HasFlag(flag);

    private static bool GenericWithOther<T>(T value, OtherIntMarks flag) where T : struct, Enum => value.HasFlag(flag);

    private static bool GenericWithByte<T>(T value, ByteMarks flag) where T : struct, Enum => value.HasFlag(flag);

    public static bool DifferentEnum(IntMarks value, OtherIntMarks flag) => GenericWithOther(value, flag);

    public static bool DifferentWidthEnum(IntMarks value, ByteMarks flag) => GenericWithByte(value, flag);

    public static bool NullFlag(IntMarks value)
    {
        Enum? nothing = null;
        return value.HasFlag(nothing!);
    }

    public static bool EnumParameterFlag(IntMarks value, Enum flag) => value.HasFlag(flag);

    public static bool EnumParameterReceiver(Enum value, Enum flag) => value.HasFlag(flag);

    public static bool BoxedReceiverLocal(IntMarks value, Enum flag)
    {
        Enum boxed = value;
        return boxed.HasFlag(flag);
    }

    public static bool BoxedFlagLocal(IntMarks value, IntMarks flag)
    {
        Enum boxed = flag;
        return value.HasFlag(boxed);
    }

    public static bool ConditionalBoxedSameEnum(IntMarks value, IntMarks first, IntMarks second, bool choose)
        => value.HasFlag(choose ? (Enum)first : (Enum)second);

    public static bool ConditionalBoxedMixedEnum(IntMarks value, IntMarks first, OtherIntMarks second, bool choose)
        => value.HasFlag(choose ? (Enum)first : (Enum)second);

    public static bool ObjectCastFlag(IntMarks value, object flag)
    {
        Enum boxed = (Enum)flag;
        return value.HasFlag(boxed);
    }

    public static bool BoxedNullableReceiver(IntMarks? value, Enum flag) => ((Enum)value!).HasFlag(flag);

    public static bool OpenGeneric<T>(T value, T flag) where T : struct, Enum => value.HasFlag(flag);

    public static bool ClosedToSystemEnum(Enum value, Enum flag) => GenericEnumConstraint(value, flag);

    public static bool ClosedGenericByte(ByteMarks value, ByteMarks flag) => GenericFlagHelpers.HasFlag(value, flag);

    public static bool ClosedGenericSByte(SByteMarks value, SByteMarks flag) => GenericFlagHelpers.HasFlag(value, flag);

    public static bool ClosedGenericShort(ShortMarks value, ShortMarks flag) => GenericFlagHelpers.HasFlag(value, flag);

    public static bool ClosedGenericUShort(UShortMarks value, UShortMarks flag) => GenericFlagHelpers.HasFlag(value, flag);

    public static bool BoxedFromHelper(IntMarks value) => value.HasFlag(MakeEnum());
}
