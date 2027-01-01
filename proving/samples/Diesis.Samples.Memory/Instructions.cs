// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Diagnostics.CodeAnalysis;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;

namespace Diesis.Samples.Memory;

/// <summary>Instructions of x86, one in each method. Where the processor does not have one, .NET throws, and the model says so, too.</summary>
internal static class Instructions
{
    public static Vector128<byte> AesDecrypt(Vector128<byte> a, Vector128<byte> b) => Aes.Decrypt(a, b);

    public static Vector128<byte> AesDecryptLast(Vector128<byte> a, Vector128<byte> b) => Aes.DecryptLast(a, b);

    public static Vector128<byte> AesEncrypt(Vector128<byte> a, Vector128<byte> b) => Aes.Encrypt(a, b);

    public static Vector128<byte> AesEncryptLast(Vector128<byte> a, Vector128<byte> b) => Aes.EncryptLast(a, b);

    public static Vector128<byte> AesInverseMixColumns(Vector128<byte> a) => Aes.InverseMixColumns(a);

    public static Vector128<byte> AesKeygenAssist(Vector128<byte> a) => Aes.KeygenAssist(a, 27);

    // .NET has all 256 of them where the code does not say the number.
    public static Vector128<byte> AesKeygenAssistInARound(Vector128<byte> a, [ConstantExpected] byte round) => Aes.KeygenAssist(a, round);

    public static Vector256<float> AvxAdd(Vector256<float> a, Vector256<float> b) => Avx.Add(a, b);

    public static Vector256<float> AvxAddSubtract(Vector256<float> a, Vector256<float> b) => Avx.AddSubtract(a, b);

    public static Vector256<float> AvxAnd(Vector256<float> a, Vector256<float> b) => Avx.And(a, b);

    public static Vector256<float> AvxAndNot(Vector256<float> a, Vector256<float> b) => Avx.AndNot(a, b);

    public static Vector256<float> AvxBlend(Vector256<float> a, Vector256<float> b) => Avx.Blend(a, b, 27);

    public static Vector256<float> AvxBlendVariable(Vector256<float> a, Vector256<float> b, Vector256<float> c) => Avx.BlendVariable(a, b, c);

    public static unsafe Vector128<float> AvxBroadcastScalarToVector128(Vector512<byte> place) => Avx.BroadcastScalarToVector128((float*)&place);

    public static unsafe Vector256<float> AvxBroadcastScalarToVector256(Vector512<byte> place) => Avx.BroadcastScalarToVector256((float*)&place);

    public static unsafe Vector256<float> AvxBroadcastVector128ToVector256(Vector512<byte> place) => Avx.BroadcastVector128ToVector256((float*)&place);

    public static Vector256<float> AvxCeiling(Vector256<float> a) => Avx.Ceiling(a);

    public static Vector128<float> AvxCompare(Vector128<float> a, Vector128<float> b) => Avx.Compare(a, b, (FloatComparisonMode)3);

    public static Vector256<float> AvxCompareEqual(Vector256<float> a, Vector256<float> b) => Avx.CompareEqual(a, b);

    public static Vector256<float> AvxCompareGreaterThan(Vector256<float> a, Vector256<float> b) => Avx.CompareGreaterThan(a, b);

    public static Vector256<float> AvxCompareGreaterThanOrEqual(Vector256<float> a, Vector256<float> b) => Avx.CompareGreaterThanOrEqual(a, b);

    public static Vector256<float> AvxCompareLessThan(Vector256<float> a, Vector256<float> b) => Avx.CompareLessThan(a, b);

    public static Vector256<float> AvxCompareLessThanOrEqual(Vector256<float> a, Vector256<float> b) => Avx.CompareLessThanOrEqual(a, b);

    public static Vector256<float> AvxCompareNotEqual(Vector256<float> a, Vector256<float> b) => Avx.CompareNotEqual(a, b);

    public static Vector256<float> AvxCompareNotGreaterThan(Vector256<float> a, Vector256<float> b) => Avx.CompareNotGreaterThan(a, b);

    public static Vector256<float> AvxCompareNotGreaterThanOrEqual(Vector256<float> a, Vector256<float> b) => Avx.CompareNotGreaterThanOrEqual(a, b);

    public static Vector256<float> AvxCompareNotLessThan(Vector256<float> a, Vector256<float> b) => Avx.CompareNotLessThan(a, b);

    public static Vector256<float> AvxCompareNotLessThanOrEqual(Vector256<float> a, Vector256<float> b) => Avx.CompareNotLessThanOrEqual(a, b);

    public static Vector256<float> AvxCompareOrdered(Vector256<float> a, Vector256<float> b) => Avx.CompareOrdered(a, b);

    public static Vector128<float> AvxCompareScalar(Vector128<float> a, Vector128<float> b) => Avx.CompareScalar(a, b, (FloatComparisonMode)3);

    public static Vector256<float> AvxCompareUnordered(Vector256<float> a, Vector256<float> b) => Avx.CompareUnordered(a, b);

    public static Vector128<int> AvxConvertToVector128Int32(Vector256<double> a) => Avx.ConvertToVector128Int32(a);

    public static Vector128<int> AvxConvertToVector128Int32WithTruncation(Vector256<double> a) => Avx.ConvertToVector128Int32WithTruncation(a);

    public static Vector128<float> AvxConvertToVector128Single(Vector256<double> a) => Avx.ConvertToVector128Single(a);

    public static Vector256<double> AvxConvertToVector256Double(Vector128<int> a) => Avx.ConvertToVector256Double(a);

    public static Vector256<int> AvxConvertToVector256Int32(Vector256<float> a) => Avx.ConvertToVector256Int32(a);

    public static Vector256<int> AvxConvertToVector256Int32WithTruncation(Vector256<float> a) => Avx.ConvertToVector256Int32WithTruncation(a);

    public static Vector256<float> AvxConvertToVector256Single(Vector256<int> a) => Avx.ConvertToVector256Single(a);

    public static Vector256<float> AvxDivide(Vector256<float> a, Vector256<float> b) => Avx.Divide(a, b);

    public static Vector256<float> AvxDuplicateEvenIndexed(Vector256<float> a) => Avx.DuplicateEvenIndexed(a);

    public static Vector256<float> AvxDuplicateOddIndexed(Vector256<float> a) => Avx.DuplicateOddIndexed(a);

    public static Vector128<byte> AvxExtractVector1281(Vector256<byte> a) => Avx.ExtractVector128(a, 27);

    public static Vector128<float> AvxExtractVector1282(Vector256<float> a) => Avx.ExtractVector128(a, 27);

    public static Vector256<float> AvxFloor(Vector256<float> a) => Avx.Floor(a);

    public static Vector256<float> AvxHorizontalAdd(Vector256<float> a, Vector256<float> b) => Avx.HorizontalAdd(a, b);

    public static Vector256<float> AvxHorizontalSubtract(Vector256<float> a, Vector256<float> b) => Avx.HorizontalSubtract(a, b);

    public static Vector256<byte> AvxInsertVector1281(Vector256<byte> a, Vector128<byte> b) => Avx.InsertVector128(a, b, 27);

    public static Vector256<float> AvxInsertVector1282(Vector256<float> a, Vector128<float> b) => Avx.InsertVector128(a, b, 27);

    public static unsafe Vector256<sbyte> AvxLoadDquVector256(Vector512<byte> place) => Avx.LoadDquVector256((sbyte*)&place);

    public static unsafe Vector256<sbyte> AvxLoadVector2561(Vector512<byte> place) => Avx.LoadVector256((sbyte*)&place);

    public static unsafe Vector256<float> AvxLoadVector2562(Vector512<byte> place) => Avx.LoadVector256((float*)&place);

    public static Vector256<float> AvxMax(Vector256<float> a, Vector256<float> b) => Avx.Max(a, b);

    public static Vector256<float> AvxMin(Vector256<float> a, Vector256<float> b) => Avx.Min(a, b);

    public static int AvxMoveMask(Vector256<float> a) => Avx.MoveMask(a);

    public static Vector256<float> AvxMultiply(Vector256<float> a, Vector256<float> b) => Avx.Multiply(a, b);

    public static Vector256<float> AvxOr(Vector256<float> a, Vector256<float> b) => Avx.Or(a, b);

    public static Vector128<float> AvxPermute(Vector128<float> a) => Avx.Permute(a, 27);

    public static Vector256<byte> AvxPermute2x1281(Vector256<byte> a, Vector256<byte> b) => Avx.Permute2x128(a, b, 27);

    public static Vector256<float> AvxPermute2x1282(Vector256<float> a, Vector256<float> b) => Avx.Permute2x128(a, b, 27);

    public static Vector128<float> AvxPermuteVar(Vector128<float> a, Vector128<int> b) => Avx.PermuteVar(a, b);

    public static Vector256<float> AvxRoundCurrentDirection(Vector256<float> a) => Avx.RoundCurrentDirection(a);

    public static Vector256<float> AvxRoundToNearestInteger(Vector256<float> a) => Avx.RoundToNearestInteger(a);

    public static Vector256<float> AvxRoundToNegativeInfinity(Vector256<float> a) => Avx.RoundToNegativeInfinity(a);

    public static Vector256<float> AvxRoundToPositiveInfinity(Vector256<float> a) => Avx.RoundToPositiveInfinity(a);

    public static Vector256<float> AvxRoundToZero(Vector256<float> a) => Avx.RoundToZero(a);

    public static Vector256<float> AvxShuffle(Vector256<float> a, Vector256<float> b) => Avx.Shuffle(a, b, 27);

    public static Vector256<float> AvxSqrt(Vector256<float> a) => Avx.Sqrt(a);

    public static unsafe Vector512<byte> AvxStore1(Vector256<sbyte> a, Vector512<byte> place) { Avx.Store((sbyte*)&place, a); return place; }

    public static unsafe Vector512<byte> AvxStore2(Vector256<float> a, Vector512<byte> place) { Avx.Store((float*)&place, a); return place; }

    public static Vector256<float> AvxSubtract(Vector256<float> a, Vector256<float> b) => Avx.Subtract(a, b);

    public static bool AvxTestC1(Vector128<float> a, Vector128<float> b) => Avx.TestC(a, b);

    public static bool AvxTestC2(Vector256<byte> a, Vector256<byte> b) => Avx.TestC(a, b);

    public static bool AvxTestNotZAndNotC1(Vector128<float> a, Vector128<float> b) => Avx.TestNotZAndNotC(a, b);

    public static bool AvxTestNotZAndNotC2(Vector256<byte> a, Vector256<byte> b) => Avx.TestNotZAndNotC(a, b);

    public static bool AvxTestZ1(Vector128<float> a, Vector128<float> b) => Avx.TestZ(a, b);

    public static bool AvxTestZ2(Vector256<byte> a, Vector256<byte> b) => Avx.TestZ(a, b);

    public static Vector256<float> AvxUnpackHigh(Vector256<float> a, Vector256<float> b) => Avx.UnpackHigh(a, b);

    public static Vector256<float> AvxUnpackLow(Vector256<float> a, Vector256<float> b) => Avx.UnpackLow(a, b);

    public static Vector256<float> AvxXor(Vector256<float> a, Vector256<float> b) => Avx.Xor(a, b);

    public static Vector256<byte> Avx2Abs(Vector256<sbyte> a) => Avx2.Abs(a);

    public static Vector256<sbyte> Avx2Add(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.Add(a, b);

    public static Vector256<sbyte> Avx2AddSaturate(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.AddSaturate(a, b);

    public static Vector256<sbyte> Avx2AlignRight(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.AlignRight(a, b, 27);

    public static Vector256<sbyte> Avx2And(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.And(a, b);

    public static Vector256<sbyte> Avx2AndNot(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.AndNot(a, b);

    public static Vector256<byte> Avx2Average(Vector256<byte> a, Vector256<byte> b) => Avx2.Average(a, b);

    public static Vector128<int> Avx2Blend(Vector128<int> a, Vector128<int> b) => Avx2.Blend(a, b, 27);

    public static Vector256<sbyte> Avx2BlendVariable(Vector256<sbyte> a, Vector256<sbyte> b, Vector256<sbyte> c) => Avx2.BlendVariable(a, b, c);

    public static Vector128<byte> Avx2BroadcastScalarToVector128(Vector128<byte> a) => Avx2.BroadcastScalarToVector128(a);

    public static Vector256<byte> Avx2BroadcastScalarToVector256(Vector128<byte> a) => Avx2.BroadcastScalarToVector256(a);

    public static unsafe Vector256<sbyte> Avx2BroadcastVector128ToVector256(Vector512<byte> place) => Avx2.BroadcastVector128ToVector256((sbyte*)&place);

    public static Vector256<sbyte> Avx2CompareEqual(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.CompareEqual(a, b);

    public static Vector256<sbyte> Avx2CompareGreaterThan(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.CompareGreaterThan(a, b);

    public static int Avx2ConvertToInt32(Vector256<int> a) => Avx2.ConvertToInt32(a);

    public static uint Avx2ConvertToUInt32(Vector256<uint> a) => Avx2.ConvertToUInt32(a);

    public static Vector256<short> Avx2ConvertToVector256Int16(Vector128<sbyte> a) => Avx2.ConvertToVector256Int16(a);

    public static Vector256<int> Avx2ConvertToVector256Int32(Vector128<sbyte> a) => Avx2.ConvertToVector256Int32(a);

    public static Vector256<long> Avx2ConvertToVector256Int64(Vector128<sbyte> a) => Avx2.ConvertToVector256Int64(a);

    public static unsafe Vector128<int> Avx2GatherVector1281(Vector128<int> a, Vector512<byte> place) => Avx2.GatherVector128((int*)&place, a & Vector128.Create((int)56), 1);

    public static unsafe Vector128<float> Avx2GatherVector1282(Vector128<int> a, Vector512<byte> place) => Avx2.GatherVector128((float*)&place, a & Vector128.Create((int)56), 1);

    public static unsafe Vector256<int> Avx2GatherVector2561(Vector256<int> a, Vector512<byte> place) => Avx2.GatherVector256((int*)&place, a & Vector256.Create((int)56), 1);

    public static unsafe Vector256<float> Avx2GatherVector2562(Vector256<int> a, Vector512<byte> place) => Avx2.GatherVector256((float*)&place, a & Vector256.Create((int)56), 1);

    public static Vector256<short> Avx2HorizontalAdd(Vector256<short> a, Vector256<short> b) => Avx2.HorizontalAdd(a, b);

    public static Vector256<short> Avx2HorizontalAddSaturate(Vector256<short> a, Vector256<short> b) => Avx2.HorizontalAddSaturate(a, b);

    public static Vector256<short> Avx2HorizontalSubtract(Vector256<short> a, Vector256<short> b) => Avx2.HorizontalSubtract(a, b);

    public static Vector256<short> Avx2HorizontalSubtractSaturate(Vector256<short> a, Vector256<short> b) => Avx2.HorizontalSubtractSaturate(a, b);

    public static Vector256<sbyte> Avx2Max(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.Max(a, b);

    public static Vector256<sbyte> Avx2Min(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.Min(a, b);

    public static int Avx2MoveMask(Vector256<sbyte> a) => Avx2.MoveMask(a);

    public static Vector256<long> Avx2Multiply(Vector256<int> a, Vector256<int> b) => Avx2.Multiply(a, b);

    public static Vector256<int> Avx2MultiplyAddAdjacent(Vector256<short> a, Vector256<short> b) => Avx2.MultiplyAddAdjacent(a, b);

    public static Vector256<short> Avx2MultiplyHigh(Vector256<short> a, Vector256<short> b) => Avx2.MultiplyHigh(a, b);

    public static Vector256<short> Avx2MultiplyHighRoundScale(Vector256<short> a, Vector256<short> b) => Avx2.MultiplyHighRoundScale(a, b);

    public static Vector256<short> Avx2MultiplyLow(Vector256<short> a, Vector256<short> b) => Avx2.MultiplyLow(a, b);

    public static Vector256<sbyte> Avx2Or(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.Or(a, b);

    public static Vector256<sbyte> Avx2PackSignedSaturate(Vector256<short> a, Vector256<short> b) => Avx2.PackSignedSaturate(a, b);

    public static Vector256<byte> Avx2PackUnsignedSaturate(Vector256<short> a, Vector256<short> b) => Avx2.PackUnsignedSaturate(a, b);

    public static Vector256<long> Avx2Permute4x641(Vector256<long> a) => Avx2.Permute4x64(a, 27);

    public static Vector256<double> Avx2Permute4x642(Vector256<double> a) => Avx2.Permute4x64(a, 27);

    public static Vector256<int> Avx2PermuteVar8x321(Vector256<int> a, Vector256<int> b) => Avx2.PermuteVar8x32(a, b);

    public static Vector256<float> Avx2PermuteVar8x322(Vector256<float> a, Vector256<int> b) => Avx2.PermuteVar8x32(a, b);

    public static Vector256<short> Avx2ShiftLeftLogical1(Vector256<short> a, Vector128<short> b) => Avx2.ShiftLeftLogical(a, b);

    public static Vector256<short> Avx2ShiftLeftLogical2(Vector256<short> a) => Avx2.ShiftLeftLogical(a, 27);

    public static Vector256<short> Avx2ShiftLeftLogical3(Vector256<short> a, [ConstantExpected] byte b) => Avx2.ShiftLeftLogical(a, b);

    public static Vector256<sbyte> Avx2ShiftLeftLogical128BitLane(Vector256<sbyte> a) => Avx2.ShiftLeftLogical128BitLane(a, 27);

    public static Vector128<int> Avx2ShiftLeftLogicalVariable1(Vector128<int> a, Vector128<uint> b) => Avx2.ShiftLeftLogicalVariable(a, b);

    public static Vector256<int> Avx2ShiftLeftLogicalVariable2(Vector256<int> a, Vector256<uint> b) => Avx2.ShiftLeftLogicalVariable(a, b);

    public static Vector256<short> Avx2ShiftRightArithmetic1(Vector256<short> a, Vector128<short> b) => Avx2.ShiftRightArithmetic(a, b);

    public static Vector256<short> Avx2ShiftRightArithmetic2(Vector256<short> a) => Avx2.ShiftRightArithmetic(a, 27);

    public static Vector256<short> Avx2ShiftRightArithmetic3(Vector256<short> a, [ConstantExpected] byte b) => Avx2.ShiftRightArithmetic(a, b);

    public static Vector128<int> Avx2ShiftRightArithmeticVariable1(Vector128<int> a, Vector128<uint> b) => Avx2.ShiftRightArithmeticVariable(a, b);

    public static Vector256<int> Avx2ShiftRightArithmeticVariable2(Vector256<int> a, Vector256<uint> b) => Avx2.ShiftRightArithmeticVariable(a, b);

    public static Vector256<short> Avx2ShiftRightLogical1(Vector256<short> a, Vector128<short> b) => Avx2.ShiftRightLogical(a, b);

    public static Vector256<short> Avx2ShiftRightLogical2(Vector256<short> a) => Avx2.ShiftRightLogical(a, 27);

    public static Vector256<short> Avx2ShiftRightLogical3(Vector256<short> a, [ConstantExpected] byte b) => Avx2.ShiftRightLogical(a, b);

    public static Vector256<sbyte> Avx2ShiftRightLogical128BitLane(Vector256<sbyte> a) => Avx2.ShiftRightLogical128BitLane(a, 27);

    public static Vector128<int> Avx2ShiftRightLogicalVariable1(Vector128<int> a, Vector128<uint> b) => Avx2.ShiftRightLogicalVariable(a, b);

    public static Vector256<int> Avx2ShiftRightLogicalVariable2(Vector256<int> a, Vector256<uint> b) => Avx2.ShiftRightLogicalVariable(a, b);

    public static Vector256<sbyte> Avx2Shuffle1(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.Shuffle(a, b);

    public static Vector256<int> Avx2Shuffle2(Vector256<int> a) => Avx2.Shuffle(a, 27);

    public static Vector256<short> Avx2ShuffleHigh(Vector256<short> a) => Avx2.ShuffleHigh(a, 27);

    public static Vector256<short> Avx2ShuffleLow(Vector256<short> a) => Avx2.ShuffleLow(a, 27);

    public static Vector256<sbyte> Avx2Sign(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.Sign(a, b);

    public static Vector256<sbyte> Avx2Subtract(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.Subtract(a, b);

    public static Vector256<sbyte> Avx2SubtractSaturate(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.SubtractSaturate(a, b);

    public static Vector256<ushort> Avx2SumAbsoluteDifferences(Vector256<byte> a, Vector256<byte> b) => Avx2.SumAbsoluteDifferences(a, b);

    public static Vector256<sbyte> Avx2UnpackHigh(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.UnpackHigh(a, b);

    public static Vector256<sbyte> Avx2UnpackLow(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.UnpackLow(a, b);

    public static Vector256<sbyte> Avx2Xor(Vector256<sbyte> a, Vector256<sbyte> b) => Avx2.Xor(a, b);

    public static Vector512<byte> Avx512BWAbs(Vector512<sbyte> a) => Avx512BW.Abs(a);

    public static Vector512<sbyte> Avx512BWAdd(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.Add(a, b);

    public static Vector512<sbyte> Avx512BWAddSaturate(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.AddSaturate(a, b);

    public static Vector512<sbyte> Avx512BWAlignRight(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.AlignRight(a, b, 27);

    public static Vector512<byte> Avx512BWAverage(Vector512<byte> a, Vector512<byte> b) => Avx512BW.Average(a, b);

    public static Vector512<byte> Avx512BWBlendVariable(Vector512<byte> a, Vector512<byte> b, Vector512<byte> c) => Avx512BW.BlendVariable(a, b, c);

    public static Vector512<byte> Avx512BWBroadcastScalarToVector512(Vector128<byte> a) => Avx512BW.BroadcastScalarToVector512(a);

    public static Vector512<byte> Avx512BWCompareEqual(Vector512<byte> a, Vector512<byte> b) => Avx512BW.CompareEqual(a, b);

    public static Vector512<byte> Avx512BWCompareGreaterThan(Vector512<byte> a, Vector512<byte> b) => Avx512BW.CompareGreaterThan(a, b);

    public static Vector512<byte> Avx512BWCompareGreaterThanOrEqual(Vector512<byte> a, Vector512<byte> b) => Avx512BW.CompareGreaterThanOrEqual(a, b);

    public static Vector512<byte> Avx512BWCompareLessThan(Vector512<byte> a, Vector512<byte> b) => Avx512BW.CompareLessThan(a, b);

    public static Vector512<byte> Avx512BWCompareLessThanOrEqual(Vector512<byte> a, Vector512<byte> b) => Avx512BW.CompareLessThanOrEqual(a, b);

    public static Vector512<byte> Avx512BWCompareNotEqual(Vector512<byte> a, Vector512<byte> b) => Avx512BW.CompareNotEqual(a, b);

    public static Vector256<byte> Avx512BWConvertToVector256Byte(Vector512<short> a) => Avx512BW.ConvertToVector256Byte(a);

    public static Vector256<byte> Avx512BWConvertToVector256ByteWithSaturation(Vector512<ushort> a) => Avx512BW.ConvertToVector256ByteWithSaturation(a);

    public static Vector256<sbyte> Avx512BWConvertToVector256SByte(Vector512<short> a) => Avx512BW.ConvertToVector256SByte(a);

    public static Vector256<sbyte> Avx512BWConvertToVector256SByteWithSaturation(Vector512<short> a) => Avx512BW.ConvertToVector256SByteWithSaturation(a);

    public static Vector512<short> Avx512BWConvertToVector512Int16(Vector256<sbyte> a) => Avx512BW.ConvertToVector512Int16(a);

    public static Vector512<ushort> Avx512BWConvertToVector512UInt16(Vector256<sbyte> a) => Avx512BW.ConvertToVector512UInt16(a);

    public static unsafe Vector512<sbyte> Avx512BWLoadVector512(Vector512<byte> place) => Avx512BW.LoadVector512((sbyte*)&place);

    public static Vector512<sbyte> Avx512BWMax(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.Max(a, b);

    public static Vector512<sbyte> Avx512BWMin(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.Min(a, b);

    public static long Avx512BWMoveMask(Vector512<byte> a) => Avx512BW.MoveMask(a);

    public static Vector512<int> Avx512BWMultiplyAddAdjacent(Vector512<short> a, Vector512<short> b) => Avx512BW.MultiplyAddAdjacent(a, b);

    public static Vector512<short> Avx512BWMultiplyHigh(Vector512<short> a, Vector512<short> b) => Avx512BW.MultiplyHigh(a, b);

    public static Vector512<short> Avx512BWMultiplyHighRoundScale(Vector512<short> a, Vector512<short> b) => Avx512BW.MultiplyHighRoundScale(a, b);

    public static Vector512<short> Avx512BWMultiplyLow(Vector512<short> a, Vector512<short> b) => Avx512BW.MultiplyLow(a, b);

    public static Vector512<sbyte> Avx512BWPackSignedSaturate(Vector512<short> a, Vector512<short> b) => Avx512BW.PackSignedSaturate(a, b);

    public static Vector512<byte> Avx512BWPackUnsignedSaturate(Vector512<short> a, Vector512<short> b) => Avx512BW.PackUnsignedSaturate(a, b);

    public static Vector512<short> Avx512BWPermuteVar32x16(Vector512<short> a, Vector512<short> b) => Avx512BW.PermuteVar32x16(a, b);

    public static Vector512<short> Avx512BWPermuteVar32x16x2(Vector512<short> a, Vector512<short> b, Vector512<short> c) => Avx512BW.PermuteVar32x16x2(a, b, c);

    public static Vector512<short> Avx512BWShiftLeftLogical1(Vector512<short> a, Vector128<short> b) => Avx512BW.ShiftLeftLogical(a, b);

    public static Vector512<short> Avx512BWShiftLeftLogical2(Vector512<short> a) => Avx512BW.ShiftLeftLogical(a, 27);

    public static Vector512<short> Avx512BWShiftLeftLogical3(Vector512<short> a, [ConstantExpected] byte b) => Avx512BW.ShiftLeftLogical(a, b);

    public static Vector512<sbyte> Avx512BWShiftLeftLogical128BitLane(Vector512<sbyte> a) => Avx512BW.ShiftLeftLogical128BitLane(a, 27);

    public static Vector512<short> Avx512BWShiftLeftLogicalVariable(Vector512<short> a, Vector512<ushort> b) => Avx512BW.ShiftLeftLogicalVariable(a, b);

    public static Vector512<short> Avx512BWShiftRightArithmetic1(Vector512<short> a, Vector128<short> b) => Avx512BW.ShiftRightArithmetic(a, b);

    public static Vector512<short> Avx512BWShiftRightArithmetic2(Vector512<short> a) => Avx512BW.ShiftRightArithmetic(a, 27);

    public static Vector512<short> Avx512BWShiftRightArithmetic3(Vector512<short> a, [ConstantExpected] byte b) => Avx512BW.ShiftRightArithmetic(a, b);

    public static Vector512<short> Avx512BWShiftRightArithmeticVariable(Vector512<short> a, Vector512<ushort> b) => Avx512BW.ShiftRightArithmeticVariable(a, b);

    public static Vector512<short> Avx512BWShiftRightLogical1(Vector512<short> a, Vector128<short> b) => Avx512BW.ShiftRightLogical(a, b);

    public static Vector512<short> Avx512BWShiftRightLogical2(Vector512<short> a) => Avx512BW.ShiftRightLogical(a, 27);

    public static Vector512<short> Avx512BWShiftRightLogical3(Vector512<short> a, [ConstantExpected] byte b) => Avx512BW.ShiftRightLogical(a, b);

    public static Vector512<sbyte> Avx512BWShiftRightLogical128BitLane(Vector512<sbyte> a) => Avx512BW.ShiftRightLogical128BitLane(a, 27);

    public static Vector512<short> Avx512BWShiftRightLogicalVariable(Vector512<short> a, Vector512<ushort> b) => Avx512BW.ShiftRightLogicalVariable(a, b);

    public static Vector512<sbyte> Avx512BWShuffle(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.Shuffle(a, b);

    public static Vector512<short> Avx512BWShuffleHigh(Vector512<short> a) => Avx512BW.ShuffleHigh(a, 27);

    public static Vector512<short> Avx512BWShuffleLow(Vector512<short> a) => Avx512BW.ShuffleLow(a, 27);

    public static Vector512<sbyte> Avx512BWSubtract(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.Subtract(a, b);

    public static Vector512<sbyte> Avx512BWSubtractSaturate(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.SubtractSaturate(a, b);

    public static Vector512<ushort> Avx512BWSumAbsoluteDifferences(Vector512<byte> a, Vector512<byte> b) => Avx512BW.SumAbsoluteDifferences(a, b);

    public static Vector512<sbyte> Avx512BWUnpackHigh(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.UnpackHigh(a, b);

    public static Vector512<sbyte> Avx512BWUnpackLow(Vector512<sbyte> a, Vector512<sbyte> b) => Avx512BW.UnpackLow(a, b);

    public static Vector128<byte> Avx512BWVLCompareGreaterThanOrEqual(Vector128<byte> a, Vector128<byte> b) => Avx512BW.VL.CompareGreaterThanOrEqual(a, b);

    public static Vector128<byte> Avx512BWVLCompareLessThan(Vector128<byte> a, Vector128<byte> b) => Avx512BW.VL.CompareLessThan(a, b);

    public static Vector128<byte> Avx512BWVLCompareLessThanOrEqual(Vector128<byte> a, Vector128<byte> b) => Avx512BW.VL.CompareLessThanOrEqual(a, b);

    public static Vector128<byte> Avx512BWVLCompareNotEqual(Vector128<byte> a, Vector128<byte> b) => Avx512BW.VL.CompareNotEqual(a, b);

    public static Vector128<byte> Avx512BWVLConvertToVector128Byte(Vector128<short> a) => Avx512BW.VL.ConvertToVector128Byte(a);

    public static Vector128<byte> Avx512BWVLConvertToVector128ByteWithSaturation(Vector128<ushort> a) => Avx512BW.VL.ConvertToVector128ByteWithSaturation(a);

    public static Vector128<sbyte> Avx512BWVLConvertToVector128SByte(Vector128<short> a) => Avx512BW.VL.ConvertToVector128SByte(a);

    public static Vector128<sbyte> Avx512BWVLConvertToVector128SByteWithSaturation(Vector128<short> a) => Avx512BW.VL.ConvertToVector128SByteWithSaturation(a);

    public static Vector256<short> Avx512BWVLPermuteVar16x16(Vector256<short> a, Vector256<short> b) => Avx512BW.VL.PermuteVar16x16(a, b);

    public static Vector256<short> Avx512BWVLPermuteVar16x16x2(Vector256<short> a, Vector256<short> b, Vector256<short> c) => Avx512BW.VL.PermuteVar16x16x2(a, b, c);

    public static Vector128<short> Avx512BWVLPermuteVar8x16(Vector128<short> a, Vector128<short> b) => Avx512BW.VL.PermuteVar8x16(a, b);

    public static Vector128<short> Avx512BWVLPermuteVar8x16x2(Vector128<short> a, Vector128<short> b, Vector128<short> c) => Avx512BW.VL.PermuteVar8x16x2(a, b, c);

    public static Vector512<int> Avx512CDDetectConflicts(Vector512<int> a) => Avx512CD.DetectConflicts(a);

    public static Vector512<int> Avx512CDLeadingZeroCount(Vector512<int> a) => Avx512CD.LeadingZeroCount(a);

    public static Vector128<int> Avx512CDVLDetectConflicts(Vector128<int> a) => Avx512CD.VL.DetectConflicts(a);

    public static Vector128<int> Avx512CDVLLeadingZeroCount(Vector128<int> a) => Avx512CD.VL.LeadingZeroCount(a);

    public static Vector512<float> Avx512DQAnd(Vector512<float> a, Vector512<float> b) => Avx512DQ.And(a, b);

    public static Vector512<float> Avx512DQAndNot(Vector512<float> a, Vector512<float> b) => Avx512DQ.AndNot(a, b);

    public static Vector512<int> Avx512DQBroadcastPairScalarToVector5121(Vector128<int> a) => Avx512DQ.BroadcastPairScalarToVector512(a);

    public static Vector512<float> Avx512DQBroadcastPairScalarToVector5122(Vector128<float> a) => Avx512DQ.BroadcastPairScalarToVector512(a);

    public static unsafe Vector512<long> Avx512DQBroadcastVector128ToVector5121(Vector512<byte> place) => Avx512DQ.BroadcastVector128ToVector512((long*)&place);

    public static unsafe Vector512<double> Avx512DQBroadcastVector128ToVector5122(Vector512<byte> place) => Avx512DQ.BroadcastVector128ToVector512((double*)&place);

    public static Vector256<float> Avx512DQConvertToVector256Single(Vector512<long> a) => Avx512DQ.ConvertToVector256Single(a);

    public static Vector512<double> Avx512DQConvertToVector512Double(Vector512<long> a) => Avx512DQ.ConvertToVector512Double(a);

    public static Vector512<long> Avx512DQConvertToVector512Int64(Vector256<float> a) => Avx512DQ.ConvertToVector512Int64(a);

    public static Vector512<long> Avx512DQConvertToVector512Int64WithTruncation(Vector256<float> a) => Avx512DQ.ConvertToVector512Int64WithTruncation(a);

    public static Vector512<ulong> Avx512DQConvertToVector512UInt64(Vector256<float> a) => Avx512DQ.ConvertToVector512UInt64(a);

    public static Vector512<ulong> Avx512DQConvertToVector512UInt64WithTruncation(Vector256<float> a) => Avx512DQ.ConvertToVector512UInt64WithTruncation(a);

    public static Vector128<long> Avx512DQExtractVector1281(Vector512<long> a) => Avx512DQ.ExtractVector128(a, 27);

    public static Vector128<double> Avx512DQExtractVector1282(Vector512<double> a) => Avx512DQ.ExtractVector128(a, 27);

    public static Vector256<int> Avx512DQExtractVector2561(Vector512<int> a) => Avx512DQ.ExtractVector256(a, 27);

    public static Vector256<float> Avx512DQExtractVector2562(Vector512<float> a) => Avx512DQ.ExtractVector256(a, 27);

    public static Vector512<long> Avx512DQInsertVector1281(Vector512<long> a, Vector128<long> b) => Avx512DQ.InsertVector128(a, b, 27);

    public static Vector512<double> Avx512DQInsertVector1282(Vector512<double> a, Vector128<double> b) => Avx512DQ.InsertVector128(a, b, 27);

    public static Vector512<int> Avx512DQInsertVector2561(Vector512<int> a, Vector256<int> b) => Avx512DQ.InsertVector256(a, b, 27);

    public static Vector512<float> Avx512DQInsertVector2562(Vector512<float> a, Vector256<float> b) => Avx512DQ.InsertVector256(a, b, 27);

    public static int Avx512DQMoveMask(Vector512<double> a) => Avx512DQ.MoveMask(a);

    public static Vector512<float> Avx512DQOr(Vector512<float> a, Vector512<float> b) => Avx512DQ.Or(a, b);

    public static Vector512<float> Avx512DQXor(Vector512<float> a, Vector512<float> b) => Avx512DQ.Xor(a, b);

    public static Vector128<int> Avx512DQVLBroadcastPairScalarToVector128(Vector128<int> a) => Avx512DQ.VL.BroadcastPairScalarToVector128(a);

    public static Vector256<int> Avx512DQVLBroadcastPairScalarToVector2561(Vector128<int> a) => Avx512DQ.VL.BroadcastPairScalarToVector256(a);

    public static Vector256<float> Avx512DQVLBroadcastPairScalarToVector2562(Vector128<float> a) => Avx512DQ.VL.BroadcastPairScalarToVector256(a);

    public static Vector128<double> Avx512DQVLConvertToVector128Double(Vector128<long> a) => Avx512DQ.VL.ConvertToVector128Double(a);

    public static Vector128<long> Avx512DQVLConvertToVector128Int64(Vector128<float> a) => Avx512DQ.VL.ConvertToVector128Int64(a);

    public static Vector128<long> Avx512DQVLConvertToVector128Int64WithTruncation(Vector128<float> a) => Avx512DQ.VL.ConvertToVector128Int64WithTruncation(a);

    public static Vector128<ulong> Avx512DQVLConvertToVector128UInt64(Vector128<float> a) => Avx512DQ.VL.ConvertToVector128UInt64(a);

    public static Vector128<ulong> Avx512DQVLConvertToVector128UInt64WithTruncation(Vector128<float> a) => Avx512DQ.VL.ConvertToVector128UInt64WithTruncation(a);

    public static Vector256<long> Avx512DQVLConvertToVector256Int64(Vector128<float> a) => Avx512DQ.VL.ConvertToVector256Int64(a);

    public static Vector256<long> Avx512DQVLConvertToVector256Int64WithTruncation(Vector128<float> a) => Avx512DQ.VL.ConvertToVector256Int64WithTruncation(a);

    public static Vector256<ulong> Avx512DQVLConvertToVector256UInt64(Vector128<float> a) => Avx512DQ.VL.ConvertToVector256UInt64(a);

    public static Vector256<ulong> Avx512DQVLConvertToVector256UInt64WithTruncation(Vector128<float> a) => Avx512DQ.VL.ConvertToVector256UInt64WithTruncation(a);

    public static Vector512<double> Avx512FAdd(Vector512<double> a, Vector512<double> b) => Avx512F.Add(a, b);

    public static Vector512<int> Avx512FAlignRight32(Vector512<int> a, Vector512<int> b) => Avx512F.AlignRight32(a, b, 27);

    public static Vector512<long> Avx512FAlignRight64(Vector512<long> a, Vector512<long> b) => Avx512F.AlignRight64(a, b, 27);

    public static Vector512<byte> Avx512FAnd(Vector512<byte> a, Vector512<byte> b) => Avx512F.And(a, b);

    public static Vector512<byte> Avx512FAndNot(Vector512<byte> a, Vector512<byte> b) => Avx512F.AndNot(a, b);

    public static Vector512<double> Avx512FBlendVariable(Vector512<double> a, Vector512<double> b, Vector512<double> c) => Avx512F.BlendVariable(a, b, c);

    public static Vector512<float> Avx512FBroadcastScalarToVector512(Vector128<float> a) => Avx512F.BroadcastScalarToVector512(a);

    public static Vector512<double> Avx512FCompare(Vector512<double> a, Vector512<double> b) => Avx512F.Compare(a, b, (FloatComparisonMode)3);

    public static Vector512<double> Avx512FCompareEqual(Vector512<double> a, Vector512<double> b) => Avx512F.CompareEqual(a, b);

    public static Vector512<double> Avx512FCompareGreaterThan(Vector512<double> a, Vector512<double> b) => Avx512F.CompareGreaterThan(a, b);

    public static Vector512<double> Avx512FCompareGreaterThanOrEqual(Vector512<double> a, Vector512<double> b) => Avx512F.CompareGreaterThanOrEqual(a, b);

    public static Vector512<double> Avx512FCompareLessThan(Vector512<double> a, Vector512<double> b) => Avx512F.CompareLessThan(a, b);

    public static Vector512<double> Avx512FCompareLessThanOrEqual(Vector512<double> a, Vector512<double> b) => Avx512F.CompareLessThanOrEqual(a, b);

    public static Vector512<double> Avx512FCompareNotEqual(Vector512<double> a, Vector512<double> b) => Avx512F.CompareNotEqual(a, b);

    public static Vector512<double> Avx512FCompareNotGreaterThan(Vector512<double> a, Vector512<double> b) => Avx512F.CompareNotGreaterThan(a, b);

    public static Vector512<double> Avx512FCompareNotGreaterThanOrEqual(Vector512<double> a, Vector512<double> b) => Avx512F.CompareNotGreaterThanOrEqual(a, b);

    public static Vector512<double> Avx512FCompareNotLessThan(Vector512<double> a, Vector512<double> b) => Avx512F.CompareNotLessThan(a, b);

    public static Vector512<double> Avx512FCompareNotLessThanOrEqual(Vector512<double> a, Vector512<double> b) => Avx512F.CompareNotLessThanOrEqual(a, b);

    public static Vector512<double> Avx512FCompareOrdered(Vector512<double> a, Vector512<double> b) => Avx512F.CompareOrdered(a, b);

    public static Vector512<double> Avx512FCompareUnordered(Vector512<double> a, Vector512<double> b) => Avx512F.CompareUnordered(a, b);

    public static Vector128<double> Avx512FConvertScalarToVector128Double(Vector128<double> a, uint b) => Avx512F.ConvertScalarToVector128Double(a, b);

    public static Vector128<float> Avx512FConvertScalarToVector128Single(Vector128<float> a, uint b) => Avx512F.ConvertScalarToVector128Single(a, b);

    public static uint Avx512FConvertToUInt32(Vector128<float> a) => Avx512F.ConvertToUInt32(a);

    public static uint Avx512FConvertToUInt32WithTruncation(Vector128<float> a) => Avx512F.ConvertToUInt32WithTruncation(a);

    public static Vector128<byte> Avx512FConvertToVector128Byte(Vector512<int> a) => Avx512F.ConvertToVector128Byte(a);

    public static Vector128<byte> Avx512FConvertToVector128ByteWithSaturation(Vector512<uint> a) => Avx512F.ConvertToVector128ByteWithSaturation(a);

    public static Vector128<short> Avx512FConvertToVector128Int16(Vector512<long> a) => Avx512F.ConvertToVector128Int16(a);

    public static Vector128<short> Avx512FConvertToVector128Int16WithSaturation(Vector512<long> a) => Avx512F.ConvertToVector128Int16WithSaturation(a);

    public static Vector128<sbyte> Avx512FConvertToVector128SByte(Vector512<int> a) => Avx512F.ConvertToVector128SByte(a);

    public static Vector128<sbyte> Avx512FConvertToVector128SByteWithSaturation(Vector512<int> a) => Avx512F.ConvertToVector128SByteWithSaturation(a);

    public static Vector128<ushort> Avx512FConvertToVector128UInt16(Vector512<long> a) => Avx512F.ConvertToVector128UInt16(a);

    public static Vector128<ushort> Avx512FConvertToVector128UInt16WithSaturation(Vector512<ulong> a) => Avx512F.ConvertToVector128UInt16WithSaturation(a);

    public static Vector256<short> Avx512FConvertToVector256Int16(Vector512<int> a) => Avx512F.ConvertToVector256Int16(a);

    public static Vector256<short> Avx512FConvertToVector256Int16WithSaturation(Vector512<int> a) => Avx512F.ConvertToVector256Int16WithSaturation(a);

    public static Vector256<int> Avx512FConvertToVector256Int321(Vector512<double> a) => Avx512F.ConvertToVector256Int32(a);

    public static Vector256<int> Avx512FConvertToVector256Int322(Vector512<long> a) => Avx512F.ConvertToVector256Int32(a);

    public static Vector256<int> Avx512FConvertToVector256Int32WithSaturation(Vector512<long> a) => Avx512F.ConvertToVector256Int32WithSaturation(a);

    public static Vector256<int> Avx512FConvertToVector256Int32WithTruncation(Vector512<double> a) => Avx512F.ConvertToVector256Int32WithTruncation(a);

    public static Vector256<ushort> Avx512FConvertToVector256UInt16(Vector512<int> a) => Avx512F.ConvertToVector256UInt16(a);

    public static Vector256<ushort> Avx512FConvertToVector256UInt16WithSaturation(Vector512<uint> a) => Avx512F.ConvertToVector256UInt16WithSaturation(a);

    public static Vector256<uint> Avx512FConvertToVector256UInt321(Vector512<double> a) => Avx512F.ConvertToVector256UInt32(a);

    public static Vector256<uint> Avx512FConvertToVector256UInt322(Vector512<long> a) => Avx512F.ConvertToVector256UInt32(a);

    public static Vector256<uint> Avx512FConvertToVector256UInt32WithSaturation(Vector512<ulong> a) => Avx512F.ConvertToVector256UInt32WithSaturation(a);

    public static Vector256<uint> Avx512FConvertToVector256UInt32WithTruncation(Vector512<double> a) => Avx512F.ConvertToVector256UInt32WithTruncation(a);

    public static Vector512<int> Avx512FConvertToVector512Int321(Vector128<sbyte> a) => Avx512F.ConvertToVector512Int32(a);

    public static Vector512<int> Avx512FConvertToVector512Int322(Vector512<float> a) => Avx512F.ConvertToVector512Int32(a);

    public static Vector512<int> Avx512FConvertToVector512Int32WithTruncation(Vector512<float> a) => Avx512F.ConvertToVector512Int32WithTruncation(a);

    public static Vector512<long> Avx512FConvertToVector512Int64(Vector128<sbyte> a) => Avx512F.ConvertToVector512Int64(a);

    public static Vector512<float> Avx512FConvertToVector512Single(Vector512<int> a) => Avx512F.ConvertToVector512Single(a);

    public static Vector512<uint> Avx512FConvertToVector512UInt321(Vector128<sbyte> a) => Avx512F.ConvertToVector512UInt32(a);

    public static Vector512<uint> Avx512FConvertToVector512UInt322(Vector512<float> a) => Avx512F.ConvertToVector512UInt32(a);

    public static Vector512<uint> Avx512FConvertToVector512UInt32WithTruncation(Vector512<float> a) => Avx512F.ConvertToVector512UInt32WithTruncation(a);

    public static Vector512<ulong> Avx512FConvertToVector512UInt64(Vector128<sbyte> a) => Avx512F.ConvertToVector512UInt64(a);

    public static Vector512<float> Avx512FDivide(Vector512<float> a, Vector512<float> b) => Avx512F.Divide(a, b);

    public static Vector512<float> Avx512FDuplicateEvenIndexed(Vector512<float> a) => Avx512F.DuplicateEvenIndexed(a);

    public static Vector512<float> Avx512FDuplicateOddIndexed(Vector512<float> a) => Avx512F.DuplicateOddIndexed(a);

    public static Vector512<float> Avx512FFusedMultiplyAdd(Vector512<float> a, Vector512<float> b, Vector512<float> c) => Avx512F.FusedMultiplyAdd(a, b, c);

    public static Vector512<float> Avx512FFusedMultiplyAddNegated(Vector512<float> a, Vector512<float> b, Vector512<float> c) => Avx512F.FusedMultiplyAddNegated(a, b, c);

    public static Vector512<float> Avx512FFusedMultiplyAddSubtract(Vector512<float> a, Vector512<float> b, Vector512<float> c) => Avx512F.FusedMultiplyAddSubtract(a, b, c);

    public static Vector512<float> Avx512FFusedMultiplySubtract(Vector512<float> a, Vector512<float> b, Vector512<float> c) => Avx512F.FusedMultiplySubtract(a, b, c);

    public static Vector512<float> Avx512FFusedMultiplySubtractAdd(Vector512<float> a, Vector512<float> b, Vector512<float> c) => Avx512F.FusedMultiplySubtractAdd(a, b, c);

    public static Vector512<float> Avx512FFusedMultiplySubtractNegated(Vector512<float> a, Vector512<float> b, Vector512<float> c) => Avx512F.FusedMultiplySubtractNegated(a, b, c);

    public static unsafe Vector512<float> Avx512FLoadVector512(Vector512<byte> place) => Avx512F.LoadVector512((float*)&place);

    public static Vector512<float> Avx512FMax(Vector512<float> a, Vector512<float> b) => Avx512F.Max(a, b);

    public static Vector512<float> Avx512FMin(Vector512<float> a, Vector512<float> b) => Avx512F.Min(a, b);

    public static Vector512<long> Avx512FMultiply1(Vector512<int> a, Vector512<int> b) => Avx512F.Multiply(a, b);

    public static Vector512<float> Avx512FMultiply2(Vector512<float> a, Vector512<float> b) => Avx512F.Multiply(a, b);

    public static Vector512<byte> Avx512FOr(Vector512<byte> a, Vector512<byte> b) => Avx512F.Or(a, b);

    public static Vector512<double> Avx512FPermute2x64(Vector512<double> a) => Avx512F.Permute2x64(a, 27);

    public static Vector512<float> Avx512FPermute4x32(Vector512<float> a) => Avx512F.Permute4x32(a, 27);

    public static Vector512<long> Avx512FPermute4x641(Vector512<long> a) => Avx512F.Permute4x64(a, 27);

    public static Vector512<double> Avx512FPermute4x642(Vector512<double> a) => Avx512F.Permute4x64(a, 27);

    public static Vector512<int> Avx512FPermuteVar16x321(Vector512<int> a, Vector512<int> b) => Avx512F.PermuteVar16x32(a, b);

    public static Vector512<float> Avx512FPermuteVar16x322(Vector512<float> a, Vector512<int> b) => Avx512F.PermuteVar16x32(a, b);

    public static Vector512<int> Avx512FPermuteVar16x32x21(Vector512<int> a, Vector512<int> b, Vector512<int> c) => Avx512F.PermuteVar16x32x2(a, b, c);

    public static Vector512<float> Avx512FPermuteVar16x32x22(Vector512<float> a, Vector512<int> b, Vector512<float> c) => Avx512F.PermuteVar16x32x2(a, b, c);

    public static Vector512<double> Avx512FPermuteVar2x64(Vector512<double> a, Vector512<long> b) => Avx512F.PermuteVar2x64(a, b);

    public static Vector512<float> Avx512FPermuteVar4x32(Vector512<float> a, Vector512<int> b) => Avx512F.PermuteVar4x32(a, b);

    public static Vector512<long> Avx512FPermuteVar8x641(Vector512<long> a, Vector512<long> b) => Avx512F.PermuteVar8x64(a, b);

    public static Vector512<double> Avx512FPermuteVar8x642(Vector512<double> a, Vector512<long> b) => Avx512F.PermuteVar8x64(a, b);

    public static Vector512<long> Avx512FPermuteVar8x64x21(Vector512<long> a, Vector512<long> b, Vector512<long> c) => Avx512F.PermuteVar8x64x2(a, b, c);

    public static Vector512<double> Avx512FPermuteVar8x64x22(Vector512<double> a, Vector512<long> b, Vector512<double> c) => Avx512F.PermuteVar8x64x2(a, b, c);

    public static Vector512<int> Avx512FRotateLeft1(Vector512<int> a) => Avx512F.RotateLeft(a, 27);

    public static Vector512<int> Avx512FRotateLeft2(Vector512<int> a, [ConstantExpected] byte b) => Avx512F.RotateLeft(a, b);

    public static Vector512<int> Avx512FRotateLeftVariable(Vector512<int> a, Vector512<uint> b) => Avx512F.RotateLeftVariable(a, b);

    public static Vector512<int> Avx512FRotateRight1(Vector512<int> a) => Avx512F.RotateRight(a, 27);

    public static Vector512<int> Avx512FRotateRight2(Vector512<int> a, [ConstantExpected] byte b) => Avx512F.RotateRight(a, b);

    public static Vector512<int> Avx512FRotateRightVariable(Vector512<int> a, Vector512<uint> b) => Avx512F.RotateRightVariable(a, b);

    public static Vector512<int> Avx512FShuffle1(Vector512<int> a) => Avx512F.Shuffle(a, 27);

    public static Vector512<float> Avx512FShuffle2(Vector512<float> a, Vector512<float> b) => Avx512F.Shuffle(a, b, 27);

    public static Vector512<double> Avx512FShuffle4x1281(Vector512<double> a, Vector512<double> b) => Avx512F.Shuffle4x128(a, b, 27);

    public static Vector512<int> Avx512FShuffle4x1282(Vector512<int> a, Vector512<int> b) => Avx512F.Shuffle4x128(a, b, 27);

    public static Vector512<float> Avx512FSqrt(Vector512<float> a) => Avx512F.Sqrt(a);

    public static Vector512<float> Avx512FSubtract(Vector512<float> a, Vector512<float> b) => Avx512F.Subtract(a, b);

    public static Vector512<sbyte> Avx512FTernaryLogic1(Vector512<sbyte> a, Vector512<sbyte> b, Vector512<sbyte> c) => Avx512F.TernaryLogic(a, b, c, 27);

    public static Vector512<float> Avx512FTernaryLogic2(Vector512<float> a, Vector512<float> b, Vector512<float> c) => Avx512F.TernaryLogic(a, b, c, 27);

    public static Vector512<float> Avx512FUnpackHigh(Vector512<float> a, Vector512<float> b) => Avx512F.UnpackHigh(a, b);

    public static Vector512<float> Avx512FUnpackLow(Vector512<float> a, Vector512<float> b) => Avx512F.UnpackLow(a, b);

    public static Vector512<byte> Avx512FXor(Vector512<byte> a, Vector512<byte> b) => Avx512F.Xor(a, b);

    public static Vector128<int> Avx512FVLAlignRight32(Vector128<int> a, Vector128<int> b) => Avx512F.VL.AlignRight32(a, b, 27);

    public static Vector128<long> Avx512FVLAlignRight64(Vector128<long> a, Vector128<long> b) => Avx512F.VL.AlignRight64(a, b, 27);

    public static Vector128<short> Avx512FVLConvertToVector128Int16(Vector128<int> a) => Avx512F.VL.ConvertToVector128Int16(a);

    public static Vector128<short> Avx512FVLConvertToVector128Int16WithSaturation(Vector128<int> a) => Avx512F.VL.ConvertToVector128Int16WithSaturation(a);

    public static Vector128<int> Avx512FVLConvertToVector128Int32(Vector128<long> a) => Avx512F.VL.ConvertToVector128Int32(a);

    public static Vector128<int> Avx512FVLConvertToVector128Int32WithSaturation(Vector128<long> a) => Avx512F.VL.ConvertToVector128Int32WithSaturation(a);

    public static Vector128<ushort> Avx512FVLConvertToVector128UInt16(Vector128<int> a) => Avx512F.VL.ConvertToVector128UInt16(a);

    public static Vector128<ushort> Avx512FVLConvertToVector128UInt16WithSaturation(Vector128<uint> a) => Avx512F.VL.ConvertToVector128UInt16WithSaturation(a);

    public static Vector128<uint> Avx512FVLConvertToVector128UInt321(Vector128<long> a) => Avx512F.VL.ConvertToVector128UInt32(a);

    public static Vector128<uint> Avx512FVLConvertToVector128UInt322(Vector128<float> a) => Avx512F.VL.ConvertToVector128UInt32(a);

    public static Vector128<uint> Avx512FVLConvertToVector128UInt32WithSaturation(Vector128<ulong> a) => Avx512F.VL.ConvertToVector128UInt32WithSaturation(a);

    public static Vector128<uint> Avx512FVLConvertToVector128UInt32WithTruncation(Vector128<float> a) => Avx512F.VL.ConvertToVector128UInt32WithTruncation(a);

    public static Vector256<uint> Avx512FVLConvertToVector256UInt32(Vector256<float> a) => Avx512F.VL.ConvertToVector256UInt32(a);

    public static Vector256<uint> Avx512FVLConvertToVector256UInt32WithTruncation(Vector256<float> a) => Avx512F.VL.ConvertToVector256UInt32WithTruncation(a);

    public static Vector128<long> Avx512FVLPermuteVar2x64x21(Vector128<long> a, Vector128<long> b, Vector128<long> c) => Avx512F.VL.PermuteVar2x64x2(a, b, c);

    public static Vector128<double> Avx512FVLPermuteVar2x64x22(Vector128<double> a, Vector128<long> b, Vector128<double> c) => Avx512F.VL.PermuteVar2x64x2(a, b, c);

    public static Vector128<int> Avx512FVLPermuteVar4x32x21(Vector128<int> a, Vector128<int> b, Vector128<int> c) => Avx512F.VL.PermuteVar4x32x2(a, b, c);

    public static Vector128<float> Avx512FVLPermuteVar4x32x22(Vector128<float> a, Vector128<int> b, Vector128<float> c) => Avx512F.VL.PermuteVar4x32x2(a, b, c);

    public static Vector256<long> Avx512FVLPermuteVar4x641(Vector256<long> a, Vector256<long> b) => Avx512F.VL.PermuteVar4x64(a, b);

    public static Vector256<double> Avx512FVLPermuteVar4x642(Vector256<double> a, Vector256<long> b) => Avx512F.VL.PermuteVar4x64(a, b);

    public static Vector256<long> Avx512FVLPermuteVar4x64x21(Vector256<long> a, Vector256<long> b, Vector256<long> c) => Avx512F.VL.PermuteVar4x64x2(a, b, c);

    public static Vector256<double> Avx512FVLPermuteVar4x64x22(Vector256<double> a, Vector256<long> b, Vector256<double> c) => Avx512F.VL.PermuteVar4x64x2(a, b, c);

    public static Vector256<int> Avx512FVLPermuteVar8x32x21(Vector256<int> a, Vector256<int> b, Vector256<int> c) => Avx512F.VL.PermuteVar8x32x2(a, b, c);

    public static Vector256<float> Avx512FVLPermuteVar8x32x22(Vector256<float> a, Vector256<int> b, Vector256<float> c) => Avx512F.VL.PermuteVar8x32x2(a, b, c);

    public static Vector128<int> Avx512FVLRotateLeft1(Vector128<int> a) => Avx512F.VL.RotateLeft(a, 27);

    public static Vector128<int> Avx512FVLRotateLeft2(Vector128<int> a, [ConstantExpected] byte b) => Avx512F.VL.RotateLeft(a, b);

    public static Vector128<int> Avx512FVLRotateLeftVariable(Vector128<int> a, Vector128<uint> b) => Avx512F.VL.RotateLeftVariable(a, b);

    public static Vector128<int> Avx512FVLRotateRight1(Vector128<int> a) => Avx512F.VL.RotateRight(a, 27);

    public static Vector128<int> Avx512FVLRotateRight2(Vector128<int> a, [ConstantExpected] byte b) => Avx512F.VL.RotateRight(a, b);

    public static Vector128<int> Avx512FVLRotateRightVariable(Vector128<int> a, Vector128<uint> b) => Avx512F.VL.RotateRightVariable(a, b);

    public static Vector256<double> Avx512FVLShuffle2x1281(Vector256<double> a, Vector256<double> b) => Avx512F.VL.Shuffle2x128(a, b, 27);

    public static Vector256<int> Avx512FVLShuffle2x1282(Vector256<int> a, Vector256<int> b) => Avx512F.VL.Shuffle2x128(a, b, 27);

    public static Vector128<sbyte> Avx512FVLTernaryLogic1(Vector128<sbyte> a, Vector128<sbyte> b, Vector128<sbyte> c) => Avx512F.VL.TernaryLogic(a, b, c, 27);

    public static Vector128<float> Avx512FVLTernaryLogic2(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Avx512F.VL.TernaryLogic(a, b, c, 27);

    public static ulong Avx512FX64ConvertToUInt64(Vector128<float> a) => Avx512F.X64.ConvertToUInt64(a);

    public static ulong Avx512FX64ConvertToUInt64WithTruncation(Vector128<float> a) => Avx512F.X64.ConvertToUInt64WithTruncation(a);

    public static uint Bmi1BitFieldExtract1(uint a, byte b, byte c) => Bmi1.BitFieldExtract(a, b, c);

    public static uint Bmi1BitFieldExtract2(uint a, ushort b) => Bmi1.BitFieldExtract(a, b);

    public static uint Bmi1ExtractLowestSetBit(uint a) => Bmi1.ExtractLowestSetBit(a);

    public static uint Bmi1GetMaskUpToLowestSetBit(uint a) => Bmi1.GetMaskUpToLowestSetBit(a);

    public static uint Bmi1ResetLowestSetBit(uint a) => Bmi1.ResetLowestSetBit(a);

    public static uint Bmi1TrailingZeroCount(uint a) => Bmi1.TrailingZeroCount(a);

    public static uint Bmi2MultiplyNoFlags(uint a, uint b) => Bmi2.MultiplyNoFlags(a, b);

    public static uint Bmi2ParallelBitDeposit(uint a, uint b) => Bmi2.ParallelBitDeposit(a, b);

    public static uint Bmi2ParallelBitExtract(uint a, uint b) => Bmi2.ParallelBitExtract(a, b);

    public static uint Bmi2ZeroHighBits(uint a, uint b) => Bmi2.ZeroHighBits(a, b);

    public static Vector128<float> FmaMultiplyAdd(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplyAdd(a, b, c);

    public static Vector128<float> FmaMultiplyAddNegated(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplyAddNegated(a, b, c);

    public static Vector128<float> FmaMultiplyAddNegatedScalar(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplyAddNegatedScalar(a, b, c);

    public static Vector128<float> FmaMultiplyAddScalar(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplyAddScalar(a, b, c);

    public static Vector128<float> FmaMultiplyAddSubtract(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplyAddSubtract(a, b, c);

    public static Vector128<float> FmaMultiplySubtract(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplySubtract(a, b, c);

    public static Vector128<float> FmaMultiplySubtractAdd(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplySubtractAdd(a, b, c);

    public static Vector128<float> FmaMultiplySubtractNegated(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplySubtractNegated(a, b, c);

    public static Vector128<float> FmaMultiplySubtractNegatedScalar(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplySubtractNegatedScalar(a, b, c);

    public static Vector128<float> FmaMultiplySubtractScalar(Vector128<float> a, Vector128<float> b, Vector128<float> c) => Fma.MultiplySubtractScalar(a, b, c);

    public static Vector128<long> PclmulqdqCarrylessMultiply(Vector128<long> a, Vector128<long> b) => Pclmulqdq.CarrylessMultiply(a, b, 27);

    public static uint PopcntPopCount(uint a) => Popcnt.PopCount(a);

    public static Vector128<float> SseAddScalar(Vector128<float> a, Vector128<float> b) => Sse.AddScalar(a, b);

    public static Vector128<float> SseCompareScalarEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarEqual(a, b);

    public static Vector128<float> SseCompareScalarGreaterThan(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarGreaterThan(a, b);

    public static Vector128<float> SseCompareScalarGreaterThanOrEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarGreaterThanOrEqual(a, b);

    public static Vector128<float> SseCompareScalarLessThan(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarLessThan(a, b);

    public static Vector128<float> SseCompareScalarLessThanOrEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarLessThanOrEqual(a, b);

    public static Vector128<float> SseCompareScalarNotEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarNotEqual(a, b);

    public static Vector128<float> SseCompareScalarNotGreaterThan(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarNotGreaterThan(a, b);

    public static Vector128<float> SseCompareScalarNotGreaterThanOrEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarNotGreaterThanOrEqual(a, b);

    public static Vector128<float> SseCompareScalarNotLessThan(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarNotLessThan(a, b);

    public static Vector128<float> SseCompareScalarNotLessThanOrEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarNotLessThanOrEqual(a, b);

    public static Vector128<float> SseCompareScalarOrdered(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarOrdered(a, b);

    public static bool SseCompareScalarOrderedEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarOrderedEqual(a, b);

    public static bool SseCompareScalarOrderedGreaterThan(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarOrderedGreaterThan(a, b);

    public static bool SseCompareScalarOrderedGreaterThanOrEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarOrderedGreaterThanOrEqual(a, b);

    public static bool SseCompareScalarOrderedLessThan(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarOrderedLessThan(a, b);

    public static bool SseCompareScalarOrderedLessThanOrEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarOrderedLessThanOrEqual(a, b);

    public static bool SseCompareScalarOrderedNotEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarOrderedNotEqual(a, b);

    public static Vector128<float> SseCompareScalarUnordered(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarUnordered(a, b);

    public static bool SseCompareScalarUnorderedEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarUnorderedEqual(a, b);

    public static bool SseCompareScalarUnorderedGreaterThan(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarUnorderedGreaterThan(a, b);

    public static bool SseCompareScalarUnorderedGreaterThanOrEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarUnorderedGreaterThanOrEqual(a, b);

    public static bool SseCompareScalarUnorderedLessThan(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarUnorderedLessThan(a, b);

    public static bool SseCompareScalarUnorderedLessThanOrEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarUnorderedLessThanOrEqual(a, b);

    public static bool SseCompareScalarUnorderedNotEqual(Vector128<float> a, Vector128<float> b) => Sse.CompareScalarUnorderedNotEqual(a, b);

    public static int SseConvertToInt32(Vector128<float> a) => Sse.ConvertToInt32(a);

    public static int SseConvertToInt32WithTruncation(Vector128<float> a) => Sse.ConvertToInt32WithTruncation(a);

    public static Vector128<float> SseDivideScalar(Vector128<float> a, Vector128<float> b) => Sse.DivideScalar(a, b);

    public static unsafe Vector128<float> SseLoadHigh(Vector128<float> a, Vector512<byte> place) => Sse.LoadHigh(a, (float*)&place);

    public static unsafe Vector128<float> SseLoadLow(Vector128<float> a, Vector512<byte> place) => Sse.LoadLow(a, (float*)&place);

    public static unsafe Vector128<float> SseLoadScalarVector128(Vector512<byte> place) => Sse.LoadScalarVector128((float*)&place);

    public static unsafe Vector128<float> SseLoadVector128(Vector512<byte> place) => Sse.LoadVector128((float*)&place);

    public static Vector128<float> SseMaxScalar(Vector128<float> a, Vector128<float> b) => Sse.MaxScalar(a, b);

    public static Vector128<float> SseMinScalar(Vector128<float> a, Vector128<float> b) => Sse.MinScalar(a, b);

    public static Vector128<float> SseMoveHighToLow(Vector128<float> a, Vector128<float> b) => Sse.MoveHighToLow(a, b);

    public static Vector128<float> SseMoveLowToHigh(Vector128<float> a, Vector128<float> b) => Sse.MoveLowToHigh(a, b);

    public static Vector128<float> SseMoveScalar(Vector128<float> a, Vector128<float> b) => Sse.MoveScalar(a, b);

    public static Vector128<float> SseMultiplyScalar(Vector128<float> a, Vector128<float> b) => Sse.MultiplyScalar(a, b);

    public static Vector128<float> SseSqrtScalar1(Vector128<float> a) => Sse.SqrtScalar(a);

    public static Vector128<float> SseSqrtScalar2(Vector128<float> a, Vector128<float> b) => Sse.SqrtScalar(a, b);

    public static void SseStoreFence() => Sse.StoreFence();

    public static unsafe Vector512<byte> SseStoreHigh(Vector128<float> a, Vector512<byte> place) { Sse.StoreHigh((float*)&place, a); return place; }

    public static unsafe Vector512<byte> SseStoreLow(Vector128<float> a, Vector512<byte> place) { Sse.StoreLow((float*)&place, a); return place; }

    public static unsafe Vector512<byte> SseStoreScalar(Vector128<float> a, Vector512<byte> place) { Sse.StoreScalar((float*)&place, a); return place; }

    public static Vector128<float> SseSubtractScalar(Vector128<float> a, Vector128<float> b) => Sse.SubtractScalar(a, b);

    public static long SseX64ConvertToInt64(Vector128<float> a) => Sse.X64.ConvertToInt64(a);

    public static long SseX64ConvertToInt64WithTruncation(Vector128<float> a) => Sse.X64.ConvertToInt64WithTruncation(a);

    public static Vector128<int> Sse2ConvertScalarToVector128Int32(int a) => Sse2.ConvertScalarToVector128Int32(a);

    public static Vector128<uint> Sse2ConvertScalarToVector128UInt32(uint a) => Sse2.ConvertScalarToVector128UInt32(a);

    public static ushort Sse2Extract(Vector128<ushort> a) => Sse2.Extract(a, 27);

    public static Vector128<short> Sse2Insert(Vector128<short> a, short b) => Sse2.Insert(a, b, 27);

    public static void Sse2LoadFence() => Sse2.LoadFence();

    public static unsafe Vector128<int> Sse2LoadScalarVector128(Vector512<byte> place) => Sse2.LoadScalarVector128((int*)&place);

    public static unsafe Vector128<sbyte> Sse2LoadVector128(Vector512<byte> place) => Sse2.LoadVector128((sbyte*)&place);

    public static void Sse2MemoryFence() => Sse2.MemoryFence();

    public static Vector128<long> Sse2MoveScalar(Vector128<long> a) => Sse2.MoveScalar(a);

    public static unsafe Vector512<byte> Sse2StoreNonTemporal(int a, Vector512<byte> place) { Sse2.StoreNonTemporal((int*)&place, a); return place; }

    public static unsafe Vector512<byte> Sse2StoreScalar(Vector128<int> a, Vector512<byte> place) { Sse2.StoreScalar((int*)&place, a); return place; }

    public static Vector128<long> Sse2X64ConvertScalarToVector128Int64(long a) => Sse2.X64.ConvertScalarToVector128Int64(a);

    public static Vector128<ulong> Sse2X64ConvertScalarToVector128UInt64(ulong a) => Sse2.X64.ConvertScalarToVector128UInt64(a);

    public static long Sse2X64ConvertToInt64(Vector128<long> a) => Sse2.X64.ConvertToInt64(a);

    public static ulong Sse2X64ConvertToUInt64(Vector128<ulong> a) => Sse2.X64.ConvertToUInt64(a);

    public static unsafe Vector128<double> Sse3LoadAndDuplicateToVector128(Vector512<byte> place) => Sse3.LoadAndDuplicateToVector128((double*)&place);

    public static unsafe Vector128<sbyte> Sse3LoadDquVector128(Vector512<byte> place) => Sse3.LoadDquVector128((sbyte*)&place);

    public static Vector128<double> Sse3MoveAndDuplicate(Vector128<double> a) => Sse3.MoveAndDuplicate(a);

    public static Vector128<float> Sse3MoveHighAndDuplicate(Vector128<float> a) => Sse3.MoveHighAndDuplicate(a);

    public static Vector128<float> Sse3MoveLowAndDuplicate(Vector128<float> a) => Sse3.MoveLowAndDuplicate(a);

    public static Vector128<float> Sse41CeilingScalar1(Vector128<float> a) => Sse41.CeilingScalar(a);

    public static Vector128<float> Sse41CeilingScalar2(Vector128<float> a, Vector128<float> b) => Sse41.CeilingScalar(a, b);

    public static Vector128<long> Sse41ConvertToVector128Int64(Vector128<sbyte> a) => Sse41.ConvertToVector128Int64(a);

    public static float Sse41Extract(Vector128<float> a) => Sse41.Extract(a, 27);

    public static Vector128<float> Sse41FloorScalar1(Vector128<float> a) => Sse41.FloorScalar(a);

    public static Vector128<float> Sse41FloorScalar2(Vector128<float> a, Vector128<float> b) => Sse41.FloorScalar(a, b);

    public static Vector128<float> Sse41RoundCurrentDirectionScalar1(Vector128<float> a) => Sse41.RoundCurrentDirectionScalar(a);

    public static Vector128<float> Sse41RoundCurrentDirectionScalar2(Vector128<float> a, Vector128<float> b) => Sse41.RoundCurrentDirectionScalar(a, b);

    public static Vector128<float> Sse41RoundToNearestIntegerScalar1(Vector128<float> a) => Sse41.RoundToNearestIntegerScalar(a);

    public static Vector128<float> Sse41RoundToNearestIntegerScalar2(Vector128<float> a, Vector128<float> b) => Sse41.RoundToNearestIntegerScalar(a, b);

    public static Vector128<float> Sse41RoundToNegativeInfinityScalar1(Vector128<float> a) => Sse41.RoundToNegativeInfinityScalar(a);

    public static Vector128<float> Sse41RoundToNegativeInfinityScalar2(Vector128<float> a, Vector128<float> b) => Sse41.RoundToNegativeInfinityScalar(a, b);

    public static Vector128<float> Sse41RoundToPositiveInfinityScalar1(Vector128<float> a) => Sse41.RoundToPositiveInfinityScalar(a);

    public static Vector128<float> Sse41RoundToPositiveInfinityScalar2(Vector128<float> a, Vector128<float> b) => Sse41.RoundToPositiveInfinityScalar(a, b);

    public static Vector128<float> Sse41RoundToZeroScalar1(Vector128<float> a) => Sse41.RoundToZeroScalar(a);

    public static Vector128<float> Sse41RoundToZeroScalar2(Vector128<float> a, Vector128<float> b) => Sse41.RoundToZeroScalar(a, b);

    public static uint Sse42Crc32(uint a, byte b) => Sse42.Crc32(a, b);
}
