// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.Intrinsics.X86;

namespace Diesis.Tests;

/// <summary>
/// The parts of the kernel that need instructions of x64 processors. Elsewhere, on ARM for one, the kernel asks
/// the same questions, leaves these parts out and takes the plain way. A test that calls such a part itself
/// has nothing to test there and returns at once. Tests of verdicts run on every processor.
/// </summary>
/// <remarks><c>DOTNET_EnableHWIntrinsic=0</c> gives the same on an x64 machine.</remarks>
internal static class ProcessorParts
{
    /// <summary>One number for all copies of a loaded term (<see cref="ShapeNumbers"/>).</summary>
    internal static bool NamesOfTerms => ShapeNumbers.IsSupported;

    /// <summary>Frames that are picked from an environment a block at a time.</summary>
    internal static bool FramesByBlocks => Avx2.IsSupported && Bmi2.X64.IsSupported;

    /// <summary>The reader's loop for the plain records of large files.</summary>
    internal static bool ReaderByBlocks => Avx2.IsSupported && Bmi2.X64.IsSupported;
}
