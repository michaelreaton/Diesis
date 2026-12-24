// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Threading;

namespace Diesis.Kernel;

/// <summary>What a caller may ask of a check. The defaults check the whole file on one thread.</summary>
public sealed class CheckOptions
{
    /// <summary>
    /// How many threads check at the same time, from 1. More threads use more memory. Only an
    /// acceptance can come from several threads: any other file is checked again on one, so the
    /// answer never depends on this number.
    /// </summary>
    public int Threads { get; init; } = 1;

    /// <summary>
    /// The theorems, definitions or other declarations the caller wants to know about, by name.
    /// Each one the file declares is in <see cref="CheckResult.Declarations"/>.
    /// </summary>
    /// <remarks>
    /// Write a name as Lean prints it, for example <c>Nat.add_comm</c>. A component that contains
    /// a dot or consists only of digits goes between « and ».
    /// </remarks>
    public IReadOnlyCollection<string> Names { get; init; } = [];

    /// <summary>
    /// Ends the check with <see cref="CheckVerdict.Declined"/> when the memory of the whole
    /// process reaches this many bytes. The check then runs on one thread and is slower. The
    /// memory is sampled, so set a limit well below what would end the process.
    /// </summary>
    public long? MemoryLimitBytes { get; init; }

    /// <summary>
    /// Stops the check. It is seen between the steps of a check and not while the file is being
    /// read. <see cref="ProofChecker.Check"/> then throws
    /// <see cref="System.OperationCanceledException"/>.
    /// </summary>
    public CancellationToken CancellationToken { get; init; }
}
