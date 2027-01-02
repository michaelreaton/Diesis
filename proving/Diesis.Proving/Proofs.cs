// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Diagnostics.CodeAnalysis;
using System.IO;
using System.Runtime.CompilerServices;

namespace Diesis.Proving;

/// <summary>
/// The proofs of a test project: those of <c>Proofs/proofs.ndjson.gz</c> in its folder, which <c>diesis --prove</c> writes and the package copies beside the program. A file of another name
/// or place is opened with <see cref="CodeProofs.Open"/>.
/// </summary>
public static class Proofs
{
    private static readonly CodeProofs s_file = CodeProofs.Open(ProofFolder.ProofFileName);

    /// <inheritdoc cref="CodeProofs.Verify"/>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public static ClaimResult Verify(CodeClaim claim, [CallerMemberName] string test = "") => s_file.Verify(claim, test);

    /// <inheritdoc cref="CodeProofs.CheckByRunning"/>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresDynamicCode("The project's assemblies are loaded in another process.")]
    [RequiresUnreferencedCode("The project's assemblies are loaded in another process.")]
    public static ClaimResult CheckByRunning(CodeClaim claim) => s_file.CheckByRunning(claim);
}
