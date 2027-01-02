// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis;

/// <summary>The upstream kernel this assembly implements. Export metadata never selects a rule.</summary>
public static class LeanProfile
{
#if LEAN_438_RC1 && (LEAN_436_0 || LEAN_437_0 || LEAN_437_1)
#error Conflicting Lean kernel profiles
#endif
#if (LEAN_436_0 && (LEAN_437_0 || LEAN_437_1)) || (LEAN_437_0 && LEAN_437_1)
#error Conflicting Lean kernel profiles
#endif
#if LEAN_436_0
    public static string Version => "4.36.0";
    internal static string GitHash => "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
#elif LEAN_437_0
    public static string Version => "4.37.0";
    internal static string GitHash => "8ace68f13a4e75a6379035dc8cb6366221ca8c1d";
#elif LEAN_437_1
    public static string Version => "4.37.1";
    internal static string GitHash => "6be762c4573d467cf3159beda61a8e74cc269a36";
#elif LEAN_438_RC1
    public static string Version => "4.38.0-rc1";
    internal static string GitHash => "4b0b4e960f459d46bcc702df65fcda065cba602f";
#else
#error Missing Lean kernel profile
#endif

    internal static bool Renovated => Version == "4.38.0-rc1";
    internal static string ExportVersion => Renovated ? "3.2.0" : "3.1.0";

    /// <summary>
    /// The version that the caller asked for with <c>--lean</c>, or null. src/Diesis.Tool has a kernel for each version, and
    /// says here which one was asked for before it starts the kernel. A build that reads the files of more than one version
    /// then reads those of this one only.
    /// </summary>
    internal static string? AskedFor => AppContext.GetData("Diesis.Lean") as string;

    /// <summary>Whether files of a version are read: this build has its rules, and the caller did not ask for another one.</summary>
    internal static bool Reads(string? version, string? gitHash)
        => (AskedFor is not { } asked || asked == version) && ((version == Version && gitHash == GitHash) || HasTheRulesOf(version, gitHash));

    /// <summary>
    /// Whether an earlier release has these rules, so that this build checks its exports too. From
    /// Lean 4.35.0 to 4.36.0 the kernel only lost functions that nothing called. The kernels of
    /// 4.33.1, 4.34.0 and 4.34.1 are one and the same, and have one rule more:
    /// <see cref="MayRunNativeCode"/>. Before them other rules differ.
    /// </summary>
    private static bool HasTheRulesOf(string? version, string? gitHash)
        => Version == "4.36.0" && gitHash is not null && gitHash == version switch
        {
            "4.33.1" => "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
            "4.34.0" => "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b",
            "4.34.1" => "5045d0056413266e57c625dcd7c365b10e377c52",
            "4.35.0" => "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
            _ => null,
        };

    /// <summary>
    /// Whether the kernel of a version may run compiled code to find the value of a term with
    /// <c>Lean.reduceBool</c> or <c>Lean.reduceNat</c>. Lean 4.35.0 gave that up. Diesis never does
    /// it. A version that is not known here counts as one that may.
    /// </summary>
    internal static bool MayRunNativeCode(string version)
        => version is not ("4.35.0" or "4.36.0" or "4.37.0" or "4.37.1" or "4.38.0-rc1"
            or "4.38.0, commit a8ad4dbebef375bdba9a6233afdb8ad52dbb16cd");

#if LEAN_437_0 || LEAN_437_1 || LEAN_438_RC1
    internal static bool PartialStructureEta => true;
    internal static bool EarlyProofIrrelevance => true;
    /// <summary>
    /// Whether a recursor leaves a proof as it is written. It then never reduces the proof to find
    /// a constructor, and it takes a proof of a structure apart as it does any other value. Lean
    /// 4.36 does the opposite of both.
    /// </summary>
    internal static bool ProofMajorsAsWritten => true;
#else
    internal static bool PartialStructureEta => false;
    internal static bool EarlyProofIrrelevance => false;
    internal static bool ProofMajorsAsWritten => false;
#endif
}
