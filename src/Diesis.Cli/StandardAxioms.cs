// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Cli;

/// <summary>
/// Lean's three standard axioms, and the statement each must have to be allowed by name.
/// </summary>
/// <remarks>
/// <para>
/// An allow-list that trusted the name alone would pass <c>axiom propext : False</c>. So a
/// standard axiom allowed by name must have the statement fingerprint below, which covers its
/// type and, through the declaration fingerprints of <c>Iff</c>, <c>Eq</c>, <c>Quot</c>,
/// <c>Quot.mk</c> and <c>Nonempty</c>, everything that type mentions.
/// </para>
/// <para>
/// The values were computed from the export of Lean 4.36.0 and 4.38.0-rc1's <c>Init</c> (see
/// <c>docs/dotnet-gate.md</c> for how to recompute them). Another Lean version whose
/// declarations of those types differ in any field gives other values; the gate then refuses,
/// and the caller pins the statement explicitly as <c>NAME=SHA256</c> after checking it.
/// </para>
/// </remarks>
internal static class StandardAxioms
{
    public static readonly string[] Names = ["propext", "Quot.sound", "Classical.choice"];

    public static bool IsStandard(string name) => Array.IndexOf(Names, name) >= 0;

    /// <summary>The pinned statement fingerprint of a standard axiom.</summary>
    public static Fingerprint Statement(string name)
    {
        string hex = name switch
        {
            "propext" when LeanProfile.Renovated => "2153115bc1ecba7ffaae65398682ed5ef9c249cd89262a3559e560be819fc528",
            "Quot.sound" when LeanProfile.Renovated => "f65c5f8f0c88b5404fc29bde01d8c2f8eecdddc5c7dbd5754edd66a0eea85e9c",
            "Classical.choice" when LeanProfile.Renovated => "cf5032d3595f8c2d258f5028222e9c2c76784f65e3f64df2a614ad35fb5c67d0",
            "propext" => "b7dcb228a4319028ea0e1dd107458b580ba1cec3b42fea6356c4814f95d40548",
            "Quot.sound" => "ebba1856cfda58d56404082771a38a6415fc86e043786457140efe0e9b4ccc80",
            "Classical.choice" => "0881444ab084359a68c2102a0365b7ee5a65e72838dbdf345f31c2ec48f7e767",
            _ => throw new ArgumentException($"{name} is not a standard axiom", nameof(name)),
        };
        return Fingerprint.TryParseHex(hex, out Fingerprint fp) ? fp : throw new InvalidOperationException("malformed built-in fingerprint");
    }
}
