// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.IO;
using System.IO.Compression;
using Diesis.Cli;

namespace Diesis.Proving;

/// <summary>Checks a proof file once and keeps it for questions about compiled code.</summary>
internal static class ProofFile
{
    /// <summary>
    /// Reads a file, plain or compressed with gzip, and gives every declaration in it to the kernel.
    /// </summary>
    /// <param name="path">The file.</param>
    /// <param name="records">The folder for what the second kernel has said, see <see cref="SecondOpinions"/>. Without one it is asked each time.</param>
    /// <returns>The accepted file, or null and the reason why there is none.</returns>
    /// <exception cref="IOException">The file could not be read.</exception>
    public static (ProvedCode? Proof, string Reason) Check(string path, string? records = null)
    {
        // The runtime's own message names the file, and not what to do.
        if (!File.Exists(path))
            throw new FileNotFoundException($"There is no proof file {path}. `diesis --prove Proofs` in the folder of the test project writes Proofs/{ProofFolder.ProofFileName}, and the package Diesis.Proving copies that beside the program. "
                + "A file of another name or place has to be copied there by the project, with CopyToOutputDirectory.", path);
        byte[] bytes = File.ReadAllBytes(path);
        var earlier = new SecondOpinions(records, bytes);
        string? known = earlier.AcceptedOn;
        if (AcceptedExport.Check(path, () => Open(bytes), out string reason, known is null ? null : "accepted on " + known) is not { } accepted) return (null, reason);
        if (accepted.CheckedTwice) earlier.Keep();
        string version = accepted.File.LeanVersion;
        return LibraryPins.For(version) is { } pins ? (new ProvedCode(accepted, pins) { SecondAcceptedOn = known }, "") : (null, $"There are no models of compiled code for Lean {version}.");
    }

    private static Stream Open(byte[] bytes)
    {
        var stream = new MemoryStream(bytes, writable: false);
        return bytes is [0x1F, 0x8B, ..] ? new GZipStream(stream, CompressionMode.Decompress) : stream;
    }
}
