// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Tests.Rulebook;

/// <summary>A place in a source file, found by the text that stands there.</summary>
internal sealed record Place(string File, string Text, int Nth = 1)
{
    /// <summary>Set where only Lean 4.38 has the text. A <c>|</c> in <see cref="File"/> gives a second file for the versions that have it there.</summary>
    public bool From438 { get; init; }

    /// <summary>What stands there from Lean 4.38 on, where that is another text.</summary>
    public string? In438 { get; init; }

    /// <summary>Which of the places with the text it is from Lean 4.38 on, where that is another one; 0 where not.</summary>
    public int Nth438 { get; init; }
}

/// <summary>Which Lean versions accept a file that breaks the condition of a row.</summary>
internal enum Accepts : byte { Never, Always, Until437, From438 }

/// <summary>
/// One condition: where Lean asks it, where this kernel does, a file that breaks it and nothing
/// else, and the same file with the condition satisfied.
/// </summary>
internal sealed record Row(string Id, string What, Place[] Lean, Place? Ours, Action<Book>? Breaks, Action<Book>? Satisfies)
{
    /// <summary>Part of this kernel's report when the condition is broken.</summary>
    public string Says { get; init; } = "";

    /// <summary>The declaration whose whole refusal is read, where the report cuts it short.</summary>
    public string Trace { get; init; } = "";

    /// <summary>The Lean versions the row is about.</summary>
    public string[] Versions { get; init; } = ["4.36.0", "4.37.0", "4.37.1", "4.38.0-rc1"];

    /// <summary>Why there is no file: the condition cannot be broken by one, or what else must be known.</summary>
    public string Note { get; init; } = "";

    /// <summary>Which Lean versions accept the broken file.</summary>
    public Accepts Lenient { get; init; }

    public bool LeanAcceptsIn(string version) => Lenient switch
    {
        Accepts.Never => false,
        Accepts.Always => true,
        Accepts.Until437 => !version.StartsWith("4.38", StringComparison.Ordinal),
        _ => version.StartsWith("4.38", StringComparison.Ordinal),
    };

    /// <summary>Whether this kernel leaves the broken file undecided.</summary>
    public bool Declines { get; init; }

    /// <summary>Why this kernel answers otherwise than Lean about the broken file; empty where it does not.</summary>
    public string Differs { get; init; } = "";
}
