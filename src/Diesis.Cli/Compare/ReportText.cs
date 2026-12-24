// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;

namespace Diesis.Cli.Compare;

/// <summary>The words and numbers the reports about a whole export share.</summary>
internal static class ReportText
{
    public static string KindText(ConstantKind kind) => kind switch
    {
        ConstantKind.Axiom => "axiom",
        ConstantKind.Definition => "definition",
        ConstantKind.Theorem => "theorem",
        ConstantKind.Opaque => "opaque constant",
        ConstantKind.Quot => "quotient constant",
        ConstantKind.Inductive => "inductive type",
        ConstantKind.Constructor => "constructor",
        _ => "recursor",
    };

    public static string Article(string noun) => ("aeiou".Contains(noun[0], StringComparison.Ordinal) ? "an " : "a ") + noun;

    public static string JoinNames(IReadOnlyList<string> shown, int count)
        => string.Join(", ", shown) + (count > shown.Count ? $" and {N(count - shown.Count)} more" : "");

    public static string N(int number) => number.ToString("N0", CultureInfo.InvariantCulture);

    public static string Count(int number, string noun) => $"{N(number)} {noun}{(number == 1 ? "" : "s")}";
}
