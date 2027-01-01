// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// The methods of .NET that ask <c>RuntimeHelpers.IsKnownConstant</c> and do the same for both answers. The compiler decides which way they go, and the caller, the optimization and the processor decide what the compiler knows.
/// </summary>
/// <remarks>
/// Each of them was read. <c>StartsWith</c> and <c>EndsWith</c> leave out the question whether the text is empty: there is a zero in front of the first character of an empty text and one behind its last character, and the shorter way
/// is not taken for a zero. <c>Contains</c> looks for the only character of a text instead of for the text. <c>DateToTicks</c> takes the table of the leap years for January, in which both tables are the same. <c>IndexOfAnyValueType</c>
/// looks for a letter in both cases when the two characters are these. What else asks is not here: <c>Math.SinCos</c> can give another last digit.
/// </remarks>
internal static class KnownConstants
{
    /// <summary>The methods, each with the number of its instructions. They are the same in .NET 10 and 11. In another version a method can ask for another reason, and then it is none of these.</summary>
    private static readonly Dictionary<string, ulong> s_same = new()
    {
        ["System.String.StartsWith"] = 0x56286a653c9baec9,
        ["System.String.EndsWith"] = 0xc7e1b088130ee909,
        ["System.String.Contains"] = 0x5bf5b2bbef1f9241,
        ["System.DateTime.DateToTicks"] = 0x7311d5fd50f38c0d,
        ["System.SpanHelpers.IndexOfAnyValueType"] = 0x625bf2dda05a0898,
    };

    /// <summary>Whether a method that asks does the same for both answers.</summary>
    public static bool AreTheSame(CilMethod method)
        => method.Assembly.Name == RunMemory.CoreLibrary && s_same.TryGetValue($"{method.TypeName}.{method.Name}", out ulong code) && CodeOf(method) == code;

    /// <summary>A number made of the instructions of a method, without what they are about.</summary>
    public static ulong CodeOf(CilMethod method)
        => CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display).Aggregate(14695981039346656037, static (code, one) => unchecked((code ^ (ulong)one.Operation) * 1099511628211));
}
