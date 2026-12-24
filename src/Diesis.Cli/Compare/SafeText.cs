// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Globalization;
using System.Text;

namespace Diesis.Cli.Compare;

/// <summary>
/// Text from an export made safe to print: whatever could move the cursor, colour the terminal,
/// start a line or reorder the line it is on is written as <c>\u{HEX}</c>.
/// </summary>
internal static class SafeText
{
    public static string Of(string text)
    {
        StringBuilder? safe = null;
        int copied = 0;
        for (int i = 0; i < text.Length;)
        {
            bool whole = Rune.TryGetRuneAt(text, i, out Rune rune);
            int length = whole ? rune.Utf16SequenceLength : 1;
            if (!whole || !IsPlain(rune))
            {
                safe ??= new StringBuilder(text.Length + 16);
                safe.Append(text, copied, i - copied);
                safe.Append(CultureInfo.InvariantCulture, $"\\u{{{(whole ? rune.Value : text[i]):X}}}");
                copied = i + length;
            }
            i += length;
        }
        return safe is null ? text : safe.Append(text, copied, text.Length - copied).ToString();
    }

    private static bool IsPlain(Rune rune) => rune.Value == ' ' || Rune.GetUnicodeCategory(rune) is not
        (UnicodeCategory.Control or UnicodeCategory.Format or UnicodeCategory.LineSeparator
         or UnicodeCategory.ParagraphSeparator or UnicodeCategory.SpaceSeparator
         or UnicodeCategory.PrivateUse or UnicodeCategory.OtherNotAssigned or UnicodeCategory.Surrogate);

    public static string Name(NameTable names, NameId name) => Of(LeanName.Format(names, name));

    /// <summary>The text, cut to a number of characters, with an ellipsis where it was cut.</summary>
    public static string Cut(string text, int width)
    {
        if (text.Length <= width) return text;
        int end = width;
        if (end > 0 && char.IsHighSurrogate(text[end - 1])) end--;
        return text[..end] + "…";
    }
}
