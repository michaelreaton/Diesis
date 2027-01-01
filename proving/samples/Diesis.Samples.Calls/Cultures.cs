// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Text;

namespace Diesis.Samples.Calls;

/// <summary>What a language does with texts. .NET asks the ICU of the machine for it, and nobody when the program runs without cultures.</summary>
internal static class CultureSamples
{
    public static string NetworkName(string name) => new IdnMapping().GetAscii(name);

    public static string ReadableName(string name) => new IdnMapping { AllowUnassigned = true }.GetUnicode("xn--" + name);

    public static string Parts(string text, bool isShort) => text.Normalize(isShort ? NormalizationForm.FormD : NormalizationForm.FormKC);

    public static bool IsInParts(string text) => text.IsNormalized(NormalizationForm.FormD);

    public static int Order(string a, string b) => Math.Sign(CultureInfo.InvariantCulture.CompareInfo.Compare(a, b, CompareOptions.None));

    public static int OrderOfLetters(string a, string b) => Math.Sign(CultureInfo.InvariantCulture.CompareInfo.Compare(a, b, CompareOptions.IgnoreCase | CompareOptions.IgnoreNonSpace));

    public static bool BeginsWith(string a, string b) => CultureInfo.InvariantCulture.CompareInfo.IsPrefix(a, b, CompareOptions.IgnoreCase);

    public static bool EndsWith(string a, string b) => CultureInfo.InvariantCulture.CompareInfo.IsSuffix(a, b, CompareOptions.IgnoreCase);

    public static int Place(string a, string b) => CultureInfo.InvariantCulture.CompareInfo.IndexOf(a, b, CompareOptions.IgnoreNonSpace);

    public static int LastPlace(string a, string b) => CultureInfo.InvariantCulture.CompareInfo.LastIndexOf(a, b, CompareOptions.IgnoreNonSpace);

    public static int LengthOfPlace(string a, string b) => CultureInfo.InvariantCulture.CompareInfo.IndexOf(a, b, CompareOptions.IgnoreCase, out int length) + length * 1000;

    public static int Number(string text) => CultureInfo.InvariantCulture.CompareInfo.GetHashCode(text, CompareOptions.IgnoreCase) == CultureInfo.InvariantCulture.CompareInfo.GetHashCode(text + "", CompareOptions.IgnoreCase) ? 1 : 0;

    public static int Key(string text) => CultureInfo.InvariantCulture.CompareInfo.GetSortKey(text, CompareOptions.IgnoreCase).KeyData.Length;

    public static string Large(string text) => CultureInfo.InvariantCulture.TextInfo.ToUpper(text);

    public static string Small(string text) => CultureInfo.InvariantCulture.TextInfo.ToLower(text);

    public static string Title(string text) => CultureInfo.InvariantCulture.TextInfo.ToTitleCase(text);
}
