// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>An amount in a currency, as many programs have it.</summary>
public sealed record Payment(long Cents, string Currency)
{
    public Payment Plus(Payment other) => Currency == other.Currency ? this with { Cents = Cents + other.Cents } : throw new InvalidOperationException("currency");

    public bool IsIn(string currency) => string.Equals(Currency, currency, StringComparison.Ordinal);
}

/// <summary>An object with texts that can change.</summary>
public sealed class Label
{
    public string? Text { get; set; }

    public int Uses { get; private set; }

    public string Use(string otherwise) { Uses++; return Text ?? otherwise; }

    public void Clear() => Text = null;
}

public readonly struct Named(string? name, int number)
{
    public string? Name { get; } = name;
    public int Number { get; } = number;
    public bool HasName => !string.IsNullOrEmpty(Name);
}

/// <summary>Texts as values: handed on, compared, and read character by character.</summary>
public static class Texts
{
    private static readonly string Prefix = "id-";
    private static readonly string[] Sizes = ["small", "medium", "large"];

    // ---- a text as a value ----------------------------------------------------------------

    public static bool Alike(Payment a, Payment b) => a.Equals(b);
    public static string Level(int level) => level switch { 1 => "low", 2 => "mid", _ => "high" };
    public static string? Maybe(int x) => x > 0 ? "yes" : null;
    public static string? Null() => null;
    public static string Empty() => string.Empty;
    public static string? Same(string? a) => a;
    public static string? Either(bool first, string? a, string? b) => first ? a : b;
    public static string Or(string? a, string b) => a ?? b;
    public static string OfField(Payment p) => p.Currency;
    public static Payment InDollars(Payment p) => p with { Currency = "USD" };
    public static string Fixed(int x) => x == 3 ? Prefix : Sizes[1];
    public static string Size(int i) => Sizes[i];
    public static string Odd(int x) => x > 0 ? "a\"b\\c -/ {0}\n\u00e4\ud83d\ude00" : "half \ud83d";
    public static (string, int) Pair(string a, int x) => (a, x + 1);
    public static string Swapped(string a, string b, out string first) { first = b; return a; }
    public static void Replaced(ref string text, bool really) { if (really) text = "new"; }
    public static string LastOf(string[] all, int count) { string last = ""; for (int i = 0; i < count; i++) last = all[i]; return last; }
    public static void Put(string[] all, int at, string what) => all[at] = what;
    public static string[] Two(string a) => [a, "b"];
    public static List<string> Listed(string a, int n) { var all = new List<string>(); for (int i = 0; i < (n & 3); i++) all.Add(a); all.Add("end"); return all; }
    public static string Chosen(bool first, string a) => Diesis.Samples.Either.Of(first, a, "none");

    // ---- comparisons ----------------------------------------------------------------------

    public static bool Equal(string? a, string? b) => a == b;
    public static bool NotEqual(string? a, string? b) => a != b;
    public static bool ByMethod(string? a, string? b) => string.Equals(a, b);
    public static bool ByOwnMethod(string? a, string? b) => a!.Equals(b);
    public static bool OrdinalOwn(string? a, string? b) => a!.Equals(b, StringComparison.Ordinal);
    public static bool IsNull(string? a) => a == null;
    public static bool IsNotNull(string? a) => a is not null;
    public static bool IsNullOrEmpty(string? a) => string.IsNullOrEmpty(a);
    public static bool IsDollar(string? a) => a == "USD";
    public static bool IsOneOf(string? a) => a is "EUR" or "USD" or null;
    public static int Add(Payment a, Payment b) => a.Currency == b.Currency ? (int)(a.Cents + b.Cents) : throw new InvalidOperationException("currency");
    public static bool SameName(Named a, Named b) => a.Name == b.Name && a.Number == b.Number;
    public static int Checked(string? a) { ArgumentNullException.ThrowIfNull(a); return a.Length; }
    public static int CheckedMore(string? a) { ArgumentException.ThrowIfNullOrEmpty(a); return a[0]; }

    public static int Few(string? code) => code switch { "one" => 1, "two" => 2, "three" => 3, _ => throw new ArgumentException("unknown " + code) };

    // ---- characters -----------------------------------------------------------------------

    public static int Length(string a) => a.Length;
    public static char At(string a, int i) => a[i];
    public static char First(string a) => a.Length > 0 ? a[0] : ' ';
    public static int Count(string a, char c) { int n = 0; foreach (char x in a) if (x == c) n++; return n; }
    public static bool OnlyDigits(string a) { for (int i = 0; i < a.Length; i++) if (!char.IsAsciiDigit(a[i])) return false; return a.Length > 0; }
    public static uint Hash(string a) { uint h = 2166136261; for (int i = 0; i < a.Length; i++) h = (a[i] ^ h) * 16777619; return h; }
    public static bool IsPalindrome(string a) { for (int i = 0, j = a.Length - 1; i < j; i++, j--) if (a[i] != a[j]) return false; return true; }
    public static int Number(string a)
    {
        int value = 0;
        foreach (char c in a) { if (c is < '0' or > '9') throw new FormatException(); value = checked(value * 10 + (c - '0')); }
        return value;
    }
    public static bool IsUpper(char c) => char.IsAsciiLetterUpper(c);
    public static bool IsLetter(char c) => char.IsAsciiLetter(c);
    public static bool IsHex(char c) => char.IsAsciiHexDigit(c);
    public static bool IsHalf(char c) => char.IsSurrogate(c) || char.IsBetween(c, 'a', 'c');

    // ---- new texts ------------------------------------------------------------------------

    public static string OfNothing() => new string((char[]?)null);
    public static bool StartsWithOne(string a, char c) => a.StartsWith(c);
    public static bool EndsWithOne(string a, char c) => a.EndsWith(c);
    public static bool IsNegative(string a) => a.StartsWith('-');
    public static string From(string a, int start) => a.Substring(start);
    public static string Piece(string a, int start, int count) => a.Substring(start & 7, count & 3);
    public static string AnyPiece(string a, int start, int count) => a.Substring(start, count);
    public static string Year(string date) => date[..4];
    public static string Inner(string a) => a[1..^1];
    public static string Joined(string? a, string? b) => a + b;
    public static string Four(string? a, string b) => a + "-" + b + ".";
    public static string Upper(string a) { char[] all = a.ToCharArray(); for (int i = 0; i < all.Length; i++) if (char.IsAsciiLetterLower(all[i])) all[i] = (char)(all[i] - 32); return new string(all); }
    public static int LengthOfBoth(string a, string b) => (a + b).Length;
}

/// <summary>With more than six cases the compiler asks for the length and one character first, and in a build without optimization for a number that it calculates of all characters.</summary>
public static class LongSwitch
{
    public static int Number(string? code) => code switch
    {
        "one" => 1, "two" => 2, "three" => 3, "four" => 4, "five" => 5, "six" => 6, "seven" => 7, "eight" => 8, "nine" => 9, "ten" => 10, "eleven" => 11, "" => 0, null => -1, _ => -2,
    };
}

/// <summary>What has no model, since only the runtime or the rules of a language say what it does.</summary>
public static class RefusedTexts
{
    public static bool SameObject(string a, string b) => (object)a == b;
    public static bool ByReference(string a, string b) => ReferenceEquals(a, b);
    public static string? Shared(string a) => string.IsInterned(a);
    public static string Interned(string a) => string.Intern(a);
    public static int Compared(string a, string b) => string.Compare(a, b);
    public static int ComparedToo(string a, string b) => a.CompareTo(b);
    public static bool WithoutCase(string a, string b) => string.Equals(a, b, StringComparison.InvariantCultureIgnoreCase);
    public static bool ByLanguage(string a, string b) => a.Equals(b, StringComparison.CurrentCulture);
    public static bool BySomeRule(string a, string b, StringComparison rule) => string.Equals(a, b, rule);
    public static bool Starts(string a) => a.StartsWith("xy");
    public static bool StartsByLanguage(string a) => a.StartsWith("xy", StringComparison.CurrentCulture);
    public static string Upper(string a) => a.ToUpper();
    public static string UpperInvariant(string a) => a.ToUpperInvariant();
    public static char UpperOfOne(char c) => char.ToUpperInvariant(c);
    public static string Trimmed(string a) => a.Trim('x', 'y');
    public static int Hashed(string a) => a.GetHashCode();
    public static string Made(int x) => $"{x} items";
    public static string OfNumber(int x) => x.ToString();
    public static string Repeated(char[] c, int n) => new(c, n, 1);
    public static object AsObject(string a) => a;
    public static bool IsText(object a) => a is string;
    public static string FromObject(object a) => (string)a;
    public static int LengthOfMade(int x) => $"{x}".Length;
    public static bool ByObject(string a, string b) => a.Equals((object)b);
    public static bool HashOf(Payment a, Payment b) => a.GetHashCode() == b.GetHashCode();
    public static string Shown(Payment a) => a.ToString();
}
