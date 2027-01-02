// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis.Samples.Calls;

/// <summary>Texts that are made of others and of numbers. A model of these says each character.</summary>
public static class MadeTextSamples
{
    // ---- $"..." ---------------------------------------------------------------------------

    public static string HoleForEachSignedNumber(sbyte a, short b, int c, long d, nint e) => $"{a}|{b}|{c}|{d}|{e}";

    public static string HoleForEachUnsignedNumber(byte a, ushort b, uint c, ulong d, nuint e) => $"{a}|{b}|{c}|{d}|{e}";

    public static string HolesWithDigits(int a, long b) => $"{a:D5}|{b:d}|{a:G}|{b:g0}|{a:d0}|{b:D12}";

    public static string HolesWithOtherDigits(int a, long b, sbyte c) => $"{a:X}|{b:x4}|{a:X0}|{c:x2}|{c:X}|{a:B}|{b:b8}|{c:B12}";

    public static string HolesWithAWidth(int a, string? b) => $"{a,6}|{b,-6}|{b,3}|{a,-4}|{a,8:x4}";

    public static string HolesThatCanBeEmpty(int? a, long? b) => $"{a}|{b:x}|{a,4}";

    public static string HolesForLetters(bool a, char b) => $"{a}{b}{b,3}{a,-7}";

    public static string HolesForCharacters(ReadOnlySpan<char> a) => $"{a}|{a,4}";

    public static string HoleWithALength(string? a, int b)
    {
        try
        {
            return $"{a!.Length}{b}";
        }
        catch (NullReferenceException)
        {
            return "null";
        }
    }

    public static string HolesInALoop(int a)
    {
        string all = "";
        for (int i = 0; i < 3; i++) all += $"{i + a};";
        return all;
    }

    private static string End(DefaultInterpolatedStringHandler a) => a.ToStringAndClear();

    public static string InAHandlerThatIsAnArgument(int a, bool b) => End($"<{a}>{b}");

    public static string InAHandlerThatIsChosen(int a, string? b)
    {
        DefaultInterpolatedStringHandler made = default;
        if (a > 9)
        {
            made = new DefaultInterpolatedStringHandler(0, 1);
            made.AppendFormatted(a);
        }
        made.AppendFormatted(b);
        return made.ToStringAndClear();
    }

    public static string InARoomOnTheStack(int a, string? b) => string.Create(CultureInfo.InvariantCulture, stackalloc char[12], $"{a}|{b}|{a:x}");

    /// <summary>The text stands in the room, and whoever has the room can change it.</summary>
    public static string WrittenToTheRoom(int a, string? b)
    {
        Span<char> room = stackalloc char[6];
        var made = new DefaultInterpolatedStringHandler(0, 2, CultureInfo.InvariantCulture, room);
        made.AppendFormatted(a);
        room[0] = 'X';
        string first = made.ToString();
        made.AppendFormatted(b);
        room[1] = 'Y';
        return first + made.ToStringAndClear();
    }

    /// <summary>A part that does not fit takes the whole text out of the room.</summary>
    public static string WrittenToTheRoomBefore(uint a, string? b, int c)
    {
        Span<char> room = new char[c & 15];
        var made = new DefaultInterpolatedStringHandler(0, 2, null, room);
        made.AppendFormatted(a);
        if (room.Length > 0) room[0] = '#';
        made.AppendFormatted(b, 4);
        if (room.Length > 0) room[0] = '+';
        made.AppendFormatted(b, -3);
        return made.ToStringAndClear();
    }

    public static string WhatIsInARoomOfSixteen(byte a, bool b)
    {
        Span<char> room = new char[16];
        string all = string.Create(CultureInfo.InvariantCulture, room, $"{a,4}{b,-6}.");
        return all + new string(room);
    }

    /// <summary>Each of them is copied once, and the copy is the only one that is used.</summary>
    public static string HandlersThatAreHandedOn(int a, int b)
    {
        string all = "";
        for (int i = 0; i < (b & 3); i++)
        {
            var made = new DefaultInterpolatedStringHandler(1, 1);
            made.AppendFormatted(a);
            made.AppendLiteral(";");
            all += Ended(made);
        }
        return all;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static string Ended(DefaultInterpolatedStringHandler made)
    {
        made.AppendLiteral("!");
        return made.ToStringAndClear();
    }

    /// <summary>The method that ends the text is too long to be put into its caller, whether the compiler optimizes or not. So it is given the text so far by a call.</summary>
    public static string HandlerForALongerMethod(int a, string? b)
    {
        var made = new DefaultInterpolatedStringHandler(1, 2);
        made.AppendFormatted(a);
        made.AppendLiteral(";");
        made.AppendFormatted(b);
        return EndedWith(made, a > 0 ? "+" : "-") + b;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static string EndedWith(DefaultInterpolatedStringHandler made, string end)
    {
        made.AppendLiteral("/");
        made.AppendLiteral(end);
        made.AppendLiteral("!");
        return made.ToStringAndClear();
    }

    public static string HandlerThatIsUsedAgain(int a)
    {
        var made = new DefaultInterpolatedStringHandler(1, 1);
        made.AppendLiteral("x");
        made.AppendFormatted(a);
        string first = made.ToString();
        made.AppendLiteral("y");
        return first + made.ToStringAndClear() + made.ToStringAndClear();
    }

    public static string InTheInvariantCulture(int a) => string.Create(CultureInfo.InvariantCulture, $"{a}-{a:x}");

    public static string HoleForAClassOfTheProgram(ShownNumber? a, NamedNumber b) => $"{a}{b}!";

    // ---- ToString and TryFormat of whole numbers ------------------------------------------

    public static string EachSignedNumber(sbyte a, short b, int c, long d, nint e) => string.Concat(a.ToString(), b.ToString(), c.ToString() + d.ToString(), e.ToString());

    public static string EachUnsignedNumber(byte a, ushort b, uint c, ulong d, nuint e) => string.Concat(a.ToString(), b.ToString(), c.ToString() + d.ToString(), e.ToString());

    public static string NumbersWithAFormat(int a) => a.ToString("D3") + a.ToString("x", CultureInfo.InvariantCulture) + a.ToString("", NumberFormatInfo.InvariantInfo) + a.ToString((string?)null) + a.ToString("G", CultureInfo.CurrentCulture);

    public static string NumberOfACulture(int a, bool isInvariant) => isInvariant ? a.ToString(CultureInfo.InvariantCulture) : a.ToString(CultureInfo.CurrentCulture) + a.ToString(NumberFormatInfo.CurrentInfo);

    /// <summary>.NET keeps the texts of small numbers.</summary>
    public static bool IsKept(int a) => ReferenceEquals(a.ToString(), a.ToString());

    public static bool IsKeptWithAFormat(int a) => ReferenceEquals(a.ToString("D"), a.ToString());

    public static int WrittenInto(int a, char[] to) => a.TryFormat(to, out int count) ? count : -count - 1;

    public static int WrittenIntoApart(byte a, char[] to) => a.TryFormat(to.AsSpan(1), out int count, "D3", CultureInfo.InvariantCulture) ? count : -1;

    // ---- a + b ----------------------------------------------------------------------------

    public static string FourTexts(string? a, string? b, string? c, string? d) => a + b + c + d;

    public static bool IsTheFirst(string? a, string? b) => ReferenceEquals(a + b, a);

    public static bool IsTheLast(string? a, string? b, string? c) => ReferenceEquals(a + b + c, c);

    public static bool IsTheEmptyText(string? a) => ReferenceEquals(a + null, string.Empty);

    public static bool HoleGivesTheText(string? a) => ReferenceEquals($"{a}", a);

    // ---- on two ways ----------------------------------------------------------------------

    /// <summary>Both are the first object that the method makes.</summary>
    public static string OneOfTwoTexts(bool isFirst, string? a)
    {
        string one = isFirst ? $"[{a}]" : $"<<{a}>>";
        return one + one.Length + "!";
    }

    public static int LengthOfOneOfTwoTexts(bool isFirst, string? a)
    {
        int length;
        if (isFirst)
        {
            string one = $"[{a}]";
            length = one.Length;
        }
        else
        {
            string other = $"<<{a}>>";
            length = other.Length + 100;
        }
        return length;
    }

    public static int TextOrArray(int a, string? b)
    {
        object one = a < 0 ? $"[{b}]" : a < 100 ? new byte[7] : new char[9];
        return one is string text ? text.Length : ((Array)one).Length;
    }

    public static int BytesOrArray(bool isFirst) => (isFirst ? Encoding.Unicode.GetBytes("ab") : new byte[7]).Length;

    public static int LastOfOneOfTwoTexts(bool isFirst, string? a)
    {
        string one = isFirst ? $"[{a}]" : $"<<{a}>>";
        int all = 0;
        for (int i = 0; i < one.Length; i++) all = (all * 31) + one[i];
        return all + one.Length;
    }

    // ---- string.Format --------------------------------------------------------------------

    public static string FormatOfTwo(int a, string? b) => string.Format("{{{1}}} {0,5:x2}{0,-5}|", a, b);

    public static string FormatOfFour(int a, int b, int c, int d) => string.Format(CultureInfo.InvariantCulture, "{3}{2}{1}{0}{0}", a, b, c, d);

    public static string FormatWithSpaces(int a) => string.Format("{0 , -7 :D2}|{0 }|}}", a);

    /// <summary>A method runs between the array and the text that is made of it.</summary>
    public static string FormatAfterACall(int a, string? b) => string.Format("{1}-{0}.", new object?[] { a, Doubled(b) });

    /// <summary>The array stands on the evaluation stack while the methods run, and has two objects in it already.</summary>
    public static string FormatWithACallInTheMiddle(int a, string? b) => string.Format("{1}-{0}{3}{4}{2}.", new object?[] { a, a < 0 ? "-" : b, Doubled(b), Doubled("x"), null });

    private static string Doubled(string? a) => a + a;

    public static string FormattableWithACall(int a, string? b) => FormattableString.Invariant($"{a,4}:{Doubled(b)}{{{DayOfWeek.Friday}}}") + FormattableString.CurrentCulture($"{a}");

    public static string FormattableAtOnce(int a, string? b) => FormattableStringFactory.Create("{1}{0}{1}", a, a < 0 ? "-" : b).ToString(CultureInfo.InvariantCulture);

    /// <summary>What is written into the array last stands in the text, whatever else the method calls.</summary>
    public static string FormatOfARowInAVariable(int a, string? b)
    {
        object?[] row = [a, b];
        object?[] same = row;
        string twice = Doubled(b);
        same[1] = twice.Length > 4 ? "!" : b;
        return string.Format("{0}{1}", row) + twice;
    }

    /// <summary>An array says no more of itself than its type.</summary>
    public static string FormatOfArrays(int a, string[]? b) => string.Format("{0} {1}", new int[a & 3], b);

    public static string FormatOfAClassOfTheProgram(ShownNumber? a, NamedNumber b) => string.Format("{0} {1}", a, b);

    // ---- StringBuilder --------------------------------------------------------------------

    public static string BuilderWithNumbers(string? a, long b, byte c)
    {
        var made = new StringBuilder();
        made.Append(a).Append(b).Append(c).Append(a);
        return made.ToString();
    }

    /// <summary>How much place there is says in which parts the characters came.</summary>
    public static string BuilderWithHoles(string? a, int b)
    {
        var made = new StringBuilder(3);
        made.Append($"{a}:{b,7}:{b,-7}:{a,3}{b:x2}");
        return made.ToString() + made.Capacity;
    }

    public static string BuilderWithAFormat(string? a, int b)
    {
        var made = new StringBuilder(3);
        made.AppendFormat("{{{0}}}-{1,5}-{1,-5}", a, b).AppendFormat(CultureInfo.InvariantCulture, "{0}", b);
        return made.ToString() + made.Capacity;
    }

    /// <summary>A builder takes no more than it may have. What fits stays in it, and the spaces of a hole are a text of their own.</summary>
    public static string BuilderThatIsFull(string? a, int b, bool isFormat, bool isLeft)
    {
        var made = new StringBuilder(2, 9);
        try
        {
            if (isFormat && isLeft) made.AppendFormat("{0}{1,-9}", a, b);
            else if (isFormat) made.AppendFormat("{0}{1,9}", a, b);
            else if (isLeft) made.Append($"{a}{b,-9}");
            else made.Append($"{a}{b,9}");
        }
        catch (ArgumentOutOfRangeException)
        {
            made.Append('!');
        }
        return made.ToString();
    }

    public static StringBuilder BuilderThatIsGiven(StringBuilder? a, int b) => a!.Append(b).Append($"{b}").AppendFormat("{0}", b);

    // ---- small and large letters ----------------------------------------------------------

    public static string LettersOfNoCulture(string? a) => a!.ToUpperInvariant() + "|" + a.ToLowerInvariant() + "|" + a.ToUpper(CultureInfo.InvariantCulture);

    public static string LettersOfTheCulture(string? a) => a!.ToUpper() + "|" + a.ToLower() + "|" + a.ToUpper(CultureInfo.CurrentCulture) + "|" + CultureInfo.CurrentCulture.TextInfo.ToLower(a);

    /// <summary>.NET gives a text back itself that has these letters already.</summary>
    public static int TextsThatStay(string a) => (ReferenceEquals(a.ToUpperInvariant(), a) ? 1 : 0) + (ReferenceEquals(a.ToLower(), a) ? 2 : 0);

    public static string OneLetter(char a) => new([char.ToUpperInvariant(a), char.ToLowerInvariant(a), char.ToUpper(a), char.ToLower(a), char.ToLower(a, CultureInfo.InvariantCulture)]);

    public static int LettersInSpans(ReadOnlySpan<char> a, char[] to) => a.ToUpperInvariant(to) + (100 * a[..(a.Length / 2)].ToLower(to.AsSpan(to.Length / 2), CultureInfo.CurrentCulture));

    public static string LettersOfATitle(string a) => CultureInfo.InvariantCulture.TextInfo.ToTitleCase(a);

    // ---- the order of texts ---------------------------------------------------------------

    // Each comparison is a statement of its own: .NET can run one with a constant text before the operands to its left.
    public static int PlacesForAnyLetters(string? a, string? b)
    {
        int all = a!.StartsWith(b!, StringComparison.OrdinalIgnoreCase) ? 1 : 0;
        if (a.EndsWith(b!, StringComparison.OrdinalIgnoreCase)) all += 2;
        all += 4 * a.IndexOf(b!, StringComparison.OrdinalIgnoreCase);
        return all + (400 * a.LastIndexOf(b!, StringComparison.OrdinalIgnoreCase));
    }

    public static int Places(string? a, string? b) => a!.IndexOf(b!, StringComparison.Ordinal) + (100 * a.LastIndexOf(b!, StringComparison.Ordinal)) + (a.Contains(b!, StringComparison.Ordinal) ? 10_000 : 0);

    public static int OrderByNumbers(string? a, string? b) => string.Compare(a, b, StringComparison.Ordinal);

    public static int OrderByNumbersOfAnyLetters(string? a, string? b) => string.Compare(a, b, StringComparison.OrdinalIgnoreCase);

    public static int OrderInTheCulture(string? a, string? b) => a!.CompareTo(b);

    public static int OrderInTheCultureOfAnyLetters(string? a, string? b) => string.Compare(a, b, ignoreCase: true, CultureInfo.CurrentCulture);

    public static bool AreSameInACulture(string? a, string? b, bool isInvariant) => string.Equals(a, b, isInvariant ? StringComparison.InvariantCultureIgnoreCase : StringComparison.CurrentCulture);

    public static int PlacesInTheCulture(string? a, string? b)
    {
        int all = a!.StartsWith(b!) ? 1 : 0;
        if (a.EndsWith(b!)) all += 2;
        all += 4 * a.IndexOf(b!);
        return all + (400 * a.LastIndexOf(b!));
    }

    public static int PlaceWithItsLength(string a, string b, bool isAtTheEnd)
    {
        CompareInfo order = CultureInfo.CurrentCulture.CompareInfo;
        int place = order.IndexOf(a, b, CompareOptions.IgnoreCase, out int length);
        bool isThere = isAtTheEnd ? order.IsSuffix(a, b, CompareOptions.IgnoreNonSpace, out int edge) : order.IsPrefix(a, b, CompareOptions.IgnoreNonSpace, out edge);
        return place + (100 * length) + (10_000 * edge) + (isThere ? 1_000_000 : 0);
    }

    public static string OthersInPlaceOfAText(string a, string b) => a.Replace(b, "--", StringComparison.OrdinalIgnoreCase);

    // ---- a class of the program -----------------------------------------------------------

    public sealed class ShownNumber(int number)
    {
        public int Number { get; } = number;

        /// <summary>Gives no text for some.</summary>
        public override string? ToString() => Number < 3 ? null : $"no. {Number}";
    }

    public struct NamedNumber
    {
        public int Number { get; set; }

        public string? Name { get; set; }

        public override readonly string ToString() => $"({Name}, {Number})";
    }
}

/// <summary>Questions with a number that the compiler knows. .NET goes a shorter way for some of these. Each is compiled with optimization from the first call on, so that the compiler does know it.</summary>
public static class KnownSamples
{
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static bool BeginsWithALetter(string a) => a.StartsWith('a');

    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static bool EndsWithALetter(string a) => a.EndsWith('z');

    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static bool BeginsWithAZero(string a) => a.StartsWith('\0') || a.EndsWith('\0');

    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static bool HasALetter(string a) => Has(a, "X");

    /// <summary>It stands in the place of its call, and then the compiler knows the second text.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)] private static bool Has(string a, string part) => a.Contains(part);

    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static int IndexInBothCases(string a) => a.AsSpan().IndexOfAny('x', 'X');

    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long InJanuary(int year, int day) => new DateTime(year % 3000, 1, day % 33).Ticks;
}

/// <summary>Two handlers that write into one array. What one of them appends stands in the text of the other.</summary>
public static class CopiedHandlerSamples
{
    public static string Both(string a, string b)
    {
        var first = new DefaultInterpolatedStringHandler(4, 0);
        first.AppendLiteral(a);
        DefaultInterpolatedStringHandler second = first;
        second.AppendLiteral(b);
        first.AppendLiteral("-");
        return first.ToString() + second.ToString();
    }

    public static string InTwoRounds(string a, int b)
    {
        var made = new DefaultInterpolatedStringHandler(4, 0);
        made.AppendLiteral(a);
        string all = "";
        for (int i = 0; i < b; i++) all += WithAMark(made);
        return all;
    }

    public static string BehindAReference(ref DefaultInterpolatedStringHandler a, string b)
    {
        DefaultInterpolatedStringHandler copy = a;
        copy.AppendLiteral(b);
        return copy.ToString();
    }

    public static string TwoThatSomebodyGives(DefaultInterpolatedStringHandler a, DefaultInterpolatedStringHandler b)
    {
        a.AppendLiteral("a");
        b.AppendLiteral("b");
        return a.ToString() + b.ToString();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static string WithAMark(DefaultInterpolatedStringHandler made)
    {
        made.AppendLiteral("!");
        return made.ToString();
    }
}

/// <summary>Texts of which a model does not say each character, because others decide about them.</summary>
public static class HalfMadeTextSamples
{
    /// <summary>A handler of a program that has one of .NET inside.</summary>
    [InterpolatedStringHandler]
    public ref struct Marked
    {
        private DefaultInterpolatedStringHandler _inside;
        private int _holes;

        public Marked(int length, int holes)
        {
            _inside = new DefaultInterpolatedStringHandler(length, holes);
            _holes = 0;
        }

        public void AppendLiteral(string a) => _inside.AppendLiteral(a);

        public void AppendFormatted<T>(T a)
        {
            _inside.AppendFormatted(a);
            _holes++;
        }

        public readonly int Holes => _holes;

        public string Take() => _inside.ToStringAndClear();
    }

    private static string Mark(Marked a) => a.Take() + a.Holes;

    private static string MarkThere(ref Marked a) => a.Take() + a.Holes;

    /// <summary>The methods of the handler do not know who made it, and with a provider that nobody knows.</summary>
    public static string InAHandlerOfItsOwn(int a, string? b) => Mark($"{a}:{b}!") + MarkThere($"{b}{a}");

    /// <summary>The room that the code gives has letters of the text in it afterwards. How many, the sizes of the parts decide.</summary>
    public static string WhatStaysInARoom(int a, string? b)
    {
        Span<char> room = stackalloc char[6];
        room.Fill('-');
        string first = new(room);
        string all = string.Create(CultureInfo.InvariantCulture, room, $"{a}{b}");
        return first + all + new string(room);
    }

    public static string OfAnyObject(object? a) => $"{a}!";

    public static string OfAnyObjectWithAFormat(object? a, int b) => string.Format("{1}{0,5:x}", a, b);

    public static string OfAClassThatOthersDeriveFrom(Counted? a) => $"[{a}]";

    /// <summary>It can set another culture.</summary>
    public static string AfterACall(Action first, int a)
    {
        string before = a.ToString();
        first();
        return before + a.ToString() + $"{a}";
    }

    public static byte[] InAnyEncoding(Encoding? a, string? b) => a!.GetBytes(b!);

    public static string OfAnyEncoding(Encoding? a, byte[]? b) => a!.GetString(b!);

    public static string ADateInAGivenCulture(DateTime a, CultureInfo? b) => a.ToString("d MMM", b) + a.ToString("s", b) + a.ToString(b);

    public static string ADateInTheFormatsOfACulture(DateTime a, DateTimeFormatInfo? b) => a.ToString("D", b) + 5.ToString(b);

    /// <summary>.NET writes a date letter by letter into the room that the builder has left. Where it does not fit and the builder may not grow, some letters stay there.</summary>
    public static StringBuilder DatesInABuilderThatMayNotGrow(byte a, DateTime b)
    {
        var all = new StringBuilder(2, 12 + (a % 20));
        try
        {
            all.Append(CultureInfo.InvariantCulture, $"<{b:yyyy-MM-dd}>{b:G}|{b,-24:dd.MM}");
        }
        catch (ArgumentOutOfRangeException)
        {
            all.Length = 1;
        }
        return all;
    }

    public static StringBuilder FormattedDatesInABuilderThatMayNotGrow(byte a, DateTimeOffset b)
    {
        var all = new StringBuilder(2, 12 + (a % 20));
        try
        {
            all.AppendFormat(CultureInfo.InvariantCulture, "{0:ddd d.M}.{0:HH:mm}{1,-9:HH}", b, b.Date);
        }
        catch (ArgumentOutOfRangeException)
        {
            all.Length = 1;
        }
        return all;
    }

    /// <summary>A copy can write something else for what it does not have, and a model does not take it for what it is a copy of.</summary>
    public static byte[] InACopyWithAnotherText(string? a, string? b)
    {
        var copy = (Encoding)new UTF8Encoding(false).Clone();
        copy.EncoderFallback = new EncoderReplacementFallback(b!);
        return copy.GetBytes(a + "\uD800" + a + "\uDC00");
    }

    public static string OfACopyOfAscii(byte[]? a, string? b)
    {
        var copy = (Encoding)Encoding.ASCII.Clone();
        copy.DecoderFallback = new DecoderReplacementFallback(b!);
        return copy.GetString(a!);
    }

    public static string OfACopyOfUtf8(byte[]? a, string? b)
    {
        var copy = (Encoding)Encoding.UTF8.Clone();
        copy.DecoderFallback = new DecoderReplacementFallback(b!);
        return copy.GetString(a!);
    }

    public static string OfACopyOfLatin1(byte[]? a, string? b)
    {
        var copy = (Encoding)Encoding.Latin1.Clone();
        copy.DecoderFallback = new DecoderReplacementFallback(b!);
        return copy.GetString(a!) + copy.DecoderFallback.MaxCharCount;
    }

    /// <summary>A class of the program can stand behind it, with letters of its own.</summary>
    public static string LettersOfAnyCulture(string? a, CultureInfo? b) => a!.ToUpper(b) + a.ToLower(b!);

    public static string NumberOfAnyCulture(int a, CultureInfo? b) => b!.NumberFormat.NegativeSign + a.ToString(b) + b.DateTimeFormat.DateSeparator;

    public static string OfAnyProvider(IFormatProvider? a, int b) => b.ToString(a);

    public static string FormatThatIsGiven(string? format, int a) => string.Format(format!, a);

    /// <summary>Who has the array can write to it.</summary>
    public static string FormatOfAnArrayThatOthersHave(int a, string? b)
    {
        object?[] row = [a, b];
        Turn(row);
        return string.Format("{0}{1}", row) + string.Format("{0}{1}", WithItself(new object?[2], a));
    }

    public static string FormatOfOneOfTwoArrays(int a, int b, string? c) => string.Format("{0}{1}", a < b ? new object?[] { a, c } : new object?[] { c, b }) + string.Format("{0}", a < b ? new object?[] { a } : new object?[] { b });

    public static string FormattableOfAnyCulture(bool isInvariant, int a, string? b)
    {
        FormattableString all = $"{(a < 0 ? "-" : b)}{a}";
        return all.ToString(isInvariant ? CultureInfo.InvariantCulture : null);
    }

    /// <summary>Who has the object can write to its array.</summary>
    public static string FormattableThatOthersHave(int a, string? b)
    {
        FormattableString all = $"{a}{b}";
        string first = Turned(all).ToString(CultureInfo.InvariantCulture);
        return first + FormattableString.Invariant(all) + FormattableString.Invariant(Turned($"{b}{a}"));
    }

    private static FormattableString Turned(FormattableString all)
    {
        Turn(all.GetArguments());
        return all;
    }

    private static void Turn(object?[] row) => (row[0], row[1]) = (row[1], row[0]);

    private static object?[] WithItself(object?[] row, int a)
    {
        row[0] = a;
        row[1] = row;
        return row;
    }

    /// <summary>The array has two names, and is written to under the second one.</summary>
    public static string FormatOfAnArrayWithTwoNames(bool isFirst, int a, string? b)
    {
        object?[] row = [a, b], other = [b, a];
        object?[] one = isFirst ? row : other;
        one[0] = "new";
        return string.Format("{0}{1}", row) + string.Format("{0}{1}", other);
    }

    public static string FormatOfAnArrayThatIsReferredTo(int a, string? b)
    {
        object?[] row = [a, b], inside = [row];
        ref object? first = ref row[0];
        first = b;
        ((object?[])inside[0]!)[1] = "inside";
        return string.Format("{0}{1}", row);
    }

    public static string FormatOfAnArrayInALoop(int a, string? b)
    {
        object?[] row = [a, b];
        string all = "";
        for (int i = 0; i < 3; i++)
        {
            all += string.Format("{0}{1}", row);
            row[0] = all;
        }
        return all;
    }

    public static string FormatOfTwoOrThree(int a, string? b)
    {
        object?[] row = a < 0 ? [b, "-"] : [b, "+", b];
        return string.Format("{1}{0}", row);
    }

    public static string FormatWithoutItsObject(int a)
    {
        object[] given = [a];
        return string.Format("{0}{1}", given);
    }

    /// <summary>Counts how often it is asked, and always says the same.</summary>
    public sealed class AskedCulture() : CultureInfo("")
    {
        public int Times { get; private set; }

        public override TextInfo TextInfo
        {
            get
            {
                Times++;
                return InvariantCulture.TextInfo;
            }
        }

        public override NumberFormatInfo NumberFormat
        {
            get
            {
                Times += 10;
                return NumberFormatInfo.InvariantInfo;
            }
            set => Times = -1;
        }
    }

    public class Counted
    {
        public int Count { get; set; }

        public override string ToString() => Count.ToString();
    }

    public sealed class Twice : Counted, IFormattable
    {
        public string ToString(string? format, IFormatProvider? formatProvider) => $"{format}{Count}{Count}";
    }
}
