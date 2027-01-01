// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;

namespace Diesis.Samples;

internal sealed class Spool { public int[] Items = new int[6]; public int Head; }

/// <summary>Methods that write into one of two places, or into a part. Each is called with places that are not the same.</summary>
internal static class PartsGiven
{
    public static void Added(Span<int> to, ReadOnlySpan<int> from) { for (int i = 0; i < to.Length && i < from.Length; i++) to[i] += from[i]; }
    public static ReadOnlySpan<char> Behind(string text, char c) { ReadOnlySpan<char> rest = text; while (rest.Length > 0 && rest[0] == c) rest = rest[1..]; return rest; }
    public static ReadOnlySpan<char> BehindWithoutSpaces(string text, char c) { ReadOnlySpan<char> rest = text; while (rest.Length > 0 && rest[0] == c) rest = rest[1..]; return rest.Trim(); }
    public static int TryDigits(Span<char> to, int n, out int written) { written = 0; while (n > 0) { if (written == to.Length) { written = 0; return -1; } to[written++] = (char)('0' + n % 10); n /= 10; } to[..written].Reverse(); return written; }
}

/// <summary>
/// Parts of arrays: what is written through a span is in the array, and the other way round. A test can only hand over an array, so there is one with an array for each that is given a span.
/// </summary>
internal static class Parts
{
    // ---- written and read under two names ----
    public static int Written(int[] values) { Span<int> part = values.AsSpan(1); part[0] = 7; return values[1]; }
    public static int WrittenBehindIt(int[] values) { ReadOnlySpan<int> part = values.AsSpan(1); values[1] = 7; return part[0]; }
    public static int WrittenInACall(int[] values) { ReadOnlySpan<int> part = values.AsSpan(1); Spans.AddToArray(values, 1); return part[0]; }
    public static int OfAPart(int[] a, int i, int j) { Span<int> part = a.AsSpan(i), inside = part.Slice(j); inside[0] = 5; part[^1] = 6; return a[i + j] + inside[^1]; }
    public static int CopiedBefore(int[] a) { ReadOnlySpan<int> part = a.AsSpan(1); int[] copy = part.ToArray(); a[1]++; return copy[0] - part[0] + part.Length; }
    public static int OneOfTwo(int[] a, bool first) { Span<int> part = first ? a.AsSpan(1) : a.AsSpan(2); part[0] = 5; return a[1] + a[2]; }
    public static int OfAMemory(byte[] a, int i) { Memory<byte> part = a.AsMemory(i); part.Span[0] = 3; Memory<byte> inside = part.Slice(1); inside.Span[0] = 4; return a[i] + a[i + 1]; }
    public static int OnTheStack(int n) { Span<byte> eight = stackalloc byte[8]; BinaryPrimitives.WriteInt32LittleEndian(eight.Slice(4), n); return eight[4] + eight[7]; }
    public static int OfAField(Spool spool, int n) { Span<int> tail = spool.Items.AsSpan(spool.Head); tail[0] = n; spool.Head++; return spool.Items[spool.Head - 1] + tail.Length; }
    public static int OfAFieldThatGetsAnother(Spool spool) { Span<int> old = spool.Items.AsSpan(1); spool.Items = new int[4]; old[0] = 9; return spool.Items[1] + old[0]; }
    public static int ThroughAReference(int[] a, int i) { Span<int> part = a.AsSpan(1); ref int place = ref part[i]; part = part[1..]; place = 5; return part.Length > 0 ? part[0] : a[1]; }

    // ---- what .NET does to a part ----
    public static void Cleared(int[] a, int i, int n) => a.AsSpan(i, n).Clear();
    public static void Filled(int[] a, int i, int n, int value) => a.AsSpan(i, n).Fill(value);
    public static void Turned(int[] a, int i, int n) => a.AsSpan(i, n).Reverse();
    public static void TurnedBehindTheFirst(Span<int> values) => values[1..].Reverse();
    public static void TurnedArray(int[] a) => TurnedBehindTheFirst(a);
    public static void Sorted(int[] a, int i, int n) => a.AsSpan(i, n).Sort();
    public static void Shifted(int[] a, int i, int j, int n) => a.AsSpan(i, n).CopyTo(a.AsSpan(j));
    public static bool ShiftedIfThereIsRoom(int[] a, int i, int j) { Span<int> part = a.AsSpan(1); return part[i..].TryCopyTo(part[j..]); }
    public static void Rotated(int[] a, int k) { Span<int> all = a; if ((uint)k > (uint)all.Length) return; all[..k].Reverse(); all[k..].Reverse(); all.Reverse(); }
    public static void Without(int[] a, int at) { Span<int> all = a; all[(at + 1)..].CopyTo(all[at..]); all[^1] = 0; }
    public static byte[] Joined(byte[] a, byte[] b) { byte[] both = new byte[a.Length + b.Length]; a.CopyTo(both.AsSpan()); b.CopyTo(both.AsSpan(a.Length)); return both; }
    public static void Numbers(byte[] into, uint a, uint b) { Span<byte> all = into; BinaryPrimitives.WriteUInt32BigEndian(all, a); BinaryPrimitives.WriteUInt32BigEndian(all[4..], b); }
    public static uint NumberThere(byte[] into, int at, uint n) { BinaryPrimitives.WriteUInt32BigEndian(into.AsSpan(at), n); return BinaryPrimitives.ReadUInt32BigEndian(into.AsSpan(at)); }

    // ---- handed to methods ----
    public static void AddedInOneArray(int[] a, int half) => PartsGiven.Added(a.AsSpan(0, half), a.AsSpan(half));
    public static void AddedFromAnother(int[] a) { int[] own = new int[a.Length]; PartsGiven.Added(own.AsSpan(1), a); PartsGiven.Added(a, own); }
    public static int Digits(char[] a, int n) => PartsGiven.TryDigits(a.AsSpan(1), n, out int written) + written * 100;

    // ---- another part in each round ----
    public static int Shorter(ReadOnlySpan<int> values) { int sum = 0; while (values.Length > 0) { sum += values[0]; values = values.Slice(1); } return sum; }
    public static int ShorterArray(int[] values) => Shorter(values);
    public static int ShorterInALoop(int[] values) { ReadOnlySpan<int> rest = values; int sum = 0; while (rest.Length > 0) { sum += rest[0]; rest = rest.Slice(1); } return sum; }
    public static void Each(int[] a) { Span<int> rest = a; while (!rest.IsEmpty) { rest[0]++; rest = rest[1..]; } }
    public static void Rows(int[] a, int width) { if (width <= 0) return; for (int y = 0; y + width <= a.Length; y += width) { Span<int> row = a.AsSpan(y, width); for (int x = 0; x < row.Length; x++) row[x] = x + y; } }
    public static int FromBothEnds(int[] a) { Span<int> part = a; int sum = 0; while (part.Length >= 2) { (part[0], part[^1]) = (part[^1], part[0]); sum += part[0]; part = part[1..^1]; } return sum; }
    public static int Where(int[] sorted, int wanted) { ReadOnlySpan<int> part = sorted; int at = 0; while (part.Length > 0) { int middle = part.Length / 2; if (part[middle] == wanted) return at + middle; if (part[middle] < wanted) { at += middle + 1; part = part[(middle + 1)..]; } else part = part[..middle]; } return ~at; }
    public static int[] Merged(int[] a, int[] b) { int[] all = new int[a.Length + b.Length]; Span<int> to = all; ReadOnlySpan<int> p = a, q = b; while (to.Length > 0) { if (q.Length == 0 || (p.Length > 0 && p[0] <= q[0])) { to[0] = p[0]; p = p[1..]; } else { to[0] = q[0]; q = q[1..]; } to = to[1..]; } return all; }
    public static int InTwoLoops(int[] a, int width) { if (width < 1) return -1; int sum = 0; Span<int> rest = a; while (rest.Length >= width) { Span<int> row = rest[..width]; while (row.Length > 0) { row[0]++; sum += row[0]; row = row[1..]; } rest = rest[width..]; } return sum; }
    public static int Fields(byte[] message) { int sum = 0; ReadOnlySpan<byte> rest = message; while (rest.Length >= 2) { int n = rest[0]; if (n + 1 > rest.Length) throw new FormatException(); foreach (byte b in rest.Slice(1, n)) sum += b; rest = rest.Slice(n + 1); } return sum; }
    public static int InAMemory(int[] a) { Memory<int> rest = a; int sum = 0; while (rest.Length > 0) { rest.Span[0]++; sum += rest.Span[0]; rest = rest[1..]; } return sum; }
    public static int WhileItFails(int[] a) { Span<int> part = a; int faults = 0; for (int k = 0; k < 4; k++) { try { part = part[1..]; part[0]++; } catch (ArgumentOutOfRangeException) { faults += 100; } catch (IndexOutOfRangeException) { faults++; } } return faults; }

    public static int ThroughAReferenceToAPart(int[] a) { Span<int> part = a.AsSpan(1); ref Span<int> rest = ref part; int sum = 0; for (int i = 0; i < rest.Length; i++) { rest[i]++; sum += rest[i]; } return sum; }
    // With such a variable, older compilers write `rest[4..]`. It is not read in the next round.
    public static int CutByAReference(int[] a) { Span<int> rest = a; int sum = 0; while (rest.Length >= 4) { ref Span<int> whole = ref rest; int length = whole.Length; Span<int> behind = whole.Slice(2, length - 2); sum += behind[0] - behind[1]; rest = whole.Slice(4, length - 4); } return sum; }

    // ---- what never changes is given back ----
    public static string BehindAll(string text, char c) => PartsGiven.Behind(text, c).ToString();
    public static int LeftBehindAll(string text, char c) => PartsGiven.BehindWithoutSpaces(text, c).Length;

    // ---- null has no part but the empty one ----
    public static int ClearedOrNull(int[]? a, int i, int n) { a.AsSpan(i, n).Clear(); return a is null ? -1 : a.Length; }
    public static void FilledOrNull(int[]? a, int i, int n, int value) => a.AsSpan(i, n).Fill(value);
    public static void FilledBehindOrNull(int[]? a, int i, int value) => a.AsSpan(i).Fill(value);
    public static void CopiedIntoOrNull(int[]? a, int i, int n, int value) { Span<int> two = stackalloc int[2]; two[1] = value; two.CopyTo(a.AsSpan(i, n)); }
    public static int WrittenOrNull(int[]? a, int i, int n) { Span<int> part = a.AsSpan(i, n); part[0] = 7; return part.Length; }
    public static int NumberedOrNull(int[]? a, int i, int n) { Span<int> rest = a.AsSpan(i, n); int written = 0; while (rest.Length > 0) { rest[0] = written++; rest = rest[1..]; } return written; }
    public static int NumberedInAMemoryOrNull(int[]? a, int i) { Memory<int> rest = a.AsMemory(i); int written = 0; while (rest.Length > 0) { rest.Span[0] = written++; rest = rest[1..]; } return written; }
    public static int InAMemoryOrNull(int[]? a, int i, int n) { Memory<int> part = a.AsMemory(i, n); part.Span[0] = 7; return part.Length; }

    // ---- nothing yet ----
    public static int Nothing() { Span<int> none = default; return none.Length; }
    public static int PerhapsNothing(int[] a, bool some) { Span<int> part = default; if (some) part = a.AsSpan(1); if (part.Length > 0) part[0] = 8; return part.Length + a.Length; }

    // ---- a parameter gets another array ----
    public static int AnotherArray(int[] a, bool isNew) { a[0] = 1; if (isNew) a = new int[2]; a[1] = 2; return a[0]; }
    public static int AnEmptyOne(int[]? a) { a ??= []; return a.Length; }
}
