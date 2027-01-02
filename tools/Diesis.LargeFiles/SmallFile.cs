// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;

namespace Diesis.LargeFiles;

/// <summary>A small export that is put into a large one.</summary>
internal sealed class SmallFile
{
    // The constants that a kernel knows by name. One of them under another name is an ordinary constant.
    private static readonly HashSet<string> KnownToKernels = [.. ("Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.pow Nat.gcd Nat.beq "
        + "Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Nat.pred Nat.bitwise Nat.log2 Nat.rec Bool Bool.true Bool.false Bool.rec Char Char.ofNat String "
        + "String.mk String.ofList List List.nil List.cons List.rec Eq Eq.refl Eq.rec Quot Quot.mk Quot.lift Quot.ind Quot.sound eagerReduce optParam autoParam outParam "
        + "semiOutParam ByteArray ByteArray.mk Array Array.mk UInt8 UInt8.ofNat Not LE.le instLENat Nat.decLe Nat.decEq Bool.decEq ite dite Decidable.decide "
        + "propext Classical.choice Lean.trustCompiler Lean.ofReduceBool Lean.ofReduceNat sorryAx").Split(' ')];

    private sealed record Line(int From, int Length, LineKind Kind, ulong Content, long[] Declares);

    private readonly byte[] _text;
    private readonly List<Line> _lines = [];
    private readonly Tables _tables = new();

    public SmallFile(byte[] text)
    {
        _text = text;
        List<long> declared = [];
        for (int from = 0; from < text.Length;)
        {
            int length = text.AsSpan(from).IndexOf((byte)'\n') + 1;
            if (length == 0) length = text.Length - from;
            if (from > 0)
            {
                (LineKind kind, ulong content) = _tables.Add(text.AsSpan(from, length).TrimEnd((byte)'\n'), declared);
                _lines.Add(new(from, length, kind, content, [.. declared]));
            }
            from += length;
        }
    }

    /// <summary>How many lines come after the header.</summary>
    public int Lines => _lines.Count;

    /// <summary>How many declarations are put in with the first lines of the file.</summary>
    public int DeclarationsIn(Plan plan, int lines) => Enumerable.Range(0, lines).Count(i => _lines[i].Kind == LineKind.Declaration && !plan.Dropped.Contains(i));

    /// <summary>The number of lines before the declaration, by its number from one.</summary>
    public int LinesBefore(int declaration)
    {
        for (int i = 0; i < _lines.Count; i++)
            if (_lines[i].Kind == LineKind.Declaration && --declaration == 0) return i;
        return _lines.Count;
    }

    /// <summary>The file by itself, with the header of another and only its first lines.</summary>
    public byte[] Alone(byte[] header, int lines) => [.. header, .. _text.AsSpan(Start, End(lines) - Start)];

    private int Start => _lines.Count == 0 ? _text.Length : _lines[0].From;

    private int End(int lines) => lines == 0 ? Start : _lines[lines - 1].From + _lines[lines - 1].Length;

    /// <summary>What happens to this file in a certain large one.</summary>
    /// <param name="WhyNot">Why it cannot be put in, or null.</param>
    /// <param name="Earliest">The first place that has all that it takes from the large file.</param>
    /// <param name="Dropped">Lines that are not put in: declarations that the large file has too, word for word.</param>
    /// <param name="Renamed">Lines of names that get another ending, because the large file has another constant of this name.</param>
    public sealed record Plan(string? WhyNot, int Earliest, HashSet<int> Dropped, HashSet<int> Renamed);

    public Plan For(LargeFile large)
    {
        var plan = new Plan(null, 0, [], []);
        var ids = new List<int>(); // the line of each name
        var texts = new List<string> { "" };
        var parents = new List<long> { 0 };
        var own = new HashSet<ulong>();
        for (int i = 0; i < _lines.Count; i++)
        {
            if (_lines[i].Kind == LineKind.Name)
            {
                (long parent, string last) = NameOf(i);
                texts.Add(parent > 0 && parent < texts.Count ? texts[(int)parent] + "." + last : last);
                parents.Add(parent);
                ids.Add(i);
            }
            foreach (long name in _lines[i].Declares) own.Add(_tables.Name(name));
        }

        // What it lacks the large file may have, and then it is no longer the same test.
        bool natural = false, text = false;
        List<List<(Number Kind, long To)>> points = [.. Enumerable.Range(0, _lines.Count).Select(PointsOf)];
        for (int i = 0; i < _lines.Count; i++)
        {
            foreach ((Number kind, long to) in points[i])
                if (kind == Number.Constant && !own.Contains(_tables.Name(to)) && large.Declared.ContainsKey(_tables.Name(to)))
                    return plan with { WhyNot = $"it uses {Text(to)} without declaring it, and the large file has one" };
            if (_lines[i].Kind != LineKind.Term) continue;
            natural |= LineOf(i).IndexOf("\"natVal\""u8) >= 0;
            text |= LineOf(i).IndexOf("\"strVal\""u8) >= 0;
        }
        foreach ((bool uses, string type) in ((bool, string)[])[(natural, "Nat"), (text, "String")])
            if (uses && !_lines.Any(line => line.Declares.Any(name => Text(name) == type)) && large.Declared.ContainsKey(Tables.Root(type)))
                return plan with { WhyNot = $"it has a literal and no {type}, and the large file has one" };

        int earliest = 0;
        var moved = new HashSet<long>();
        for (int i = 0; i < _lines.Count; i++)
        {
            Line line = _lines[i];
            if (line.Kind != LineKind.Declaration) continue;
            int there = 0, place = 0;
            bool same = true;
            foreach (long name in line.Declares)
            {
                if (!large.Declared.TryGetValue(_tables.Name(name), out (int Place, ulong Content) other)) continue;
                there++;
                same &= other.Content == line.Content;
                place = Math.Max(place, other.Place);
            }
            if (there == 0) continue;
            if (same && there == line.Declares.Length && !Rests(i, points, moved, parents))
            {
                plan.Dropped.Add(i);
                earliest = Math.Max(earliest, place);
                continue;
            }
            foreach (long name in line.Declares)
            {
                if (!large.Declared.ContainsKey(_tables.Name(name)) || IsMoved(name, moved, parents)) continue;
                if (KnownToKernels.Contains(Text(name))) return plan with { WhyNot = $"it has a {Text(name)} of its own" };
                if (name <= 0 || name > ids.Count || LineOf(ids[(int)name - 1]).IndexOf("\"str\":{"u8) < 0)
                    return plan with { WhyNot = $"its {Text(name)} cannot have another name" };
                moved.Add(name);
                plan.Renamed.Add(ids[(int)name - 1]);
            }
        }
        return plan with { Earliest = earliest };

        string Text(long name) => name >= 0 && name < texts.Count ? texts[(int)name] : "?";
    }

    private static bool IsMoved(long name, HashSet<long> moved, List<long> parents)
    {
        for (; name > 0 && name < parents.Count; name = parents[(int)name])
            if (moved.Contains(name)) return true;
        return false;
    }

    // Whether the line, or a term below it, uses a constant that gets another name.
    private bool Rests(int line, List<List<(Number Kind, long To)>> points, HashSet<long> moved, List<long> parents)
    {
        if (moved.Count == 0) return false;
        List<int> terms = [.. Enumerable.Range(0, _lines.Count).Where(i => _lines[i].Kind == LineKind.Term)];
        var seen = new HashSet<int>();
        var open = new Stack<int>([line]);
        while (open.TryPop(out int i))
        {
            foreach ((Number kind, long to) in points[i])
            {
                if (kind is Number.Constant or Number.Declared && IsMoved(to, moved, parents)) return true;
                if (kind == Number.Term && to < terms.Count && seen.Add(terms[(int)to])) open.Push(terms[(int)to]);
            }
        }
        return false;
    }

    /// <summary>The first lines of this file, moved to a place in the large one.</summary>
    public Bytes Moved(Plan plan, int lines, Counts place)
    {
        var to = new Bytes();
        // Its own numbers begin behind the two that every file has.
        var mover = new Mover(to, Counts.Start, new(place.Names - 1, place.Levels - 1, place.Terms));
        for (int i = 0; i < lines; i++)
        {
            if (plan.Dropped.Contains(i)) continue;
            ReadOnlySpan<byte> line = LineOf(i);
            if (plan.Renamed.Contains(i))
            {
                int end = line.LastIndexOf((byte)'"');
                line = (byte[])[.. line[..end], .. " (small)"u8, .. line[end..]];
            }
            Record.Visit(line, ref mover);
            to.Add("\n"u8);
        }
        return to;
    }

    /// <summary>How many names, levels and terms the first lines define.</summary>
    public Counts Size(int lines)
    {
        long names = 0, levels = 0, terms = 0;
        for (int i = 0; i < lines; i++)
        {
            if (_lines[i].Kind == LineKind.Name) names++;
            else if (_lines[i].Kind == LineKind.Level) levels++;
            else if (_lines[i].Kind == LineKind.Term) terms++;
        }
        return new(names, levels, terms);
    }

    private ReadOnlySpan<byte> LineOf(int line) => _text.AsSpan(_lines[line].From, _lines[line].Length).TrimEnd((byte)'\n');

    private (long Parent, string Last) NameOf(int line)
    {
        long parent = 0;
        foreach ((Number kind, long to) in PointsOf(line))
            if (kind == Number.Parent) parent = to;
        string text = Encoding.UTF8.GetString(LineOf(line));
        int at = text.LastIndexOf("\"str\":\"", StringComparison.Ordinal);
        if (at >= 0) return (parent, text[(at + 7)..].TrimEnd('}', '"', ' '));
        return (parent, text);
    }

    private List<(Number Kind, long To)> PointsOf(int line)
    {
        List<(Number, long)> found = [];
        var collector = new Collector(found);
        Record.Visit(LineOf(line), ref collector);
        return found;
    }

    private readonly ref struct Collector(List<(Number, long)> found) : IRecordVisitor
    {
        private readonly List<(Number, long)> _found = found;

        public void Text(ReadOnlySpan<byte> text)
        {
        }

        public void Number(Number kind, ReadOnlySpan<byte> digits)
        {
            if (digits.Length < 18) _found.Add((kind, Bytes.ToNumber(digits)));
        }
    }
}
