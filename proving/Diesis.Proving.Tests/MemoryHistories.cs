// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving.Tests;

/// <summary>What a run gives for a function of the library, and the same as a term of Lean. A test compares both.</summary>
/// <param name="About">What was asked, for a reader.</param>
/// <param name="Asked">The question as a term: the function with the memory and what it is given.</param>
/// <param name="Given">What the run gives.</param>
internal sealed record MemoryAnswer(string About, LeanTerm Asked, LeanTerm Given);

/// <summary>
/// Random histories of a memory: objects are made, written, copied and forgotten, and in between it is asked what is there. The run and the library do all of it, each in its own way.
/// </summary>
internal sealed class MemoryHistories(Random random) : IRunWorld
{
    private readonly ModelValues _values = new();
    private readonly List<(ulong Number, string Type)> _made = [];
    private readonly List<MemoryAnswer> _answers = [];
    private RunMemory _memory = null!;
    private LeanTerm _term = null!;

    /// <summary>A memory in which nothing is, with the numbers from which a run counts.</summary>
    public static LeanTerm Empty { get; } = LeanTerm.Apply(LeanTerm.Const("Dotnet.Memory.mk"),
        ForEach(LeanTerm.Apply(LeanTerm.Const("Dotnet.Object.mk"), LeanTerm.Text(""), Bits(32, 0), ForEach(LeanTerm.Const("Dotnet.Cell.nothing")))),
        Bits(64, RunMemory.FirstNew), Bits(64, RunMemory.FirstTop), LeanSyntax.Nat(0), ForEach(LeanSyntax.Nat(0)),
        ForEach(LeanTerm.Written(LeanTerm.Apply(LeanTerm.Const("Option.none", 0), LeanSyntax.TypeOf(ModelType.TupleOf([ModelType.Bits64, ModelType.Bits64]))), "Option.none", LeanTightness.Atom)));

    private static LeanTerm ForEach(LeanTerm body) => LeanTerm.Lambda([new LeanBinder("number", LeanSyntax.TypeOf(ModelType.Bits64))], body);

    private static LeanTerm Bits(int width, UInt128 number) => LeanSyntax.Of(new ModelValues().Literal(width, number), []);

    /// <summary>The questions of one history.</summary>
    /// <param name="start">The memory that it begins with, as a term.</param>
    /// <param name="steps">How much happens in it.</param>
    public IReadOnlyList<MemoryAnswer> Of(LeanTerm start, int steps)
    {
        (_memory, _term) = (new RunMemory(this), start);
        _made.Clear();
        _answers.Clear();
        for (int i = 0; i < steps; i++)
        {
            Change();
            Ask();
        }
        return [.. _answers];
    }

    /// <summary>What a run calculates with numbers alone, for the instructions that work on several numbers at once, or on single bits.</summary>
    /// <param name="random">Chooses the numbers.</param>
    /// <param name="each">How many questions there are for each function.</param>
    public static IEnumerable<MemoryAnswer> Calculations(Random random, int each)
    {
        var values = new ModelValues();
        foreach (RealFunction function in RealFunction.All.Where(static f => f.Name.StartsWith("Dotnet.Vector.", StringComparison.Ordinal) || f.Name.StartsWith("Dotnet.BitOperations.", StringComparison.Ordinal)))
        {
            ModelValue[] variables = [.. function.Arguments.Select((t, i) => values.Variable(t, $"a{i}"))];
            for (int i = 0; i < each; i++)
            {
                UInt128[] given = [.. function.Arguments.Select(t => Some(t.Width))];
                object got = ModelRunner.ResultOf(function, [.. given.Select(static g => (object)g)]) ?? throw new InvalidOperationException($"{function.Name} throws.");
                yield return new MemoryAnswer($"{function.Name} {string.Join(' ', given)}", LeanSyntax.Of(values.Calculate(function, variables), [.. given.Select((g, k) => Bits(function.Arguments[k].Width, g))]), Bits(function.Result.Width, (UInt128)got));
            }
        }

        UInt128 Some(int width)
        {
            ulong ones = ulong.MaxValue >> (64 - width), any = (ulong)random.NextInt64(long.MinValue, long.MaxValue);
            // Bytes from 0 to 23 are numbers of bytes to pick, and a few ones are a mask.
            return ones & (random.Next(5) switch { 0 => (ulong)random.Next(70), 1 => ones - (ulong)random.Next(3), 2 => any & 0x1717_1717_1717_1717, 3 => any & (ulong)random.NextInt64() & (ulong)random.NextInt64(), _ => any });
        }
    }

    /// <summary>Whether the bytes that nobody knows are zeros for the one who answers, too. Otherwise a history writes to them before it asks for them.</summary>
    public bool HasUnknown { get; init; }

    private static readonly string[] s_layouts = ["4", "8 o", "o p 16", "o", "p", "1 o 2", "4=3735928559 o 8=258"];

    private void Change()
    {
        ulong next = _memory.Next, top = _memory.Top;
        switch (random.Next(30))
        {
            case 0: Do("addNumbers", "int[]", 4UL, (uint)random.Next(5)); break;
            case 1: Do("addNumbers", "byte[]", 1UL, (uint)random.Next(20)); break;
            case 2: Do("addObject", "X.Node", new Cells(Pick(s_layouts))); break;
            case 3: Do("addArray", "X.Pair[]", new Cells(Pick(s_layouts)), (uint)random.Next(4)); break;
            case 4: Do("addThrown", "System.Exception"); break;
            case 5 when _made.Count > 0: Do("addCopy", Pick(_made).Number); break;
            case 6: Do("addBlankText", (uint)random.Next(5)); break;
            case 7: Do("addDelegate", "System.Action", Object(), Pick(["X.A.F", "X.B.G"])); break;
            case 8: Do("push", new Cells(Pick(s_layouts))); break;
            case 9: Do("pushBytes", (ulong)random.Next(24)); break;
            case 10 when Of("variables") is [_, ..] there: Do("pop", Pick(there)); break;
            case 11: Do("drop", _memory.Top + (ulong)random.Next(2)); break;
            case 12: Do(random.Next(3) == 0 ? "exit" : "enter", Object()); break;
            case 13: Do("setHandle", (ulong)random.Next(4), Object(), Object()); break;
            case 14: Do("freeHandle", (ulong)random.Next(4)); break;
            case 15: Do("ask"); break;
            case 16 when Cell<ulong>() is var (on, cell): Do("writeObject", on, cell, Object()); break;
            case 17 when Cell<RunPlace>() is var (on, cell): Do("writePlace", on, cell, new RunPlace(Object(), (ulong)random.Next(3), (ulong)random.Next(9))); break;
            case 18 when Bytes(1) is var (on, cell, offset, count): Do("clear", on, cell, offset, count); break;
            case 19 when Bytes(1) is var (on, cell, offset, count) && Bytes(1) is var (from, there, begin, most):
                Do("copy", on, cell, offset, from, there, begin, Math.Min(count, most));
                break;
            case 20 when Bytes(1) is var (on, cell, offset, count):
            {
                ulong size = Pick([1UL, 2UL, 4UL, 8UL]);
                // A model gives it a value of that size, and no more.
                Do("fill", on, cell, offset, ulong.MaxValue >> (int)(64 - (8 * size)) & (ulong)random.NextInt64(long.MinValue, long.MaxValue), size, count / size);
                break;
            }
            case 23 when Bytes(1) is var (on, cell, to, count) && random.Next((int)(to + count)) is var from:
            {
                ulong size = Math.Min(count, to + count - (ulong)from), by = to - (ulong)from;
                Do("fill", on, cell, 0UL, (ulong)random.Next(1, 256), 1UL, to + count);
                Do("overlaid", on, cell, to, random.Next(5) == 0 ? on + 1 : on, cell, (ulong)from, size);
                // What was read behind the first byte that the copy had written already, in the one direction or in the other.
                if (!HasUnknown && by != 0 && by < size) Do("clear", on, cell, to + by, size - by);
                if (!HasUnknown && by != 0 && 0 - by < size) Do("clear", on, cell, to, size + by);
                for (ulong i = 0; i < size; i++) Tell("read8", on, cell, to + i);
                break;
            }
            case 21 when Array() is var (on, type, cells, each): Do("clearCells", on, 0UL, (ulong)(random.Next(cells.Length / each + 1) * each), new Cells(LayoutOf(type))); break;
            case 22 when Array() is var (on, type, cells, each):
            {
                ulong most = (ulong)cells.Length, from = (ulong)random.Next(cells.Length + 1), to = (ulong)random.Next(cells.Length + 1);
                Do("copyCells", on, to, on, from, (ulong)random.Next((int)(most - Math.Max(from, to)) + 1));
                break;
            }
            case 23: Do("pushArray", "X.Pair[]", new Cells(Pick(s_layouts)), (uint)random.Next(4)); break;
            case 24 when Bytes(8) is var (on, cell, offset, _): Do("writeDouble", on, cell, offset, AnyReal(ModelType.Double)); break;
            case 25 when Bytes(4) is var (on, cell, offset, _): Do("writeSingle", on, cell, offset, AnyReal(ModelType.Single)); break;
            case 26:
                // What an answer depends on changes nothing that can be read.
                _ = random.Next(4) switch
                {
                    0 => Do("tellNumber", Object()),
                    1 => Do("tellWide", new Number(128, (UInt128)random.NextInt64() << 64 | 1)),
                    2 => Do("tellDouble", AnyReal(ModelType.Double)),
                    _ => Do("tellName", "X.A.F"),
                };
                break;
            case 27 when Bytes(1) is var (on, cell, offset, count) && Bytes(1) is var (from, there, begin, most):
            {
                // A struct that was copied to where it was, or beside that place, is known. What lies partly over itself is not, and is not asked here.
                ulong size = Math.Min(count, most), apart = Math.Max(offset, begin) - Math.Min(offset, begin);
                Do("overlaid", on, cell, offset, from, there, begin, (on, cell) == (from, there) && apart != 0 ? Math.Min(size, apart) : size);
                break;
            }
            case 28 when _made.Count > 0:
            {
                ulong number = Pick(_made).Number;
                for (int i = random.Next(3); i >= 0; i--) Do("setDimension", number, (ulong)i, (uint)random.Next(5));
                break;
            }
            default:
            {
                int size = 1 << random.Next(5);
                if (Bytes(size) is var (on, cell, offset, _)) Do($"write{8 * size}", on, cell, offset, new Number(8 * size, ((UInt128)(ulong)random.NextInt64() << 64) | (ulong)random.NextInt64() >> random.Next(64)));
                break;
            }
        }
        if (_memory.Next != next) _made.Add((next, _memory.Find(next)!.Type));
        if (_memory.Top != top && _memory.Find(top) is { } row) _made.Add((top, row.Type));
        _made.RemoveAll(m => _memory.Find(m.Number) is null);
    }

    private void Ask()
    {
        Tell("next");
        Tell("top");
        foreach ((ulong number, string type) in _made.OrderBy(_ => random.Next()).Take(3))
        {
            Tell("length", number);
            Tell("isOf", number, random.Next(2) == 0 ? type : "X.Other");
            Tell("isKind", number, "X.Above", new Names([type, "X.One"]), new Names([]));
            Tell("isKind", number, "X.Above", new Names(["X.One"]), new Names(["X.Two", type]));
            Tell("isEntered", number);
            Tell("isCode", number, "X.A.F");
            Tell("holdsCells", number, type, (ulong)random.Next(4), (ulong)random.Next(2), (ulong)random.Next(6), (ulong)random.Next(4));
            object?[] cells = _memory.Find(number)!.Cells;
            for (int i = 0; i < 2; i++)
            {
                ulong cell = (ulong)random.Next(cells.Length + 2), offset = (ulong)random.Next(5);
                Tell("holds", number, cell, random.Next(9) == 0 ? ulong.MaxValue : offset, random.Next(9) == 0 ? ulong.MaxValue : (ulong)random.Next(9));
                Tell("holdsObject", number, cell, offset / 4);
                Tell("holdsPlace", number, cell, offset / 4);
            }
            if (Of("string") is [_, _, ..] texts) Tell("sameText", Pick(texts), Pick(texts));
        }
        Tell("sameText", Object(), 0UL);
        ulong handle = (ulong)random.Next(4);
        Tell("isHandle", handle);
        Tell("targetOf", handle);
        Tell("dependentOf", handle);
        Tell("bitsOfDouble", AnyReal(ModelType.Double));
        Tell("bitsOfSingle", AnyReal(ModelType.Single));
        foreach ((ulong number, _) in _made)
        {
            for (ulong i = 0; i < (ulong)_memory.Find(number)!.Dimensions.Length; i++)
            {
                Tell("dimension", number, i);
                Tell("firstIndex", number, i);
            }
        }
        if (Cell<ulong>() is var (o, c)) Tell("readObject", o, c);
        if (Cell<RunPlace>() is var (p, d)) Tell("readPlace", p, d);
        for (int size = 1; size <= 16; size *= 2)
            if (Bytes(size) is var (on, cell, offset, _)) Tell($"read{8 * size}", on, cell, offset);
        if (Bytes(1) is var (one, first, at, count) && Bytes(1) is var (two, second, place, most)) Tell("sameBytes", one, first, at, two, second, place, random.Next(2) == 0 ? Math.Min(2, Math.Min(count, most)) : 0UL);
    }

    // ---- what can be asked ----------------------------------------------------------------

    private T Pick<T>(IReadOnlyList<T> from) => from[random.Next(from.Count)];

    private ulong[] Of(string type) => [.. _made.Where(m => m.Type == type).Select(static m => m.Number)];

    /// <summary>The number of an object, of none, or null.</summary>
    private ulong Object() => _made.Count == 0 || random.Next(5) == 0 ? (ulong)random.Next(3) : Pick(_made).Number;

    private (ulong Object, ulong Cell)? Cell<T>()
    {
        (ulong, ulong)[] all = [.. _made.SelectMany(m => _memory.Find(m.Number)!.Cells.Select((c, i) => (c, m.Number, (ulong)i))).Where(static c => c.c is T).Select(static c => (c.Number, c.Item3))];
        return all.Length == 0 ? null : Pick(all);
    }

    /// <summary>A place with at least so many bytes, and how many there are from there on.</summary>
    private (ulong Object, ulong Cell, ulong Offset, ulong Count)? Bytes(int least)
    {
        (ulong Number, ulong Cell, int Length)[] all = [.. _made.SelectMany(m => _memory.Find(m.Number)!.Cells.Select((c, i) => (c as byte[], m.Number, (ulong)i))).Where(c => c.Item1?.Length >= least).Select(static c => (c.Number, c.Item3, c.Item1!.Length))];
        if (all.Length == 0) return null;
        (ulong number, ulong cell, int length) = Pick(all);
        int offset = random.Next(length - least + 1);
        return (number, cell, (ulong)offset, (ulong)(length - offset));
    }

    private (ulong Object, string Layout, object?[] Cells, int Each)? Array()
    {
        ulong[] all = [.. Of("X.Pair[]").Where(a => _memory.Find(a)!.Cells.Length > 0)];
        if (all.Length == 0) return null;
        RunObject one = _memory.Find(Pick(all))!;
        return (all.First(a => _memory.Find(a) == one), string.Join(' ', one.Cells.Take(one.Cells.Length / (int)one.Length).Select(static c => c switch { ulong => "o", RunPlace => "p", byte[] bytes => $"{bytes.Length}", _ => throw new InvalidOperationException("nothing") })), one.Cells, one.Cells.Length / (int)one.Length);
    }

    private static string LayoutOf(string cells) => cells;

    /// <summary>A real number, often one with a name of its own, but never one that is no number: nobody knows its bits.</summary>
    private Real AnyReal(ModelType type)
    {
        bool isDouble = type == ModelType.Double;
        double some = random.Next(6) switch { 0 => -0.0, 1 => double.PositiveInfinity, 2 => isDouble ? double.Epsilon : float.Epsilon, 3 => random.Next(-9, 9), _ => (random.NextDouble() - 0.5) * 1e9 };
        return new Real(type, isDouble ? BitConverter.DoubleToUInt64Bits(some) : BitConverter.SingleToUInt32Bits((float)some));
    }

    // ---- both ways ------------------------------------------------------------------------

    private sealed record Cells(string Text);

    private sealed record Names(string[] All);

    private sealed record Number(int Width, UInt128 Value);

    private sealed record Real(ModelType Type, UInt128 Bits);

    private bool Do(string function, params object[] with)
    {
        LeanTerm term = Term(function, with);
        (_memory, _term) = ((RunMemory)_memory.Calculate(function, Plain(with)), term);
        return true;
    }

    private void Tell(string function, params object[] with)
    {
        object got = _memory.Calculate(function, Plain(with));
        RealFunction asked = RealFunction.OfMemory(function);
        LeanTerm given = got switch
        {
            bool yes => LeanSyntax.Of(_values.Bool(yes), []),
            UInt128 number => Bits(asked.Result.Width, number),
            object[] parts => Tuple([.. parts.Select(static p => Bits(64, (UInt128)p))]),
            _ => throw new InvalidOperationException($"{function} gives {got}"),
        };
        _answers.Add(new MemoryAnswer($"{function} {string.Join(' ', with.Select(static w => w is Number n ? n.Value : w is Cells c ? c.Text : w is Real r ? r.Bits : w is Names a ? string.Join(',', a.All) : w))}", Term(function, with), given));
    }

    private LeanTerm Term(string function, object[] with)
    {
        RealFunction asked = RealFunction.OfMemory(function);
        ModelValue[] variables = [.. asked.Arguments.Select((t, i) => _values.Variable(t, $"a{i}"))];
        return LeanSyntax.Of(_values.Calculate(asked, variables), [_term, .. with.Select(w => w switch
        {
            ulong number => Bits(64, number),
            uint number => Bits(32, number),
            Number number => Bits(number.Width, number.Value),
            Real real => LeanSyntax.OfKnown(new ModelValues().Real(real.Type, real.Bits)),
            string text => LeanTerm.Text(text),
            Cells cells => LeanSyntax.Of(new ModelValues().Cells(cells.Text), []),
            Names names => LeanSyntax.Of(new ModelValues().Names(names.All), []),
            RunPlace place => Tuple([Bits(64, place.Object), Bits(64, place.Cell), Bits(64, place.Offset)]),
            _ => throw new InvalidOperationException($"{w} has no term."),
        })]);
    }

    private LeanTerm Tuple(LeanTerm[] parts)
    {
        ModelValue[] three = [.. parts.Select((_, i) => _values.Variable(ModelType.Bits64, $"p{i}"))];
        return LeanSyntax.Of(_values.Tuple(three)!, parts);
    }

    private static object[] Plain(object[] with) => [.. with.Select(static w => w switch
    {
        ulong number => (UInt128)number,
        uint number => (UInt128)number,
        Number number => number.Value,
        Real real => real.Type == ModelType.Double ? (object)BitConverter.UInt64BitsToDouble((ulong)real.Bits) : BitConverter.UInt32BitsToSingle((uint)real.Bits),
        Cells cells => cells.Text,
        Names names => names.All,
        RunPlace place => new object[] { (UInt128)place.Object, (UInt128)place.Cell, (UInt128)place.Offset },
        _ => w,
    })];

    // ---- a world with nothing in it -------------------------------------------------------

    RunObject? IRunWorld.Load(ulong number) => null;

    ulong IRunWorld.StaticsOf(string type) => throw new NotSupportedException();

    ulong IRunWorld.OnceSet(string type, ulong cell) => throw new NotSupportedException();

    ulong IRunWorld.Literal(string assembly, string text) => throw new NotSupportedException();

    ulong IRunWorld.DataOf(string name) => throw new NotSupportedException();

    int IRunWorld.BytesOf(string type) => throw new NotSupportedException();

    bool IRunWorld.IsBelow(string type, string above) => throw new NotSupportedException();

    byte IRunWorld.Leftover(ulong question) => 0;

    bool IRunWorld.Says(string question, ulong time) => throw new NotSupportedException();

    bool IRunWorld.HasInstructions(string group) => throw new NotSupportedException();

    ulong IRunWorld.Answer(string question, ulong time) => throw new NotSupportedException();

    ulong IRunWorld.TypeOf(string type) => throw new NotSupportedException();

    bool IRunWorld.TypeSays(ulong type, string question, ulong other) => throw new NotSupportedException();

    ulong IRunWorld.TypeGives(ulong type, string question) => throw new NotSupportedException();

    string IRunWorld.CodeFor(string type, string method) => throw new NotSupportedException();

    int IRunWorld.IdentityHash(ulong number) => throw new NotSupportedException();

    ulong IRunWorld.AddressOf(ulong number, ulong cell) => throw new NotSupportedException();

    (ulong Target, ulong Dependent)? IRunWorld.HandleOf(ulong number) => null;
}
