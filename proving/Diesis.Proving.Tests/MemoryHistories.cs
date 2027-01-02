// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving.Tests;

/// <summary>What a run gives for a function of the library, and the same as a term of Lean. A test compares both.</summary>
/// <param name="About">What was asked, for a reader.</param>
/// <param name="Type">The type of the answer.</param>
/// <param name="Asked">The question as a term: the function with the memory and what it is given.</param>
/// <param name="Given">What the run gives.</param>
internal sealed record MemoryAnswer(string About, LeanTerm Type, LeanTerm Asked, LeanTerm Given);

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
        foreach (RealFunction function in RealFunction.All.Where(static f => f.Name.StartsWith("Dotnet.Vector.", StringComparison.Ordinal) || f.Name.StartsWith("Dotnet.BitOperations.", StringComparison.Ordinal) || f.Name.StartsWith("Dotnet.Instruction.", StringComparison.Ordinal)))
        {
            ModelValue[] variables = [.. function.Arguments.Select((t, i) => values.Variable(t, $"a{i}"))];
            for (int i = 0; i < each; i++)
            {
                UInt128[] given = [.. function.Arguments.Select(t => Some(t.Width))];
                object got = ModelRunner.ResultOf(function, [.. given.Select(static g => (object)g)]) ?? throw new InvalidOperationException($"{function.Name} throws.");
                yield return new MemoryAnswer($"{function.Name} {string.Join(' ', given)}", LeanSyntax.TypeOf(function.Result), LeanSyntax.Of(values.Calculate(function, variables), [.. given.Select((g, k) => Bits(function.Arguments[k].Width, g))]), Bits(function.Result.Width, (UInt128)got));
            }
        }

        UInt128 Some(int width)
        {
            if (width == 128) return Some(64) << 64 | Some(64);
            ulong ones = ulong.MaxValue >> (64 - width), any = (ulong)random.NextInt64(long.MinValue, long.MaxValue);
            // Bytes from 0 to 23 are numbers of bytes to pick, and a few ones are a mask.
            return ones & (random.Next(5) switch { 0 => (ulong)random.Next(70), 1 => ones - (ulong)random.Next(3), 2 => any & 0x1717_1717_1717_1717, 3 => any & (ulong)random.NextInt64() & (ulong)random.NextInt64(), _ => any });
        }
    }

    private static readonly string[] s_layouts = ["4", "8 o", "o p 16", "o", "p", "1 o 2", "4=3735928559 o 8=258"];

    private void Change()
    {
        ulong next = _memory.Next, top = _memory.Top;
        switch (random.Next(39))
        {
            case 0: Do("addNumbers", "int[]", 4UL, (uint)random.Next(5)); break;
            case 1: Do("addNumbers", "byte[]", 1UL, (uint)random.Next(20)); break;
            case 2 when random.Next(4) == 0: Do("addObjectFrom", "X.Node", (ulong)random.Next(3) << 16, new Cells(Pick(s_layouts))); break;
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
            case 27 when Bytes(1) is var (on, cell, last, rest):
            {
                int all = (int)(last + rest);
                Do("fill", on, cell, 0UL, (ulong)random.Next(1, 256), 1UL, (ulong)all);
                (RunMemory known, LeanTerm term) = (_memory, _term);
                for (int i = 0; i < 6; i++)
                {
                    int to = random.Next(all), from = random.Next(all);
                    object[] places = [on, cell, (ulong)to, random.Next(6) == 0 ? on + 1 : on, cell, (ulong)from, (ulong)random.Next(1, all - Math.Max(from, to) + 1)];
                    Do("overlaid", places);
                    // Of a cell with something in it that nobody knows, a kernel can read nothing. So what is asked is which bytes that are. Here they are zeros, and no other byte is.
                    ulong[] unknown = [.. Enumerable.Range(0, all).Select(static i => (ulong)i).Where(i => (UInt128)_memory.Calculate("read8", Plain([on, cell, i])) == 0)];
                    _answers.Add(new MemoryAnswer($"overlaid {string.Join(' ', places)}", LeanSyntax.TypeOf(ModelType.Memory), _term, unknown.Length == 0 ? term : TermOf(term, "forget", [on, cell, unknown[0], (ulong)unknown.Length])));
                    (_memory, _term) = (known, term);
                }
                break;
            }
            case 28 when _made.Count > 0:
            {
                ulong number = Pick(_made).Number;
                for (int i = random.Next(3); i >= 0; i--) Do("setDimension", number, (ulong)i, (uint)random.Next(5));
                break;
            }
            // An exception that .NET has made has cells of which nobody knows anything. Another object keeps what it has.
            case 29 when _made.Count > 0:
            {
                (ulong on, string type) = Pick(Of("System.Exception") is [_, ..] thrown && random.Next(4) > 0 ? [.. thrown.Select(static t => (t, "System.Exception"))] : _made);
                if (CellsOf(on).Select(static c => c.Cell).Take(type == "System.Exception" ? 3 : int.MaxValue).ToArray() is not { Length: > 0 } cells) break;
                ulong cell = Pick(cells);
                if (random.Next(2) == 0) Do("learnObject", on, cell, Object());
                else Do("learnNumber", on, cell, Pick([1UL, 2UL, 4UL, 8UL]), (ulong)random.Next(200));
                break;
            }
            case 30: Do("addBlock", (ulong)random.Next(20)); break;
            case 31 when Of("memory of the system") is [_, ..] blocks: Do("freeBlock", Pick(blocks)); break;
            case 32 when Of("System.Action") is [_, ..] first: Do("addCombined", Pick(first), Pick(first)); break;
            case 33 when Of("System.Action") is [_, ..] from:
            {
                (ulong all, ulong some) = (Pick(from), Pick(from));
                Tell("withoutCalls", all, some);
                Do("removeCalls", all, some);
                break;
            }
            case 34 when Of("System.Action") is [_, ..] of: Do("addCallList", Pick(of)); break;
            // Only a text that is being made becomes one. Another object stays what it is.
            case 35 when _made.Count > 0:
            {
                ulong number = Of(RunMemory.TextBeingMade) is [_, ..] begun && random.Next(5) > 0 ? Pick(begun) : Pick(_made).Number;
                Do("finishText", number);
                _made[_made.FindIndex(m => m.Number == number)] = (number, _memory.Find(number)!.Type);
                break;
            }
            // The same for cells with objects: the ones that nobody knows are null here, and no other one is.
            case 36:
            {
                const ulong Count = 8;
                (RunMemory begun, LeanTerm begin, ulong on) = (_memory, _term, _memory.Next);
                Do("addArray", "X.Words[]", new Cells("o"), (uint)Count);
                for (ulong i = 0; i < Count; i++) Do("writeObject", on, i, i + 1);
                (RunMemory known, LeanTerm term) = (_memory, _term);
                for (int i = 0; i < 4; i++)
                {
                    int to = random.Next((int)Count), from = random.Next((int)Count);
                    object[] places = [on, (ulong)to, random.Next(6) == 0 ? on + 1 : on, (ulong)from, (ulong)random.Next(1, (int)Count - Math.Max(from, to) + 1)];
                    Do("overlaidCells", places);
                    ulong[] unknown = [.. Enumerable.Range(0, (int)Count).Select(static i => (ulong)i).Where(i => (UInt128)_memory.Calculate("readObject", Plain([on, i])) == 0)];
                    _answers.Add(new MemoryAnswer($"overlaidCells {string.Join(' ', places)}", LeanSyntax.TypeOf(ModelType.Memory), _term, unknown.Length == 0 ? term : TermOf(term, "forgetSome", [on, unknown[0], (ulong)unknown.Length])));
                    (_memory, _term) = (known, term);
                }
                (_memory, _term) = (begun, begin);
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
            RunObject found = _memory.Find(number)!;
            for (int i = 0; i < 2; i++)
            {
                ulong cell = (random.Next(5) == 0 ? 0 : found.Begin) + (ulong)random.Next(found.Cells.Length + 2), offset = (ulong)random.Next(5);
                Tell("holds", number, cell, random.Next(9) == 0 ? ulong.MaxValue : offset, random.Next(9) == 0 ? ulong.MaxValue : (ulong)random.Next(9));
                Tell("holdsObject", number, cell, offset / 4);
                Tell("holdsPlace", number, cell, offset / 4);
            }
            if (Of("string") is [_, _, ..] texts) Tell("sameText", Pick(texts), Pick(texts));
        }
        Tell("sameText", Object(), 0UL);
        foreach (ulong block in Of("memory of the system")) Tell("sizeOfBlock", block);
        if (Of("System.Action") is [_, ..] calls)
        {
            Tell("callsOne", Pick(calls));
            Tell("callAt", Pick(calls), (uint)random.Next(4));
            Tell("isSameDelegate", Pick(calls), Pick(calls));
        }
        // Which objects an array takes only the types say. Null goes into each, and it is in each that nobody has written to.
        if (Of("X.Pair[]") is [_, ..] arrays)
        {
            ulong array = Pick(arrays);
            RunObject pairs = _memory.Find(array)!;
            int from = random.Next(pairs.Cells.Length + 1), nulls = pairs.Cells.Skip(from).TakeWhile(static c => c is 0UL).Count();
            Tell("canHold", array, 0UL);
            Tell("fitting", array, array, (ulong)from, (ulong)nulls);
            Tell("holdsObjects", array, "X.Pair[]", (ulong)random.Next(4), (ulong)random.Next(2), (ulong)random.Next(4));
        }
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

    /// <summary>What is in an object, with the number of each cell.</summary>
    private IEnumerable<(object? Content, ulong Cell)> CellsOf(ulong number) => _memory.Find(number) is { } one ? one.Cells.Select((c, i) => (c, one.Begin + (ulong)i)) : [];

    private (ulong Object, ulong Cell)? Cell<T>()
    {
        (ulong, ulong)[] all = [.. _made.SelectMany(m => CellsOf(m.Number).Select(c => (c.Content, m.Number, c.Cell))).Where(static c => c.Content is T).Select(static c => (c.Number, c.Cell))];
        return all.Length == 0 ? null : Pick(all);
    }

    /// <summary>A place with at least so many bytes, and how many there are from there on.</summary>
    private (ulong Object, ulong Cell, ulong Offset, ulong Count)? Bytes(int least)
    {
        (ulong Number, ulong Cell, int Length)[] all = [.. _made.SelectMany(m => CellsOf(m.Number).Select(c => (Bytes: c.Content as byte[], m.Number, c.Cell))).Where(c => c.Bytes?.Length >= least).Select(static c => (c.Number, c.Cell, c.Bytes!.Length))];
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
        _answers.Add(new MemoryAnswer($"{function} {string.Join(' ', with.Select(static w => w is Number n ? n.Value : w is Cells c ? c.Text : w is Real r ? r.Bits : w is Names a ? string.Join(',', a.All) : w))}", LeanSyntax.TypeOf(asked.Result), Term(function, with), given));
    }

    private LeanTerm Term(string function, object[] with) => TermOf(_term, function, with);

    private LeanTerm TermOf(LeanTerm memory, string function, object[] with)
    {
        RealFunction asked = RealFunction.OfMemory(function);
        ModelValue[] variables = [.. asked.Arguments.Select((t, i) => _values.Variable(t, $"a{i}"))];
        return LeanSyntax.Of(_values.Calculate(asked, variables), [memory, .. with.Select(w => w switch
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

    RunObject IRunWorld.NewArray(ulong type, uint length) => throw new NotSupportedException();

    ulong IRunWorld.KeptNumber(ulong number) => throw new NotSupportedException();

    ulong IRunWorld.KeptName(string type, string name) => throw new NotSupportedException();

    ulong IRunWorld.CurrentCulture => throw new NotSupportedException();

    ulong IRunWorld.PartOf(ulong culture, string property) => throw new NotSupportedException();

    ulong IRunWorld.InvariantFormat(bool isForDates) => throw new NotSupportedException();

    string IRunWorld.InCase(ulong? letters, bool isLarge, string text) => throw new NotSupportedException();

    bool IRunWorld.HasNoCultures => throw new NotSupportedException();

    bool IRunWorld.HasPlainLetters(ulong letters) => throw new NotSupportedException();

    string IRunWorld.OrdinalInCase(bool isLarge, string text) => throw new NotSupportedException();

    uint IRunWorld.UnicodeLetter(bool isLarge, uint letter) => throw new NotSupportedException();

    int IRunWorld.CompareTexts(ulong order, uint options, string a, string b) => throw new NotSupportedException();

    (int Index, int Length) IRunWorld.IndexInCulture(ulong order, uint options, bool fromEnd, bool isAtEdge, string a, string b) => throw new NotSupportedException();

    long IRunWorld.LocalZone(ulong time) => throw new NotSupportedException();

    (uint Status, string Text) IRunWorld.DateInCulture(ulong dates, string format, ulong time, long zone) => throw new NotSupportedException();

    int IRunWorld.BytesOf(string type) => throw new NotSupportedException();

    bool IRunWorld.IsBelow(string type, string above) => throw new NotSupportedException();

    byte IRunWorld.Leftover(ulong question) => 0;

    bool IRunWorld.Says(string question, ulong time) => throw new NotSupportedException();

    bool IRunWorld.HasInstructions(string group) => throw new NotSupportedException();

    ulong IRunWorld.Answer(string question, ulong time) => throw new NotSupportedException();

    ulong IRunWorld.TypeOf(string type) => throw new NotSupportedException();

    bool IRunWorld.TypeSays(ulong type, string question, ulong other) => throw new NotSupportedException();

    ulong IRunWorld.TypeGives(ulong type, string question) => throw new NotSupportedException();

    string? IRunWorld.TypeText(ulong type, string question) => throw new NotSupportedException();

    ulong IRunWorld.KeptTypeText(ulong type, string question) => throw new NotSupportedException();

    string IRunWorld.CodeFor(string type, string method) => throw new NotSupportedException();

    int IRunWorld.IdentityHash(ulong number) => throw new NotSupportedException();

    ulong IRunWorld.AddressOf(ulong number, ulong cell) => throw new NotSupportedException();

    (ulong Target, ulong Dependent)? IRunWorld.HandleOf(ulong number) => null;
}
