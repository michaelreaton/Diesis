// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading;

namespace Diesis.Samples;

/// <summary>Fields that are <c>readonly</c>, and that are handed on by reference to somebody who only reads them.</summary>
internal static class ReadOnlyFields
{
    private static readonly int Number = 3;
    private static readonly decimal Rate = 1.25m;
    private static readonly long Asked = 7;
    private static readonly Mark Marked = new(5);
    private static readonly int InASpan = 11;
    private static readonly Marker Kept = new(6);
    private static readonly Emptied Empty = new(8);
    private static readonly Mark[] Marks = [new(1), new(5), new(9)];
    private static readonly Mark Asking = new(12);

    public static int OfNumber() => Number;
    public static decimal OfRate() => Rate;
    public static long OfAsked() => Asked;
    public static int OfMarked() => Marked.Value;
    public static int OfInASpan() => InASpan;
    public static int OfKept() => Kept.Value;
    public static int OfEmpty() => Empty.First;
    public static int OfMarks(int i) => Marks[i].Value;
    public static int OfAsking() => Asking.Value;

    /// <summary>What a constructor does to its own fields is over when it ends. The numbers behind the span are none of them.</summary>
    public static int OfMadeByOthers(MadeByOthers it, Span<int> others) { int before = it.Parsed + it.Exchanged + it.Set; others[0] = 99; return it.Parsed + it.Exchanged + it.Set - before; }

    /// <summary>They are looked at for what they do to the fields. Not all of them have a model.</summary>
    internal static class Readers
    {
        public static int Twice() => Twice(in Number) + Twice(in Number);
        private static int Twice(in int number) { ref readonly int same = ref number; return same * 2; }
        public static bool IsMore(decimal than) => Rate.CompareTo(than) > 0 || decimal.Truncate(Rate) > than;
        public static string AsText() => Asked.ToString() + Marked.ToString() + Marked.Twice() + Marked.Equals(new Mark(2)) + (Marked == new Mark(3));
        public static int Count() { var one = new ReadOnlySpan<int>(in InASpan); return one.Length + one[0] + MemoryMarshal.CreateReadOnlySpan(in InASpan, 1).IndexOf(11); }
        public static int OfAnObject() => Kept.Again() + Kept.InASpan();
        public static int FindMark(int value) => Array.IndexOf(Marks, new Mark(value)) + new ReadOnlySpan<Mark>(Marks).IndexOf(new Mark(value));
        public static bool Asks(object? other) => Asking.Equals(other) || Asking.GetHashCode() == 3;
    }

    internal struct Two(int first, int second)
    {
        public int First = first, Second = second;
    }

    /// <summary>Its setter makes the field empty where it stands.</summary>
    internal sealed class Emptied(int number)
    {
        private readonly Two _both = new(number, number + 1);
        public int First => _both.First;
        public bool IsEmpty { get => _both.First == 0; init { if (value) _both = default; } }
    }

    /// <summary>The constructor hands its fields to methods that write to them, and to one that is given one of them twice.</summary>
    internal sealed class MadeByOthers
    {
        public readonly int Parsed, Exchanged, Set;

        public MadeByOthers(string text)
        {
            if (!int.TryParse(text, out Parsed)) Parsed = 3;
            Interlocked.Exchange(ref Exchanged, 5);
            ref int here = ref Set;
            here = 4;
            Add(ref here, in Parsed);
        }

        private static void Add(ref int to, in int number) => to += number;
    }

    internal readonly record struct Mark(int Value)
    {
        public int Twice() => 2 * Value;
    }

    internal sealed class Marker(int value)
    {
        private readonly int _value = value;
        public int Value => _value;
        public int Again() => Add(in _value);
        public int InASpan() => new ReadOnlySpan<int>(in _value)[0];
        private static int Add(in int number) => number + number;
    }
}

/// <summary>Here somebody writes through such a reference, without <c>unsafe</c>, or lets .NET compare a struct that then writes to itself.</summary>
internal static class RefusedReadOnlyFields
{
    private static readonly int Number = 3;
    private static readonly int Handed = 3;
    private static readonly int Made = 3;
    private static readonly int Back = 3;
    private static readonly int Unlocked = 3;
    private static readonly Wavering Compared = new() { Number = 3 };
    private static readonly Pretending Pretended = new(3);
    private static readonly Marker Kept = new(3);
    private static readonly Marker Inside = new(3);
    private static readonly Holding Held = new(3);
    private static readonly Choosing Chosen = new(3);
    private static readonly ChoosingInTurn ChosenInTurn = new(3);
    private static readonly TakingAnother Another = new(3);
    private static readonly TakingInASetter InASetter = new(3);
    private static readonly TakingByName ByName = new(3);
    private static readonly int ByADelegate = 3;
    private static readonly int InAStruct = 3;
    private static readonly (int First, int Second) Half = (3, 4);
    private static readonly Pretending[] Sought = [new(3), new(1)];

    public static int OfNumber() => Number;
    public static void WriteNumber() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in Number)) = 99;
    public static int OfHanded() => Handed;
    public static void WriteHanded() => Write(in Handed);
    private static void Write(in int number) => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in number)) = 99;
    public static int OfMade() => Made;
    public static void WriteMade() { ref readonly int made = ref Made; MemoryMarshal.GetReference(MemoryMarshal.CreateReadOnlySpan(in made, 1)) = 99; }
    public static int OfBack() => Back;
    public static void WriteBack() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in Itself(in Back))) = 99;
    private static ref readonly int Itself(in int number) => ref number;
    public static int OfUnlocked() => Unlocked;
    public static void WriteUnlocked() => Unsafe.AsRef(in Unlocked) = 99;
    public static int OfCompared() => Compared.Number;
    public static void WriteCompared() => _ = new ReadOnlySpan<Wavering>(in Compared).SequenceCompareTo([default]);
    public static int OfPretended() => Pretended.Number;
    public static void WritePretended() => _ = Pretended.Equals(default);
    public static int OfKept() => Kept.Value;
    public static void WriteKept() => Kept.Write();
    public static int OfInside() => Inside.Value;
    public static void WriteInside() => Inside.WriteTo(Inside);
    public static int OfHeld() => Held.Value;
    public static void WriteHeld() => Held.Compare();
    public static int OfChosen() => Chosen.Value;
    public static void WriteChosen() => _ = new Choosing(Chosen, isOther: true);
    public static int OfChosenInTurn() => ChosenInTurn.Value;
    public static void WriteChosenInTurn() => _ = new ChoosingInTurn(ChosenInTurn, isThis: false);
    public static int OfAnother() => Another.Value;
    public static void WriteAnother() => _ = new TakingAnother(Another);
    public static int OfInASetter() => InASetter.Value;
    public static void WriteInASetter() => _ = new TakingInASetter(4) { Other = InASetter };
    public static int OfByName() => ByName.Value;
    public static void WriteByName() => _ = new TakingByName(ByName);
    public static int OfByADelegate() => ByADelegate;
    public static void WriteByADelegate() { Takes write = Write; write(in ByADelegate); }
    private delegate void Takes(in int number);
    public static int OfInAStruct() => InAStruct;
    public static void WriteInAStruct() => new Keeping(in InAStruct).Write();
    public static int OfHalf() => Half.First;
    public static void WriteHalf() => Write(in Half.First);
    public static int OfSought() => Sought[0].Number;
    public static void WriteSought() => _ = Array.IndexOf(Sought, new Pretending(1));

    /// <summary>Whoever makes a <see cref="Leaving"/> can write to it as long as they like.</summary>
    public static int AcrossAWrite(Leaving it, Span<int> rest) { int before = it.Value; rest[0] = 99; return it.Value - before; }
    public static int AcrossAWriteToASpan(LeavingASpan it, Span<int> rest) { int before = it.Value; rest[0] = 99; return it.Value - before; }

    /// <summary>The static constructor of a generic type runs once for each choice of the type arguments, and it can name the fields of another choice.</summary>
    public static int OfBoxes() => ReadsABox.Of();
    public static void WriteBoxes() => _ = Box<string>.Value;
    public static int OfAssignedBoxes() => ReadsAnAssignedBox.Of();
    public static void WriteAssignedBoxes() => _ = AssignedBox<string>.Value;

    internal sealed class Marker(int value)
    {
        private readonly int _value = value;
        public int Value => _value;
        public void Write() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in _value)) = 99;
        public void WriteTo(Marker other) { if (_value == other._value) other.Write(); }
    }

    internal sealed class Holding(int value)
    {
        private readonly Wavering _value = new() { Number = value };
        public int Value => _value.Number;
        public void Compare() => _ = new ReadOnlySpan<Wavering>(in _value).SequenceCompareTo([default]);
    }

    /// <summary>A constructor may write to the fields of its own object, and here it takes those of another one.</summary>
    internal sealed class Choosing
    {
        private readonly int _value;
        public int Value => _value;
        public Choosing(int value) => _value = value;
        public Choosing(Choosing other, bool isOther) { ref readonly int chosen = ref (isOther ? other : this)._value; MemoryMarshal.GetReference(new ReadOnlySpan<int>(in chosen)) = 99; }
    }

    /// <summary>The same in the other order. The compiler then writes <c>this</c> right before the field.</summary>
    internal sealed class ChoosingInTurn
    {
        private readonly int _value;
        public int Value => _value;
        public ChoosingInTurn(int value) => _value = value;
        public ChoosingInTurn(ChoosingInTurn other, bool isThis) { ref readonly int chosen = ref (isThis ? this : other)._value; MemoryMarshal.GetReference(new ReadOnlySpan<int>(in chosen)) = 99; }
    }

    internal sealed class TakingAnother
    {
        private readonly int _value;
        public int Value => _value;
        public TakingAnother(int value) => _value = value;
        public TakingAnother(TakingAnother other) => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in other._value)) = 99;
    }

    internal sealed class TakingInASetter(int value)
    {
        private readonly int _value = value;
        public int Value => _value;
        public TakingInASetter Other { init { MemoryMarshal.GetReference(new ReadOnlySpan<int>(in value._value)) = 99; _value = 5; } }
    }

    internal sealed class TakingByName
    {
        private readonly int _value;
        public int Value => _value;
        public TakingByName(int value) => _value = value;
        public TakingByName(TakingByName other) { TakingByName me = this; if (other is not null) me = other; MemoryMarshal.GetReference(new ReadOnlySpan<int>(in me._value)) = 99; }
    }

    private readonly ref struct Keeping(in int number)
    {
        private readonly ref readonly int _number = ref number;
        public void Write() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in _number)) = 99;
    }

    internal sealed class Leaving
    {
        private readonly int _value;
        public int Value => _value;
        public Leaving(int value, out Span<int> rest) { _value = value; rest = MemoryMarshal.CreateSpan(ref _value, 1); }
    }

    /// <summary>The method that is given the field leaves it in another span.</summary>
    internal sealed class LeavingASpan
    {
        private readonly int _value;
        public int Value => _value;
        public LeavingASpan(int value, out Span<int> rest) { rest = default; _value = value; Leave(ref _value, ref rest); }
        private static void Leave([UnscopedRef] ref int number, ref Span<int> rest) => rest = new Span<int>(ref number);
    }

    internal static class Box<T>
    {
        public static readonly int Value = 3;
        static Box() { if (typeof(T) == typeof(string)) MemoryMarshal.GetReference(new ReadOnlySpan<int>(in Box<int>.Value)) = 99; }
    }

    internal static class AssignedBox<T>
    {
        public static readonly int Value = 3;
        static AssignedBox() { if (typeof(T) == typeof(string)) AssignedBox<int>.Value = 99; }
    }

    internal static class ReadsABox { private static readonly int X; static ReadsABox() { for (int i = 0; i < 1; i++) X += Box<int>.Value; } public static int Of() => X; }
    internal static class ReadsAnAssignedBox { private static readonly int X; static ReadsAnAssignedBox() { for (int i = 0; i < 1; i++) X += AssignedBox<int>.Value; } public static int Of() => X; }
}

/// <summary>
/// Constructors that hand on a reference to a <c>readonly</c> field of their object while they run. Whoever is given the object as well sees the field change. <c>Seen</c> is what such a method gave.
/// </summary>
internal static class FieldsHandedOn
{
    public static int Beside(Counting it, ref int number) { number = 5; return it.Value; }
    public static int BesideInASetter(Setting it, ref int number) { number = 5; return it.Value; }
    public static int BesideInAnother(Holder it, ref int number) { number = 5; return it.Of.Value; }
    public static int BesideOfItself(Filling it, ref int number) => it.Fill(ref number);
    public static int Alone(Placed it, ref int number) { number = 5; return it.Value; }
    public static int AloneInAStruct(Placed it, ref Spot spot) { spot = new Spot(5); return it.First; }
    public static int BesideInACollection(Finding it, ref int number) { number = 5; return it.Value; }
    public static int BesideInAQuestion(Asking<Answer> it, ref Answer answer) { answer = new Answer(5); return it.Of.Number; }
    public static int BesideOfAKnownOne(KnownToAll it, ref int number) { number = 5; return it.Value; }
    public static int BesideOfAHandle(ByAHandle it, ref int number) { number = 5; return it.Value; }
    public static int BesideInABaseClass(BelowAKnownOne it, ref int number) { number = 5; return it.Value; }
    public static int BesideByADistance(ByADistance it, ref int number) { number = 5; return it.Value; }
    public static int AloneWhileItReads(Read it, ref int number) { number = 5; return it.Value; }

    internal readonly struct Spot(int value)
    {
        public int Value { get; } = value;
    }

    internal sealed class Counting
    {
        private readonly int _value;
        public int Value => _value;
        public int Seen { get; }
        public Counting(int value) { _value = value; Seen = Beside(this, ref _value); }
    }

    internal sealed class Setting
    {
        private readonly int _value;
        public static int Seen { get; private set; }
        public int Value { get => _value; init { _value = value; Seen = BesideInASetter(this, ref _value); } }
        public Setting(int value) => _value = value;
    }

    internal sealed class Held
    {
        private readonly int _value;
        public int Value => _value;
        public int Seen { get; }
        public Held(int value) { _value = value; Seen = BesideInAnother(new Holder(this), ref _value); }
    }

    internal sealed class Holder(Held of)
    {
        public Held Of { get; } = of;
    }

    internal sealed class Filling
    {
        private readonly int _value;
        public int Value => _value;
        public int Seen { get; }
        public Filling(int value) { _value = value; Seen = Fill(ref _value); }
        public int Fill(ref int number) { number = 5; return _value; }
    }

    /// <summary>Nobody here has the object beside a field of it. The place of a struct goes to its constructor in every such line of C#.</summary>
    internal sealed class Placed
    {
        private readonly int _value;
        private readonly Spot _spot;
        public int Value => _value;
        public int First => _spot.Value;
        public Placed(int value) { Set(ref _value, value); _spot = new Spot(value); }
        private static void Set(ref int number, int value) => number = value;
    }

    /// <summary>.NET says only what a collection can do. What this one does stands here, and it has the object.</summary>
    internal sealed class Finding
    {
        private readonly int _value;
        public int Value => _value;
        public int Seen { get; }
        public Finding(int value)
        {
            _value = value;
            var all = new Finder(this);
            ((IReadOnlyDictionary<int, int>)all).TryGetValue(0, out _value);
            Seen = all.Seen;
        }
    }

    internal sealed class Finder(Finding of) : IReadOnlyDictionary<int, int>
    {
        public int Seen { get; private set; }
        public bool TryGetValue(int key, out int value) { value = 0; Seen = BesideInACollection(of, ref value); return true; }
        public int this[int key] => key;
        public IEnumerable<int> Keys => [];
        public IEnumerable<int> Values => [];
        public int Count => 0;
        public bool ContainsKey(int key) => false;
        public IEnumerator<KeyValuePair<int, int>> GetEnumerator() => Enumerable.Empty<KeyValuePair<int, int>>().GetEnumerator();
        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    /// <summary>A question of .NET that a struct answers where it stands, in the field.</summary>
    internal sealed class Asking<T> where T : struct, IEquatable<Asking<T>>
    {
        private readonly T _of;
        public T Of => _of;
        public bool IsAnswered { get; }
        public Asking(T of) { _of = of; IsAnswered = _of.Equals(this); }
    }

    internal struct Answer(int number) : IEquatable<Asking<Answer>>
    {
        public int Number { get; } = number;
        public static int Seen { get; private set; }
        public bool Equals(Asking<Answer>? other) { Seen = BesideInAQuestion(other!, ref this); return true; }
    }

    internal sealed class KnownToAll
    {
        private static KnownToAll? s_last;
        private readonly int _value;
        public int Value => _value;
        public int Seen { get; }
        public KnownToAll(int value) { _value = value; s_last = this; Seen = Ask(ref _value); }
        private static int Ask(ref int number) => BesideOfAKnownOne(s_last!, ref number);
    }

    internal sealed class ByAHandle
    {
        private readonly int _value;
        public int Value => _value;
        public int Seen { get; }
        public ByAHandle(int value)
        {
            _value = value;
            var handle = GCHandle.Alloc(this);
            Seen = Ask(GCHandle.ToIntPtr(handle), ref _value);
            handle.Free();
        }
        private static int Ask(nint handle, ref int number) => BesideOfAHandle((ByAHandle)GCHandle.FromIntPtr(handle).Target!, ref number);
    }

    /// <summary>It gives away how far its field is from the beginning of the memory. With that anybody can find the field, until .NET moves the object. So no test does it.</summary>
    internal sealed class ByADistance
    {
        private readonly int _value;
        public int Value => _value;
        public nint Distance { get; }
        public ByADistance(int value) { _value = value; Distance = To(ref _value); }
        private static nint To(ref int number) => Unsafe.ByteOffset(ref Unsafe.NullRef<int>(), ref number);
    }

    internal class AKnownOne
    {
        protected static AKnownOne? Last { get; private set; }
        public AKnownOne() => Last = this;
    }

    internal sealed class BelowAKnownOne : AKnownOne
    {
        private readonly int _value;
        public int Value => _value;
        public int Seen { get; }
        public BelowAKnownOne(int value) { _value = value; Seen = Ask(ref _value); }
        private static int Ask(ref int number) => BesideInABaseClass((BelowAKnownOne)Last!, ref number);
    }

    /// <summary>What most programs do: the object is nobody's yet, and .NET or another method writes the field.</summary>
    internal sealed class Read : Named
    {
        private readonly int _value;
        private readonly int _other;
        public int Value => _value + _other;
        public Read(string text, Dictionary<string, int> known)
            : base(text)
        {
            if (!int.TryParse(text, out _value)) known.TryGetValue(text, out _other);
        }
    }

    internal abstract class Named(string name)
    {
        public string Name { get; } = name;
    }
}

/// <summary>Fields that a method reads while the static constructor has not written them for the last time. What a model says of the method is what it does from then on.</summary>
internal static class StillStarting
{
    public static int OfReadTooEarly() => ReadTooEarly.Of();
    public static int OfReadThroughAPlace() => ReadThroughAPlace.Of();
    public static int OfTableReadTooEarly(int at) => TableReadTooEarly.Of(at);
    public static int OfReadInTime() => ReadInTime.Of();
    public static int OfTableReadInTime(int at) => TableReadInTime.Of(at);

    internal static class ReadTooEarly
    {
        private static readonly int X;
        public static readonly int Seen;
        static ReadTooEarly() { X = 1; Seen = Of(); X = 10; }
        public static int Of() => X;
    }

    internal static class ReadThroughAPlace
    {
        private static readonly int X;
        public static readonly int Seen;
        static ReadThroughAPlace() { X = 1; Seen = Change(ref X); }
        private static int Change(ref int number) { int before = Of(); number = 5; return before; }
        public static int Of() => X;
    }

    internal static class TableReadTooEarly
    {
        private static readonly int[] Table = new int[4];
        public static readonly int Seen;
        static TableReadTooEarly() { Seen = Of(2); for (int i = 0; i < Table.Length; i++) Table[i] = i * i; }
        public static int Of(int at) => Table[at & 3];
    }

    internal static class ReadInTime
    {
        private static readonly int X;
        public static readonly int Seen;
        static ReadInTime() { X = 1; X = 10; Seen = Of(); }
        public static int Of() => X;
    }

    internal static class TableReadInTime
    {
        private static readonly int[] Table = new int[4];
        public static readonly int Seen;
        static TableReadInTime() { for (int i = 0; i < Table.Length; i++) Table[i] = i * i; Seen = Of(2); }
        public static int Of(int at) => Table[at & 3];
    }
}

/// <summary>Fields that other assemblies can name. The one with the old tests reads all of them, and writes to some.</summary>
internal static class SharedFields
{
    public static readonly int Read = 3;
    public static readonly int Written = 3;
    public static readonly SharedMark Marked = new(3);
    public static readonly SharedCounter Counted = new(3);
    public static readonly SharedTotal Untouched = new(3);

    public static int OfRead() => Read;
    public static int OfWritten() => Written;
    public static int OfMarked() => Marked.Value;
    public static int OfCounted() => Counted.Value;
    public static int OfUntouched() => Untouched.Value;
    public static int Twice(in int number) => number * 2;
}

internal readonly struct SharedMark(int value)
{
    public readonly int Value = value;
    public int And(int other) => Value + other;
}

internal sealed class SharedCounter(int value)
{
    public readonly int Value = value;
}

internal sealed class SharedTotal(int value)
{
    public readonly int Value = value;
}
