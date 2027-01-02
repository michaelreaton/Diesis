// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections;
using System.Collections.Generic;
using System.ComponentModel;
using System.Dynamic;
using System.Globalization;
using System.IO;
using System.Numerics;
using System.Text;
using System.Threading.Tasks;

namespace Diesis.Samples;

/// <summary>Objects that a test makes itself, and others that come to it from somewhere. Each method that stands for another one notes when it runs.</summary>
internal static class Births
{
    /// <summary>What has run, in the words in which the list for an old test names it.</summary>
    public static readonly List<string> Ran = [];

    private static T Note<T>(T value, string method)
    {
        Ran.Add(method);
        return value;
    }

    public interface IItem
    {
        int Cost();
    }

    public class Price : IItem
    {
        public virtual int Cost() => Note(17, "Price.Cost()");

        public override string ToString() => Note("price", "Price.ToString()");
    }

    public sealed class Sale : Price
    {
        public override int Cost() => Note(9, "Sale.Cost()");
    }

    public sealed class Gift : IItem
    {
        public int Cost() => Note(0, "Gift.Cost()");
    }

    /// <summary>Anybody can put something there.</summary>
    public static IItem? Last;

    /// <summary>In the project there is only one class that has it.</summary>
    public interface IRare
    {
        int Count();
    }

    public sealed class Found : IRare
    {
        public int Count() => Note(1, "Found.Count()");
    }

    /// <summary>It is not rare. A class of the test that is derived from it can be.</summary>
    public class Many
    {
        public virtual int Count() => Note(41, "Many.Count()");
    }

    private static IRare? s_kept;

    public static void Keep(IRare one) => s_kept = one;

    public static IRare Kept() => s_kept!;

    /// <summary>The code says which class comes.</summary>
    public static IItem Best() => new Sale();

    public static int Special() => Note(27, "Special()");

    public static void Load<T>(T list) where T : IList<IItem> => list[0] = new Price();

    public static void Fill<T>(T list)
    {
        if (list is IList<IItem> items) items[0] = new Price();
    }

    public static void Reset(IEnumerable<IItem> list)
    {
        if (list is IList<IItem> items) items[0] = new Price();
    }

    /// <summary>A list of itself. What is in it can be of a class below.</summary>
    public class Node : List<Node>
    {
        public Node() => Add(new Leaf());

        protected Node(bool isLeaf) => Capacity = isLeaf ? 0 : 1;

        public virtual int Size() => Note(1, "Node.Size()");
    }

    public sealed class Leaf : Node
    {
        public Leaf() : base(true)
        {
        }

        public override int Size() => Note(29, "Leaf.Size()");
    }

    /// <summary>A list of the same class for another type argument.</summary>
    public class Tree<T> : List<Tree<IItem>>
    {
        public virtual int Size() => Note(0, "Tree<Diesis.Samples.Births.IItem>.Size()");
    }

    public sealed class Branch : Tree<IItem>
    {
        public override int Size() => Note(19, "Branch.Size()");
    }

    public static Tree<int> Root() => [new Branch()];

    public interface IPair<TFirst, TSecond>
    {
        int Pair();
    }

    /// <summary>It has the interface twice, and the two are not the same.</summary>
    public sealed class Repeated : IPair<int, string>, IPair<string, int>
    {
        int IPair<int, string>.Pair() => Note(1, "Repeated.Diesis.Samples.Births.IPair<System.Int32,System.String>.Pair()");

        int IPair<string, int>.Pair() => Note(2, "Repeated.Diesis.Samples.Births.IPair<System.String,System.Int32>.Pair()");
    }

    public interface IReads<in T>
    {
        int Read(T item);
    }

    /// <summary>What reads everything also reads words.</summary>
    public sealed class ReadsAll : IReads<object>
    {
        public int Read(object item) => Note(5, "ReadsAll.Read(object)");
    }

    public sealed class ReadsWords : IReads<string>
    {
        public int Read(string item) => Note(6, "ReadsWords.Read(string)");
    }

    /// <summary>A price that says itself what it is, for the comparisons that only .NET makes.</summary>
    public readonly struct Amount(int euros) : IEquatable<Amount>, IComparable<Amount>
    {
        public int Euros => euros;

        public bool Equals(Amount other) => Note(Euros == other.Euros, "Amount.Equals(Diesis.Samples.Births.Amount)");

        public override bool Equals(object? obj) => Note(obj is Amount other && Euros == other.Euros, "Amount.Equals(object)");

        public override int GetHashCode() => Note(Euros, "Amount.GetHashCode()");

        public int CompareTo(Amount other) => Note(Euros.CompareTo(other.Euros), "Amount.CompareTo(Diesis.Samples.Births.Amount)");
    }

    /// <summary>The code of a method with <c>yield</c> runs when somebody goes through what it gives.</summary>
    public sealed class Stock
    {
        private readonly IEnumerable<int> _numbers = Count();

        /// <summary>Anybody can put something else there.</summary>
        public IEnumerable<int> Numbers { get; set; } = Count();

        public IEnumerable<int> Read() => _numbers;

        private static IEnumerable<int> Count()
        {
            yield return Note(1, "Stock.Count()");
        }

        public static IEnumerable<int> Inside()
        {
            return Inner();

            static IEnumerable<int> Inner()
            {
                yield return Note(2, "Stock.Inside()");
            }
        }

        public static IEnumerable<string> Words()
        {
            yield return Note("word", "Stock.Words()");
        }

        public static IAsyncEnumerable<int> Later { get; set; } = Wait();

        private static async IAsyncEnumerable<int> Wait()
        {
            await Task.Yield();
            yield return Note(3, "Stock.Wait()");
        }
    }

    /// <summary>A method that gives a row of rows leads from each type to the next one, without an end.</summary>
    public class Row<T>
    {
        public virtual Row<Row<T>> Rows() => new();

        public virtual int Count() => 0;
    }

    /// <summary>The compiler writes <c>==</c> for two signs. It asks the first one, by a method that the compiler writes for each class below, and that asks the one which stands here.</summary>
    public abstract record Sign;

    public sealed record Plus(int Size) : Sign
    {
        public bool Equals(Plus? other) => Note(Size == other?.Size, "Plus.Equals(Diesis.Samples.Births.Sign)");

        public override int GetHashCode() => Size;
    }

    public sealed record Minus(int Size) : Sign
    {
        public bool Equals(Minus? other) => Note(Size == other?.Size, "Minus.Equals(Diesis.Samples.Births.Sign)");

        public override int GetHashCode() => -Size;
    }

    public static T Same<T>(T one) => one;

    /// <summary>It gives something to run. Nobody can read off its type what that does.</summary>
    public static Func<int> Rule() => Special;

    public static Func<int> RuleOf(IItem item) => item.Cost;

    /// <summary>.NET calls the method here from another one with the same name and fewer parameters.</summary>
    public sealed class Words : TypeConverter
    {
        public override object ConvertFrom(ITypeDescriptorContext? context, CultureInfo? culture, object value) => Note(value, "Words.ConvertFrom(System.ComponentModel.ITypeDescriptorContext, System.Globalization.CultureInfo, object)");
    }

    public static TypeConverter Reader() => new Words();

    /// <summary>Only the class itself can open it, and make one.</summary>
    public sealed class Safe
    {
        private readonly int _content;

        private Safe(int content) => _content = Note(content, "Safe.new(int)");

        private int Open(int more) => Note(_content + more, "Safe.Open(int)");

        private static object Hidden() => Note<object>(new Price(), "Safe.Hidden()");

        public static int Opened() => new Safe(Hidden() is Price ? 1 : 0).Open(2);
    }

    // ---- what runs without a call that names it -----------------------------------------------------

    /// <summary>It runs what it gets, whatever that is.</summary>
    public static int Ask(Delegate rule) => (int)rule.DynamicInvoke()!;

    public static Action Bell() => static () => Special();

    /// <summary>It puts something else into the first variable of a lambda.</summary>
    public static void Swap(Func<int> rule) => rule.Target!.GetType().GetFields()[0].SetValue(rule.Target, new Price());

    public static void Put(IList list) => list.Add(new Price());

    public interface ILine
    {
        void WriteLine(char value);
    }

    /// <summary>.NET writes a text to it letter by letter. The method of the interface is one that .NET has.</summary>
    public sealed class Letters : TextWriter, ILine
    {
        public override Encoding Encoding => Encoding.UTF8;

        public override void Write(char value) => Note(value, "Letters.Write(char)");
    }

    public static ILine Line() => new Letters();

    public sealed class Week : IEnumerable<int>
    {
        public IEnumerator<int> GetEnumerator() => Note(Stock.Inside().GetEnumerator(), "Week.GetEnumerator()");

        IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
    }

    /// <summary>Who ends it does not see what runs then.</summary>
    public static IDisposable Open()
    {
        IEnumerator<int> open = Inner().GetEnumerator();
        open.MoveNext();
        return open;

        static IEnumerable<int> Inner()
        {
            try
            {
                yield return 1;
            }
            finally
            {
                Special();
            }
        }
    }

    /// <summary>It has something to do before the first one is used.</summary>
    public readonly struct Limit
    {
        static Limit() => Note(0, "Limit..cctor()");

        public int Most { get; }
    }

    public static class Started
    {
        static Started() => Note(0, "Started..cctor()");

        public static int Value => 1;
    }

    public sealed class Sized
    {
        private readonly int _size = Note(4, "Sized.new()");

        public int Size => Note(_size, "Sized.get_Size()");
    }

    public sealed class Step(int size) : IAdditionOperators<Step, Step, Step>
    {
        public int Size => Note(size, "Step.get_Size()");

        public static Step operator +(Step left, Step right) => Note(new Step(left.Size + right.Size), "Step.op_Addition(Diesis.Samples.Births.Step, Diesis.Samples.Births.Step)");
    }

    public sealed class Dice : Random
    {
        public override int Next(int maxValue) => Note(0, "Dice.Next(int)");
    }

    public static Random Chance() => new Dice();

    public sealed class Room : MemoryManager<int>
    {
        private readonly int[] _all = [1, 2];

        public override Span<int> GetSpan() => Note(_all, "Room.GetSpan()");

        public override MemoryHandle Pin(int elementIndex = 0) => throw new NotSupportedException();

        public override void Unpin() => Note(0, "Room.Unpin()");

        protected override void Dispose(bool disposing) => Note(0, "Room.Dispose(bool)");
    }

    private static readonly Room s_room = new();

    public static Memory<int> Part() => s_room.Memory;

    public sealed class Anything : DynamicObject
    {
        public override bool TryGetMember(GetMemberBinder binder, out object? result)
        {
            result = new Price();
            return true;
        }
    }

    public sealed class Lost : InvalidOperationException
    {
        public override string Message => Note("lost", "Lost.get_Message()");
    }

    public static void Lose() => throw new ArgumentException("It is not here.", new Lost());

    /// <summary>It compares itself with what .NET has for every struct.</summary>
    public readonly struct Ticket(Amount amount)
    {
        public int Euros => amount.Euros;
    }

    public sealed class Held
    {
        ~Held() => Special();
    }

    /// <summary>.NET makes an object of it for whoever asks what a class is marked with.</summary>
    [AttributeUsage(AttributeTargets.Class)]
    public sealed class RareAttribute : Attribute
    {
        public RareAttribute() => Note(0, "RareAttribute.new()");
    }

    [Rare]
    public sealed class Marked;

    public static event Action Rung
    {
        add => Note(0, "add_Rung(System.Action)");
        remove => Note(0, "remove_Rung(System.Action)");
    }
}
