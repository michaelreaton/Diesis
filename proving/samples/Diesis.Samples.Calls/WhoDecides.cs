// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Text.RegularExpressions;

namespace Diesis.Samples.Calls;

/// <summary>Methods with calls of which nobody knows what they do. The class that a method stands in says who decides it.</summary>
internal static class WhoDecidesSamples
{
    internal abstract class Animal
    {
        public abstract int Legs();

        /// <summary>More than is put in the place of a call.</summary>
        public int LegsInYears(int years)
        {
            int all = 0;
            for (int i = 0; i < years; i++) all += Legs();
            return all;
        }
    }

    /// <summary>Everybody can have such a class.</summary>
    public interface IShape
    {
        int Corners();
    }

    internal sealed class Triangle : IShape
    {
        public int Corners() => 3;
    }

    public interface IRound
    {
        int Corners();
    }

    public interface IMade<T>
    {
        static abstract T Make(int size);

        int Size();
    }

    /// <summary>What it is for an object is seen only where the text is made, in .NET.</summary>
    internal sealed class Named(string name)
    {
        public override string ToString() => name;
    }

    /// <summary>Without a text there is an exception in the place of the object, and both would be the first that is made.</summary>
    internal sealed class Triangles(int count)
    {
        private readonly IShape[] _all = [new Triangle(), new Triangle()];

        public int Corners()
        {
            int all = count;
            for (int i = 0; i < _all.Length; i++) all += _all[i].Corners();
            return all;
        }
    }

    /// <summary>Keeps what it is given.</summary>
    public sealed class Frame(IShape shape)
    {
        private readonly IShape _shape = shape;

        public int Corners() => _shape.Corners();
    }

    /// <summary>Does something at its end, whatever it was given for that.</summary>
    public sealed class Once(Action? end) : IDisposable
    {
        private Action? _end = end;

        /// <summary>One with a method of its own. Nobody knows here what <c>T</c> is.</summary>
        public static Once For<T>(T value, Action<T> end) => new(() => end(value));

        public void Dispose() => System.Threading.Interlocked.Exchange(ref _end, null)?.Invoke();
    }

    /// <summary>Keeps what it makes itself. That came from .NET, and nobody has looked what it is.</summary>
    public sealed class Reader
    {
        public IEqualityComparer<string> Usual { get; } = StringComparer.Create(System.Globalization.CultureInfo.InvariantCulture, true);

        public bool AreOne(string a, string b) => Usual.Equals(a, b);
    }

    public sealed class Shapes
    {
        private readonly List<IShape> _all = [];

        public static IShape? Last { get; set; }

        public void Add(IShape one) => _all.Add(one);
    }

    /// <summary>More than is put in the place of a call, and with a call in it of which nobody knows what it does.</summary>
    internal sealed class Round : IRound
    {
        public int Corners()
        {
            object[] parts = [new Named("a"), new Named("b")];
            return string.Concat(parts).Length;
        }
    }

    /// <summary>Makes its shapes itself.</summary>
    public sealed class Album
    {
        private readonly List<object> _parts = [new Named("a"), new Named("b")];

        public string First => string.Concat(_parts[0], "!");
    }

    /// <summary>Has no classes but those of this file, and nobody else can write one.</summary>
    private abstract class Hidden
    {
        public abstract string Name(object of);
    }

    private sealed class Seen : Hidden
    {
        public override string Name(object of) => "seen";
    }

    /// <summary>The object that decides came from outside.</summary>
    internal static class ByCaller
    {
        /// <summary>The hash of a text is made by .NET, with a number that it draws once.</summary>
        public static int OfNames(Dictionary<string, IShape> shapes) => shapes["a"].Corners();

        public static int OfArgument(IShape shape) => shape.Corners();

        public static int OfAnotherMethod(IShape shape) => Loop(shape, 3);

        private static int Loop(IShape shape, int times)
        {
            int all = 0;
            for (int i = 0; i < times; i++) all += shape.Corners();
            return all;
        }

        public static int OfField(Frame frame) => frame.Corners();

        public static int OfProperty() => Shapes.Last is { } last ? last.Corners() : 0;

        public static int OfArray(IShape[] shapes) => shapes[0].Corners();

        public static int OfList(List<IShape> shapes) => shapes[0].Corners();

        public static int OfResult(Func<IShape> next) => next().Corners();

        public static int OfDelegate(Func<int, int> next) => next(1);

        public static int OfLoop(IEnumerable<int> numbers)
        {
            int all = 0;
            foreach (int number in numbers) all += number;
            return all;
        }

        public static int OfOwnArray(IShape one, IShape two)
        {
            IShape[] both = [one, two];
            int all = 0;
            for (int i = 0; i < both.Length; i++) all += both[i].Corners();
            return all;
        }

        public static int OfOwnFrame(IShape shape)
        {
            var frame = new Frame(shape);
            return frame.Corners();
        }

        /// <summary>The library itself makes such objects as well, with a method for types that nobody knows here.</summary>
        public static void OfOnce(Once once) => once.Dispose();

        public static int OfParameterPlace(ref IShape shape) => shape.Corners();

        public static int OfType<T>(int size) where T : class, IMade<T> => T.Make(size).Size();

        public static int OfNew<T>() where T : class, IShape, new() => new T().Corners();

        public static string OfText(object given) => string.Concat(given, "!");

        public static int OfDictionary(Dictionary<int, IShape> shapes) => shapes[1].Corners();

        public static int OfLast(Stack<IShape> shapes) => shapes.Peek().Corners();

        public static string OfBoth(object given, string name, bool isGiven) => string.Concat(isGiven ? given : new Named(name), "!");
    }

    /// <summary>It is a method of .NET that decides, or the object comes from one.</summary>
    internal static class ByName
    {
        public static bool OfPattern(string text) => Regex.IsMatch(text, "^[a-z]+$");

        /// <summary>.NET makes the object, and only its method knows of which class.</summary>
        public static int OfNewByType(Type type) => ((IShape)Activator.CreateInstance(type)!).Corners();

        public static int OfField(Type type) => new Keeper((IShape)Activator.CreateInstance(type)!).Corners();
    }

    private sealed class Keeper(IShape shape)
    {
        private readonly IShape _shape = shape;

        public int Corners() => _shape.Corners();
    }

    internal static class Counting
    {
        public static int Most(IRound shape)
        {
            int most = 0;
            for (int i = 0; i < 3; i++) most = Math.Max(most, shape.Corners());
            return most;
        }
    }

    /// <summary>The code that is there decides, and a model could say what it does.</summary>
    internal static class ByCode
    {
        public static string OfWhatItMade(Album album) => album.First;

        /// <summary>Only .NET has classes behind this one. Nobody here asks for all of them.</summary>
        public static int OfIterators(IEnumerable<int> all) => all.ToList().Count;
    }

    /// <summary>No way leads to the call.</summary>
    internal static class ByNobody
    {
        public static bool OfComparer(Reader reader) => reader.AreOne("a", "A");

        public static string OfNumber(int number) => string.Concat((object)number, "!");

        public static string OfOwnObject(string name) => string.Concat(new Named(name), "!");

        public static string OfNull() => string.Concat((object?)null, "!");

        public static string OfText(string text) => string.Concat((object)text, "!");

        /// <summary>Everybody can have such a shape, but in this array there is only the one.</summary>
        public static int OfElementAfterNull(string text) => new Triangles(text.Length).Corners();

        private static T Newly<T>()
            where T : new() => new();

        /// <summary>The type parameter says of which class the object is.</summary>
        public static int OfNewOfParameter() => Newly<Triangle>().Corners();

        public static int OfFieldWithOne() => new Keeper(Newly<Triangle>()).Corners();

        public static int OfOwnDelegate() => Twice(static () => 3);

        private static int Twice(Func<int> next)
        {
            int all = 0;
            for (int i = 0; i < 2; i++) all += next();
            return all;
        }

        public static string OfOwnParts(string name)
        {
            object[] parts = [new Named(name), new Named("!")];
            return string.Concat(parts);
        }

        public static string OfOwnList(string name)
        {
            var parts = new List<object> { new Named(name) };
            return string.Concat(parts[0], "!");
        }

        public static int OfRound() => Counting.Most(new Round());

        /// <summary>Some texts are made character by character, and one is made by the first call of a method that keeps it.</summary>
        public static int OfMadeText(int number)
        {
            object[] all = [$"number {number}", number.ToString(CultureInfo.InvariantCulture), string.Concat("a", number > 3 ? "b" : "")];
            return all[number & 1].ToString()!.Length + all[2].ToString()!.Length;
        }

        private static readonly object[] s_shared = new object[Environment.ProcessorCount < 0 ? 0 : 2];

        /// <summary>The array is not without an element, though there is a zero in front of it in the code.</summary>
        public static string OfShared(string name)
        {
            s_shared[0] = new Named(name);
            return string.Concat(s_shared[0], "!");
        }

        /// <summary>Another delegate of this type, which never comes there.</summary>
        public static readonly Func<int> Other = static () =>
        {
            object[] parts = [new Named("a"), new Named("b")];
            return string.Concat(parts).Length;
        };
    }
}
