// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Linq;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading;

namespace Diesis.Samples.Calls;

/// <summary>Methods with calls of which nobody knows what they do. The class that a method stands in says who decides it.</summary>
internal static partial class WhoDecidesSamples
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

    public class Drawn
    {
        public int Lines = 1;
    }

    /// <summary>Anybody can derive from it.</summary>
    public class Figure : Drawn
    {
        public virtual int Sides() => Lines;
    }

    /// <summary>What it is for an object is seen only where the text is made, in .NET.</summary>
    internal sealed class Named(string name)
    {
        public override string ToString() => name;
    }

    private sealed class Packed(object what)
    {
        public readonly object What = what;
    }

    /// <summary>It writes everything in its own way.</summary>
    private sealed class Provider : IFormatProvider, ICustomFormatter
    {
        public object? GetFormat(Type? formatType) => formatType == typeof(ICustomFormatter) ? this : null;

        public string Format(string? format, object? arg, IFormatProvider? formatProvider) => "a part";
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

    /// <summary>Fills its list, its table and its queue itself, and nobody else has them.</summary>
    public sealed class Notes
    {
        private readonly List<object> _all = [];

        private readonly Dictionary<int, object> _byNumber = [];

        private readonly Queue<object> _waiting = new();

        public void Add(string name)
        {
            _all.Add(new Named(name));
            _byNumber[name.Length] = new Named(name);
            _waiting.Enqueue(new Named(name));
        }

        public string First => string.Concat(_all[0], "!");

        public string OfNumber(int number) => string.Concat(_byNumber[number], "!");

        public string Next => string.Concat(_waiting.Peek(), "!");
    }

    /// <summary>The same with a list that it was given once.</summary>
    public sealed class Copied(IEnumerable<object> from)
    {
        private readonly List<object> _all = [.. from];

        public string First => string.Concat(_all[0], "!");
    }

    /// <summary>Nobody can have a class below this one.</summary>
    public sealed class Ticket
    {
        public int Number;

        public object? Extra;

        public override string ToString() => Number == 0 ? "none" : "some";

        public string Itself() => string.Concat(this, "!");
    }

    public class Seat
    {
        public Ticket Ticket = new();
    }

    public interface ISay
    {
        string Say();
    }

    public sealed class Spoken : ISay
    {
        public string Say() => "one";
    }

    public sealed class Echo(ISay of) : ISay
    {
        public string Say() => of.Say() + of.Say();
    }

    /// <summary>It has a field of the same name and in the same place as the next one, but always with the same in it.</summary>
    public sealed class Fixed
    {
        internal readonly ISay Of = new Spoken();
    }

    public sealed class Quoted(ISay of)
    {
        internal readonly ISay Of = of;
    }

    /// <summary>A tree, of which only the last branch has something.</summary>
    public sealed class Branch
    {
        private readonly Branch[] _below;

        private readonly object? _leaf;

        private object? _last;

        public Branch(string name) => (_below, _leaf) = ([], new Named(name));

        public Branch(string name, int depth) => _below = [depth == 0 ? new Branch(name) : new Branch(name, depth - 1)];

        public void Look()
        {
            Branch[] at = [this];
            while (at[0]._below.Length > 0) at = at[0]._below;
            _last = at[0]._leaf;
        }

        public string Last => string.Concat(_last, "!");
    }

    /// <summary>Gives on what it was given before.</summary>
    public sealed class Relay
    {
        private object? _first;

        private object? _second;

        private object? _third;

        public object? First => _first;

        public void Begin(object one) => _first = one;

        public void Next()
        {
            _second = _first;
            _third = First;
        }

        public string Second => string.Concat(_second, "!");

        public string Third => string.Concat(_third, "!");
    }

    /// <summary>Has such an object, which nobody else has, and things of .NET with objects that it makes.</summary>
    public sealed class Holder(string name)
    {
        private readonly Relay _relay = new();

        private readonly Tuple<object, int> _pair = new(new Named(name), 1);

        private readonly IReadOnlyDictionary<int, object> _table = new Table(name);

        private object? _ofPair, _ofTable;

        public void Fill()
        {
            _relay.Begin(new Named(name));
            _relay.Next();
            _ofPair = _pair.Item1;
            _ofTable = _table.GetValueOrDefault(1);
        }

        public string Second => _relay.Second;

        public string Third => _relay.Third;

        public string OfPair => string.Concat(_ofPair, "!");

        public string OfTable => string.Concat(_ofTable, "!");
    }

    /// <summary>Has the same for each number.</summary>
    private sealed class Table(string name) : IReadOnlyDictionary<int, object>
    {
        public object this[int key] => new Named(name);

        public IEnumerable<int> Keys => [];

        public IEnumerable<object> Values => [];

        public int Count => 0;

        public bool ContainsKey(int key) => true;

        public bool TryGetValue(int key, out object value)
        {
            value = new Named(name);
            return true;
        }

        public IEnumerator<KeyValuePair<int, object>> GetEnumerator() => Enumerable.Empty<KeyValuePair<int, object>>().GetEnumerator();

        IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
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
    internal static partial class ByCaller
    {
        /// <summary>An object behind the class above can be a figure.</summary>
        public static int OfClassAbove(Drawn one) => ByNobody.SidesOf(one);

        /// <summary>A figure that a caller has written can be a shape as well.</summary>
        public static int OfShapeThatIsFigure(IShape one) => ByNobody.SidesOf(one);

        /// <summary>The hash of a text is made by .NET, with a number that it draws once.</summary>
        public static int OfNames(Dictionary<string, IShape> shapes) => shapes["a"].Corners();

        public static int OfArgument(IShape shape) => shape.Corners();

        /// <summary>The method that is called asks for two classes that have a field of this name, and one of them has always the same in it.</summary>
        public static string OfFieldOfOneName(Quoted one) => ByNobody.Quote(one);

        public static string OfFieldOfOneNameBack(Quoted one, int which) => ByNobody.QuoteBack(one, which);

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

        public static string OfRelay(Relay relay) => relay.Second;

        public static string OfRelayByName(Relay relay) => relay.Third;

        /// <summary>The caller decides what the delegate does, but not what the object does that it gives.</summary>
        public static string OfSealedGiven(Func<Ticket> give) => string.Concat(give(), "!");

        /// <summary>An echo says what somebody else says, and that is theirs.</summary>
        public static string OfEchoSaid(Echo one, int times) => ByNobody.Said(one, times);

        /// <summary>The object is of a class that is known, but what is in it is theirs.</summary>
        public static string OfSealedExtra(Ticket ticket) => string.Concat(ticket.Extra, "!");

        /// <summary>.NET fills the hole, and it asks the object for its text.</summary>
        public static string OfHole(object given) => $"{given}!";

        /// <summary>One of a sealed class has gone another way before.</summary>
        public static string OfHoleOfOthers(object given) => given is Ticket ticket ? ticket.Itself() : $"{given}!";

        public static string OfFormat(object given) => string.Format(CultureInfo.InvariantCulture, "{0}!", given);

        public static string OfProvider(IFormatProvider provider, object given) => string.Format(provider, "{0}!", given);

        /// <summary>Both of these only have what .NET writes numbers with.</summary>
        public static string OfOneOfTwoProviders(bool isFirst, object given) => string.Format(isFirst ? CultureInfo.InvariantCulture : NumberFormatInfo.InvariantInfo, "{0}!", given);

        /// <summary>The message of the exception has the texts of both.</summary>
        public static void OfMessage<T>(T value, T most) where T : class, IComparable<T> => ArgumentOutOfRangeException.ThrowIfGreaterThan(value, most);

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
    internal static partial class ByCode
    {
        public static string OfWhatItMade(Album album) => album.First;

        /// <summary>The list is made with what is given, by methods that only .NET has.</summary>
        public static string OfCopied(Copied copied) => copied.First;

        public static string OfFilledTable(Notes notes) => notes.OfNumber(1);

        /// <summary>Only .NET has classes behind this one. Nobody here asks for all of them.</summary>
        public static int OfIterators(IEnumerable<int> all) => all.ToList().Count;

        /// <summary>.NET asks the object for its text, and the model does not ask for its class there.</summary>
        public static string OfHole(bool isFirst, string name) => $"{(isFirst ? new Named(name) : new Triangles(1))}!";

        /// <summary>The object is theirs, and what the provider does is known here.</summary>
        public static string OfProvider(object given) => string.Format(new Provider(), "{0}!", given);

        /// <summary>Nobody else can have a class behind this type.</summary>
        public static string OfSealedInHole(object given) => Filled((Ticket)given);

        /// <summary>The same where another method has the object as one of any class, puts it somewhere or gives it back.</summary>
        public static string OfSealedFromField(object given) => $"{new Packed((Ticket)given).What}!";

        public static string OfSealedFromArray(object given)
        {
            object[] all = [(Ticket)given];
            return Filled(all[0]);
        }

        private static string Filled(object given) => $"{given}!";
    }

    /// <summary>No way leads to the call.</summary>
    internal static partial class ByNobody
    {
        public static bool OfComparer(Reader reader) => reader.AreOne("a", "A");

        /// <summary>.NET keeps the numbers of all such objects in a table of its own. It has made the table itself, and with no comparer.</summary>
        public static int OfThisThread(int number)
        {
            using var own = new ThreadLocal<int>(() => number + 1);
            own.Value += 3;
            return own.Value;
        }

        public static string OfNumber(int number) => string.Concat((object)number, "!");

        /// <summary>Only the object itself fills them, and nobody else has them.</summary>
        public static string OfFilledList(Notes notes) => notes.First;

        public static string OfFilledQueue(Notes notes) => notes.Next;

        public static string OfSealed(Ticket ticket) => string.Concat(ticket, "!");

        public static string OfSealedItself(Ticket ticket) => ticket.Itself();

        /// <summary>What is spoken is no echo, for which the other method asks as well, and which would say what somebody else says.</summary>
        public static string OfSealedSaid(Spoken one, int times) => Said(one, times);

        public static string OfFixedQuote(Fixed one) => Quote(one);

        public static string OfFixedQuoteBack(Fixed one, int which) => QuoteBack(one, which);

        /// <summary>A cast gives the object itself, so that what is read from the one field and from the other is one value.</summary>
        internal static string QuoteBack(object one, int which) => which == 1 ? ((Quoted)one).Of.Say() : which == 2 ? ((Fixed)one).Of.Say() : which == 3 ? ((Quoted)one).Of.Say() + "!" : "";

        internal static string Quote(object one) => one is Fixed fixedOne ? fixedOne.Of.Say() : one is Quoted quoted ? quoted.Of.Say() : "";

        internal static string Said(ISay one, int times)
        {
            string all = "";
            for (int i = 0; i < times; i++) all += one.Say();
            return all;
        }

        /// <summary>A <c>uint[]</c> can stand there as well, and it does the same.</summary>
        public static int OfArray(int[] all) => Total(all);

        /// <summary>A list of a class that a caller has written can have a <c>Count</c> of its own, but it is no figure.</summary>
        public static int OfOtherClass(List<int> all) => SidesOf(all);

        public static int OfArrayAsObject(int[] all) => SidesOf(all);

        internal static int Total(IEnumerable<int> all)
        {
            int sum = 0;
            foreach (int one in all) sum += one;
            return sum;
        }

        internal static int SidesOf(object one) => one is Figure figure ? figure.Sides() : 0;

        public static string OfTexts(List<string> texts) => string.Concat((object)texts[0], "!");

        public static string OfTextsInArray(string[] texts) => string.Concat((object)texts[0], "!");

        public static string OfSealedInField(Seat seat) => string.Concat(seat.Ticket, "!");

        public static string OfSealedInStruct((int, Ticket) pair) => string.Concat(pair.Item2, "!");

        public static string OfSealedByPlace(ref Ticket ticket) => string.Concat(ticket, "!");

        public static string OfRelayed(Holder holder) => holder.Second;

        public static string OfRelayedByName(Holder holder) => holder.Third;

        public static string OfHeldPair(Holder holder) => holder.OfPair;

        /// <summary>The object in which the next one is looked for is the one that was found before.</summary>
        public static string OfBranch(Branch branch) => branch.Last;

        /// <summary>Anybody can give a table of their own to the same method of .NET, but not here.</summary>
        public static string OfHeldTable(Holder holder) => holder.OfTable;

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

        /// <summary>The code knows the class from the cast on.</summary>
        public static string OfSealedResult(object given) => $"{AsTicket(given)}!";

        private static object AsTicket(object given) => (Ticket)given;

        public static int OfOwnDelegate() => Twice(static () => 3);

        public static string OfNetworkName(string name) => new IdnMapping().GetAscii(name);

        public static string OfReadableName(string name) => new IdnMapping().GetUnicode(name);

        public static string OfTwoParts(string text) => text.Normalize(NormalizationForm.FormD);

        public static int OfLanguage(string text) => CultureInfo.InvariantCulture.CompareInfo.GetHashCode(text, CompareOptions.IgnoreCase);

        public static string OfParent(string name) => new CultureInfo(name).Parent.Name;

        public static int OfManySigns(string text) => text.LastIndexOfAny(['a', 'b', 'c', 'd', 'e', 'f', 'g']);

        public static int OfDebugger(string text)
        {
            Debugger.Log(1, "a", text);
            return text.Length;
        }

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
