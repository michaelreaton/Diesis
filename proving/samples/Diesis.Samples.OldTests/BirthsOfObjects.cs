// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Linq.Expressions;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading.Tasks;

namespace Diesis.Samples.OldTests;

/// <summary>
/// Old tests that call a method of an object. Where one comes from decides what runs. Each can be run, and what has a name with <c>Before</c> is what another test, or a framework, has done by then.
/// </summary>
public static class BirthsOfObjects
{
    private static int Gift() => new Births.Gift().Cost();

    // ---- objects that others have put somewhere ------------------------------------------------

    /// <summary>What the tests of this class share. Any of them can have run before.</summary>
    private static class Shared
    {
        private static Births.IItem s_item = new Births.Gift();

        public static Births.IItem Item => s_item;

        public static void Keep(Births.IItem item) => s_item = item;
    }

    public static void BeforeOfASharedSetter() => Shared.Keep(new Births.Price());

    /// <summary>The test itself keeps only a gift. But another one calls the same helper.</summary>
    public static int OfASharedSetter()
    {
        int cost = Shared.Item.Cost();
        Shared.Keep(new Births.Gift());
        return cost;
    }

    private static class SharedByAll
    {
        public static Births.IItem Item = new Births.Gift();
    }

    public static void BeforeOfAFieldSetElsewhere() => SharedByAll.Item = new Births.Price();

    /// <summary>Nobody outside of this class can write to the field. So the classes of all that is written to it are known.</summary>
    public static int OfAFieldSetElsewhere() => SharedByAll.Item.Cost();

    private sealed class RareToo : Births.Many, Births.IRare;

    private sealed class Adapter : Births.IRare
    {
        public int Count() => Births.Special();
    }

    public static void BeforeOfAClassOfTheTest() => Births.Keep(new RareToo());

    /// <summary>The project gives back what the test has put there before. The class stands in the test, and the method in the project.</summary>
    public static int OfAClassOfTheTest() => Births.Kept().Count() + new Births.Found().Count();

    public static void BeforeOfAnAdapter() => Births.Keep(new Adapter());

    public static int OfAnAdapter() => Births.Kept().Count() + new Births.Found().Count();

    private static class Outside
    {
        public static readonly WeakReference<Births.IItem> Item = new(new Births.Gift());
    }

    public static void BeforeOfAMethodOfNet() => Outside.Item.SetTarget(Births.Last = new Births.Price());

    /// <summary>.NET writes to a variable of the test.</summary>
    public static int OfAMethodOfNet() => Outside.Item.TryGetTarget(out Births.IItem? item) ? item.Cost() + Gift() : 0;

    private sealed class Shelf : List<Births.IItem>;

    public static int OfAListOfItsOwnClass()
    {
        var shelf = new Shelf { new Births.Gift() };
        Births.Load(shelf);
        return shelf[0].Cost();
    }

    public static int OfAnArrayForATypeParameter()
    {
        Births.IItem[] items = [new Births.Gift()];
        Pass(items);
        return items[0].Cost();

        static void Pass<T>(T list) => Births.Fill(list);
    }

    public static int OfAListGivenAsSomethingToRead()
    {
        var items = new List<Births.IItem> { new Births.Gift() };
        Births.Reset(items);
        return items[0].Cost();
    }

    // ---- objects whose class can be one below ---------------------------------------------------

    public static int OfAListOfItself() => new Births.Node()[0].Size();

    public static int OfAListOfItselfForAnotherType() => Births.Root()[0].Size();

    private sealed class Cases<T>(T item) where T : Births.Price
    {
        public string Text() => item.ToString();
    }

    public static string OfATypeParameter() => new Cases<Births.Price>(new Births.Price()).Text();

    /// <summary>A test for every price. Who runs it says for which one, and nothing here names a class of the project.</summary>
    internal static string OfAConstraint<T>(T item) where T : Births.Price => item.ToString();

    public static int OfAnExpression()
    {
        Expression<Func<Births.Price, int>> cost = static price => price.Cost();
        return cost.Compile()(new Births.Sale());
    }

    public static bool OfWhatAPairAsks() => (new Births.Amount(1), 2).Equals((new Births.Amount(1), 2)) && (new Births.Amount(1), 2).CompareTo((new Births.Amount(3), 2)) < 0;

    public static bool OfWhatAListAsks() => new List<Births.Amount> { new(1), new(2) }.Contains(new Births.Amount(2));

    public static bool OfWhatASequenceAsks() => new List<Births.Amount> { new(1) }.SequenceEqual([new Births.Amount(1)]);

    public static int OfAnInterfaceTwice() => First(new Births.Repeated()) + new Births.Gift().Cost();

    private static int First(Births.IPair<int, string> pair) => pair.Pair();

    internal static int OfAnyPair(Births.IPair<int, string> pair) => pair.Pair();

    private static class Readers
    {
        private static Births.IReads<string> s_reader = new Births.ReadsWords();

        public static Births.IReads<string> Reader => s_reader;

        public static void Keep(Births.IReads<string> reader) => s_reader = reader;
    }

    public static void BeforeOfAReaderOfEverything() => Readers.Keep(new Births.ReadsAll());

    /// <summary>A reader of everything is also one of words.</summary>
    public static int OfAReaderOfEverything()
    {
        int length = Readers.Reader.Read("word");
        Readers.Keep(new Births.ReadsWords());
        return length;
    }

    /// <summary>Each call is for another type than the one before.</summary>
    public static int OfRowsWithoutAnEnd() => Growing(new Births.Row<int>(), 3);

    private static int Growing<T>(Births.Row<T> row, int count) => count == 0 ? row.Count() : Growing(row.Rows(), count - 1);

    // ---- code that runs when somebody goes on -----------------------------------------------------

    public static int OfAnIterator()
    {
        int sum = 0;
        foreach (int number in new Births.Stock().Read()) sum += number;
        return sum;
    }

    public static int OfAnyNumbers()
    {
        int sum = 0;
        foreach (int number in new Births.Stock().Numbers.Where(static n => n > 0)) sum += number;
        return sum;
    }

    public static int OfALocalIterator()
    {
        using IEnumerator<int> numbers = Births.Stock.Inside().GetEnumerator();
        return numbers.MoveNext() ? numbers.Current : 0;
    }

    public static int OfAnAsyncIterator()
    {
        return Sum().GetAwaiter().GetResult();

        static async Task<int> Sum()
        {
            int sum = 0;
            await foreach (int number in Births.Stock.Later) sum += number;
            return sum;
        }
    }

    // ---- and where the code shows the class --------------------------------------------------------

    public static int OfWhatTheProjectMakes() => Births.Best().Cost();

    internal sealed class Fixture
    {
        public readonly Births.IItem Item = Births.Best();
    }

    /// <summary>What a test framework calls the interface from which it takes the class of what it hands to the constructor.</summary>
    internal interface IClassFixture<T> where T : class;

    internal sealed class WithAFixture(Fixture fixture) : IClassFixture<Fixture>
    {
        public int Cost() => fixture.Item.Cost();
    }

    public static int OfAReadonlyField() => new Fixture().Item.Cost();

    private sealed class Builder
    {
        private Births.IItem _item = new Births.Gift();

        public Builder With(Births.IItem item)
        {
            _item = item;
            return this;
        }

        public Births.IItem Build() => _item;
    }

    /// <summary>Nobody else can name the builder. So all calls of it are seen, and each gives it a gift.</summary>
    public static int OfABuilder() => new Builder().With(new Births.Gift()).Build().Cost();

    public static int OfAnArrayOfItsOwn()
    {
        Births.IItem[] items = [new Births.Gift(), new Births.Sale()];
        int sum = 0;
        foreach (Births.IItem item in items) sum += item.Cost();
        return sum;
    }

    /// <summary>LINQ hands on what it gets. It does not say so, and a class that is not sealed can be another one below.</summary>
    public static int OfACastOfAll() => new Births.Gift[] { new() }.Cast<Births.IItem>().Sum(static item => item.Cost());

    public static int OfALambda()
    {
        Births.IItem item = Births.Best();
        return Call(() => item.Cost());
    }

    public static int AcrossAnAwait()
    {
        return Cost().GetAwaiter().GetResult();

        static async Task<int> Cost()
        {
            Births.IItem item = Births.Best();
            await Task.Yield();
            return item.Cost();
        }
    }

    public static int OfAnOwnIterator()
    {
        int sum = 0;
        foreach (Births.IItem item in Two()) sum += item.Cost();
        return sum;

        static IEnumerable<Births.IItem> Two()
        {
            yield return new Births.Gift();
            yield return new Births.Price();
        }
    }

    // ---- delegates ----------------------------------------------------------------------------------

    private static int Call(Func<int> cost) => cost();

    private static class Actions
    {
        private static Func<int> s_cost = Gift;

        public static Func<int> Cost => s_cost;

        public static void Keep(Func<int> cost) => s_cost = cost;
    }

    public static void BeforeOfAKeptDelegate() => Actions.Keep(static () => new Births.Price().Cost());

    /// <summary>Another test can have put the lambda there. This one does not name what it runs.</summary>
    public static int OfAKeptDelegate()
    {
        int cost = Actions.Cost();
        Actions.Keep(Gift);
        return cost;
    }

    private static class OfUnknown
    {
        private static Func<int> s_cost = Gift;

        public static Func<int> Cost => s_cost;

        public static void Keep(Func<int> cost) => s_cost = cost;
    }

    public static void BeforeOfADelegateOfAnUnknownObject()
    {
        Births.Last = new Births.Price();
        OfUnknown.Keep(Births.Last.Cost);
    }

    /// <summary>The code that makes the delegate does not say of which object it is, and this test does not see that code.</summary>
    public static int OfADelegateOfAnUnknownObject()
    {
        int cost = OfUnknown.Cost();
        OfUnknown.Keep(Gift);
        return cost;
    }

    public static int OfADelegateOfTheProject() => Births.Rule()();

    public static int OfAMethodAsADelegate()
    {
        Births.IItem item = Births.Best();
        return Call(item.Cost);
    }

    /// <summary>The lambda has the parameter of the method around it.</summary>
    public static int OfACapturedParameter() => CostOf(new Births.Gift()) + CostOf(new Births.Price());

    private static int CostOf(Births.IItem item) => Call(() => item.Cost());

    // ---- calls that say in another way what they call ------------------------------------------------

    private static T Made<T>() where T : Births.IItem, new() => new();

    public static int OfAnObjectForATypeParameter() => Made<Births.Price>().Cost();

    [UnsafeAccessor(UnsafeAccessorKind.Constructor)]
    private static extern Births.Safe NewSafe(int content);

    [UnsafeAccessor(UnsafeAccessorKind.Method, Name = "Open")]
    private static extern int OpenIt(Births.Safe safe, int more);

    /// <summary>Both are private in the project.</summary>
    public static int OfAnAccessor() => OpenIt(NewSafe(1), 2);

    public static object? OfAMethodWithMoreParameters() => Births.Reader().ConvertFrom("word");

    public static object? ByReflection() => typeof(Births.Price).GetMethod("Cost")!.Invoke(new Births.Price(), null);

    public static object? AFieldByReflection() => typeof(Births).GetField("Last")!.GetValue(null);

    public static object? ByADynamicCall()
    {
        dynamic price = new Births.Price();
        return price.Cost();
    }

    // ---- methods that somebody calls whom the code does not show ---------------------------------------

    private const BindingFlags Hidden = BindingFlags.NonPublic | BindingFlags.Static | BindingFlags.Instance;

    private static class FoundByName
    {
        private static Births.IItem s_item = new Births.Gift();

        public static Births.IItem Item => s_item;

        private static void PutThere(Births.IItem item) => s_item = item;

        public static void PutAGift() => PutThere(new Births.Gift());
    }

    public static void BeforeOfAMethodFoundByName() => typeof(FoundByName).GetMethod("PutThere", Hidden)!.Invoke(null, [new Births.Price()]);

    public static int OfAMethodFoundByName()
    {
        int cost = FoundByName.Item.Cost();
        FoundByName.PutAGift();
        return cost;
    }

    [AttributeUsage(AttributeTargets.Class | AttributeTargets.Method)]
    private sealed class FillsAttribute(string method) : Attribute
    {
        public string Method => method;
    }

    [Fills(nameof(FillIt))]
    private static class FoundByAnAttribute
    {
        private static Births.IItem s_item = new Births.Gift();

        public static Births.IItem Item => s_item;

        private static void FillIt(Births.IItem item) => s_item = item;

        public static void FillWithAGift() => FillIt(new Births.Gift());
    }

    public static void BeforeOfAMethodFoundByAnAttribute()
        => typeof(FoundByAnAttribute).GetMethod(typeof(FoundByAnAttribute).GetCustomAttribute<FillsAttribute>()!.Method, Hidden)!.Invoke(null, [new Births.Price()]);

    public static int OfAMethodFoundByAnAttribute()
    {
        int cost = FoundByAnAttribute.Item.Cost();
        FoundByAnAttribute.FillWithAGift();
        return cost;
    }

    private static class WithAnAttribute
    {
        private static Births.IItem s_item = new Births.Gift();

        public static Births.IItem Item => s_item;

        [Fills("")]
        public static void TakeIt(Births.IItem item) => s_item = item;
    }

    /// <summary>A test framework finds its tests in this way, and nobody names them.</summary>
    public static void BeforeOfAMethodWithAnAttribute()
        => typeof(WithAnAttribute).GetMethods().Single(static m => m.IsDefined(typeof(FillsAttribute))).Invoke(null, [new Births.Price()]);

    public static int OfAMethodWithAnAttribute()
    {
        int cost = WithAnAttribute.Item.Cost();
        WithAnAttribute.TakeIt(new Births.Gift());
        return cost;
    }

    /// <summary>The framework makes an object of a class with tests, and can hand it what it likes.</summary>
    internal abstract class Asks(Births.IItem item)
    {
        protected Births.IItem Item => item;

        [Fills("")]
        public int Ask() => item.Cost();
    }

    internal sealed class AsksOne(Births.IItem item) : Asks(item)
    {
        public int AskTwice() => Item.Cost() + Item.Cost();
    }

    public static int AsksAGift() => new AsksOne(new Births.Gift()).AskTwice();

    private interface ITakes
    {
        void Take(Births.IItem item);
    }

    private sealed class Takes : ITakes
    {
        private Births.IItem _item = new Births.Gift();

        public static readonly Takes One = new();

        public int Cost() => _item.Cost();

        public void Take(Births.IItem item) => _item = item;
    }

    public static void BeforeOfAMethodOfAnInterface()
    {
        ITakes one = Takes.One;
        one.Take(new Births.Price());
    }

    public static int OfAMethodOfAnInterface()
    {
        int cost = Takes.One.Cost();
        Takes.One.Take(new Births.Gift());
        return cost;
    }

    private sealed class Closed
    {
        private static Births.IItem s_item = new Births.Gift();

        public static Births.IItem Item => s_item;

        private static void PushIt(Births.IItem item) => s_item = item;

        public static void PushAGift() => PushIt(new Births.Gift());
    }

    [UnsafeAccessor(UnsafeAccessorKind.StaticMethod, Name = "PushIt")]
    private static extern void Push(Closed? closed, Births.IItem item);

    public static void BeforeOfAMethodThatAnAccessorReaches() => Push(null, new Births.Price());

    public static int OfAMethodThatAnAccessorReaches()
    {
        int cost = Closed.Item.Cost();
        Closed.PushAGift();
        return cost;
    }

    private static class NamedByADelegate
    {
        private static Births.IItem s_item = new Births.Gift();

        public static Births.IItem Item => s_item;

        public static void KeepIt(Births.IItem item) => s_item = item;
    }

    public static void BeforeOfAMethodNamedByADelegate()
    {
        Action<Births.IItem> keep = NamedByADelegate.KeepIt;
        keep(new Births.Price());
    }

    public static int OfAMethodNamedByADelegate()
    {
        int cost = NamedByADelegate.Item.Cost();
        NamedByADelegate.KeepIt(new Births.Gift());
        return cost;
    }

    /// <summary>A container, or a serializer, makes the object and chooses what it gives to the constructor.</summary>
    private sealed class Handed(Births.IItem item)
    {
        private static Handed s_last = new(new Births.Gift());

        public static Handed Last => s_last;

        public static void Keep(Handed handed) => s_last = handed;

        public int Cost() => item.Cost();
    }

    public static void BeforeOfATypeHandedOut() => Handed.Keep((Handed)Activator.CreateInstance(typeof(Handed), new Births.Price())!);

    public static int OfATypeHandedOut() => Handed.Last.Cost();

    private sealed class Filled
    {
        private Births.IItem? _item;

        private Births.IItem Item => _item ??= new Births.Price();

        public void Put(Births.IItem item) => _item = item;

        public int Cost() => _item!.Cost();

        public static readonly Filled One = new();
    }

    /// <summary>Whoever prints an object asks for all its properties.</summary>
    public static void BeforeOfAPropertyThatNobodyNames()
    {
        foreach (PropertyInfo property in typeof(Filled).GetProperties(Hidden)) property.GetValue(Filled.One);
    }

    public static int OfAPropertyThatNobodyNames()
    {
        int cost = Filled.One.Cost();
        Filled.One.Put(new Births.Gift());
        return cost;
    }

    /// <summary>There are half a million ways to put the arguments together. Nobody reads the method for each.</summary>
    private static int Mixed(int times, Births.IItem a, Births.IItem b, Births.IItem c, Births.IItem d, Births.IItem e, Births.IItem f, Births.IItem g, Births.IItem h, Births.IItem i, Births.IItem j, Births.IItem k, Births.IItem l)
        => times == 0 ? l.Cost() : Mixed(times - 1, new Births.Gift(), a, b, c, d, e, f, g, h, i, j, k) + Mixed(times - 1, new Births.Price(), a, b, c, d, e, f, g, h, i, j, k) + Mixed(times - 1, new Births.Sale(), a, b, c, d, e, f, g, h, i, j, k);

    public static int OfVeryManyWays()
    {
        var gift = new Births.Gift();
        return Mixed(1, gift, gift, gift, gift, gift, gift, gift, gift, gift, gift, gift, gift);
    }

    /// <summary>Two methods that call each other. Nobody asks with what.</summary>
    private static class InACircle
    {
        private static Births.IItem s_item = new Births.Gift();

        public static Births.IItem Item => s_item;

        public static void Even(int count, Births.IItem item)
        {
            if (count == 0) s_item = item;
            else Odd(count - 1, item);
        }

        private static void Odd(int count, Births.IItem item)
        {
            if (count > 0) Even(count - 1, item);
        }
    }

    public static void BeforeOfACircle() => InACircle.Even(2, new Births.Price());

    public static int OfACircle()
    {
        int cost = InACircle.Item.Cost();
        InACircle.Even(0, new Births.Gift());
        return cost;
    }

    // ---- and where nobody can tell ------------------------------------------------------------------

    public static int OfAnUncheckedCast()
    {
        object item = new Births.Sale();
        return Unsafe.As<Births.Price>(item).Cost();
    }

    [StructLayout(LayoutKind.Explicit)]
    private struct Both
    {
        [FieldOffset(0)]
        public object Any;

        [FieldOffset(0)]
        public Births.Price Price;
    }

    public static int OfTwoFieldsInOnePlace()
    {
        Both both = default;
        both.Any = new Births.Sale();
        return both.Price!.Cost();
    }

    // ---- the class of the test ----------------------------------------------------------------------

    /// <summary>The object of the test is of the class below. What another class has in place of the method does not run.</summary>
    internal abstract class Suite : IDisposable
    {
        public int Sum { get; private set; }

        public void Dispose()
        {
            Sum += Close();
            GC.SuppressFinalize(this);
        }

        protected virtual int Close() => 0;

        public void Test() => Sum += new Births.Gift().Cost();
    }

    internal sealed class OfPrices : Suite
    {
        protected override int Close() => new Births.Price().Cost();
    }

    internal sealed class OfSpecials : Suite
    {
        protected override int Close() => Births.Special();
    }
}
