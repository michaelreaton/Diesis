// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.ComponentModel;
using System.Globalization;
using System.Linq;
using System.Linq.Expressions;
using System.Numerics;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text.Json.Nodes;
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

    /// <summary>The test itself keeps only a gift. But another one can call the same helper with anything.</summary>
    public static int OfASharedSetter()
    {
        int cost = Shared.Item.Cost();
        Shared.Keep(new Births.Gift());
        return cost;
    }

    private static class SharedByAll
    {
        private static Births.IItem s_item = new Births.Gift();

        public static Births.IItem Item => s_item;

        public static void PutAPrice() => s_item = new Births.Price();
    }

    public static void BeforeOfAFieldSetElsewhere() => SharedByAll.PutAPrice();

    /// <summary>The code of the class has all that is ever in its field.</summary>
    public static int OfAFieldSetElsewhere() => SharedByAll.Item.Cost();

    private static class OpenToAll
    {
        public static Births.IItem Item = Births.Best();
    }

    /// <summary>No code here puts anything else there. But whoever gets an object can look through its public fields, and write to them.</summary>
    public static int OfAPublicField() => OpenToAll.Item.Cost();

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

    private static class InJson
    {
        public static JsonValue Item { get; set; } = JsonValue.Create<Births.IItem>(new Births.Gift())!;
    }

    public static void BeforeOfAGenericMethodOfNet() => InJson.Item = JsonValue.Create<Births.IItem>(new Births.Price())!;

    /// <summary>The call says of which type the object has to be, and .NET has one of a class that nothing here names.</summary>
    public static int OfAGenericMethodOfNet() => InJson.Item.TryGetValue(out Births.IItem? item) ? item.Cost() + Gift() : 0;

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

    public static string? OfAPlaceForAnything()
    {
        object item = new Births.Price();
        ref object same = ref item;
        return Same(ref same).ToString();
    }

    private static ref object Same(ref object item) => ref item;

    public static string? OfAPlaceBehindAReference()
    {
        object item = "";
        Same(ref item) = new Births.Price();
        return item.ToString();
    }

    public static string? OfAFieldOfNet()
    {
        (object? Item, int Count) pair = default;
        pair.Item = new Births.Price();
        return pair.Item.ToString();
    }

    public static string? OfATable()
    {
        object[,] table = { { new Births.Price() } };
        return table[0, 0].ToString();
    }

    public static string? OfAnArgumentForAnything() => TextOf(new Births.Price());

    private static string? TextOf(object item) => item.ToString();

    public static int OfAStructWithNothingOfItsOwn() => new Births.Ticket(new Births.Amount(1)).GetHashCode();

    public static int OfAnArrayOfEmptyStructs() => Array.IndexOf((Array)new Births.Amount[1], "one");

    public static int OfAStructThatNetMakes() => Enumerable.Empty<Births.Amount>().DefaultIfEmpty().Distinct().Count();

    public static int OfWhatATypeArgumentMustHave() => Enumerable.InfiniteSequence(new Births.Step(1), new Births.Step(2)).ElementAt(1).Size;

    public static bool OfWhatAnInterfaceOfNetGives()
    {
        using IEnumerator<int> days = ((IEnumerable<int>)new Births.Week()).GetEnumerator();
        return days.MoveNext();
    }

    public static int OfAClassBelowOneOfNet() => Births.Chance().GetItems(s_sides, 1).Length;

    private static readonly int[] s_sides = [1, 2];

    public static int OfMemoryOfTheProject() => Births.Part().ToArray().Length;

    internal static string OfWhatTheProjectWritesForNet() => $"{new Births.Anything()}";

    public static string OfAnExceptionInAnother()
    {
        try
        {
            Births.Lose();
            return "";
        }
        catch (ArgumentException lost)
        {
            return $"{lost}";
        }
    }

    internal static T OfAStaticMethod<T>(T item) where T : IAdditionOperators<T, T, T> => item + item;

    internal static void OfAnObjectWithAnEnd() => _ = new Births.Held();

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

    private static class Signs
    {
        private static readonly Births.Sign s_plus = new Births.Plus(1);

        public static bool IsOne() => s_plus == new Births.Plus(1);
    }

    /// <summary>The project asks the object from a field of the test.</summary>
    public static bool OfWhatARecordAsks() => Signs.IsOne();

    public static bool OfWhatAListAsks() => new List<Births.Amount> { new(1), new(2) }.Contains(new Births.Amount(2));

    public static bool OfWhatASequenceAsks() => new List<Births.Amount> { new(1) }.SequenceEqual([new Births.Amount(1)]);

    public static int OfAnInterfaceTwice() => First(new Births.Repeated()) + new Births.Gift().Cost();

    private static int First(Births.IPair<int, string> pair) => pair.Pair();

    internal static int OfAnyPair(Births.IPair<int, string> pair) => pair.Pair();

    private static class Readers
    {
        private static Births.IReads<string> s_reader = new Births.ReadsWords();

        public static Births.IReads<string> Reader => s_reader;

        public static void ReadEverything() => s_reader = new Births.ReadsAll();
    }

    public static void BeforeOfAReaderOfEverything() => Readers.ReadEverything();

    /// <summary>A reader of everything is also one of words.</summary>
    public static int OfAReaderOfEverything() => Readers.Reader.Read("word");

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

    /// <summary>The builder writes to its field what it is given. Nobody looks who calls it, and with what.</summary>
    public static int OfABuilder() => new Builder().With(new Births.Gift()).Build().Cost();

    private static Births.IItem Even(int times) => times == 0 ? new Births.Gift() : Odd(times - 1);

    private static Births.IItem Odd(int times) => times == 0 ? new Births.Sale() : Even(times - 1);

    /// <summary>To say what the one gives, one has to know what the other gives.</summary>
    public static int OfTwoThatCallEachOther() => Even(2).Cost();

    /// <summary>No method runs of no object. But nothing at all is also what is known where the code was not understood.</summary>
    public static int OfNoObject()
    {
        Births.IItem? none = null;
        return none!.Cost();
    }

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

        public static void AskForAPrice() => s_cost = static () => new Births.Price().Cost();
    }

    public static void BeforeOfAKeptDelegate() => Actions.AskForAPrice();

    /// <summary>Another test can have put the lambda there. This one does not name what it runs.</summary>
    public static int OfAKeptDelegate() => Actions.Cost();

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

    private static class OfTheLast
    {
        private static Func<int> s_cost = Gift;

        public static Func<int> Cost => s_cost;

        public static void Take() => s_cost = Births.Last!.Cost;
    }

    public static void BeforeOfADelegateMadeElsewhere()
    {
        Births.Last = new Births.Price();
        OfTheLast.Take();
    }

    /// <summary>Another test makes the delegate, of an object that nobody knows.</summary>
    public static int OfADelegateMadeElsewhere() => OfTheLast.Cost();

    public static int OfADelegateOfTheProject() => Births.Rule()();

    /// <summary>The project makes the delegate, and its code does not say of which object.</summary>
    public static int OfADelegateOfTheProjectForAnObject() => Births.RuleOf(new List<Births.IItem> { new Births.Gift() }[0])();

    /// <summary>The project gives back the delegate that it gets, and its code says so.</summary>
    public static int OfADelegateThroughTheProject() => Births.Same<Func<int>>(Gift)();

    public static int OfAMethodAsADelegate()
    {
        Births.IItem item = Births.Best();
        return Call(item.Cost);
    }

    /// <summary>The lambda has the parameter of the method around it, which others can call.</summary>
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

    [UnsafeAccessor(UnsafeAccessorKind.StaticMethod, Name = "Hidden")]
    private static extern object HiddenIn(Births.Safe? safe);

    public static string? OfWhatAnAccessorGives() => HiddenIn(null).ToString();

    public static object? OfAMethodWithMoreParameters() => Births.Reader().ConvertFrom("word");

    public static object? ByReflection() => typeof(Births.Price).GetMethod("Cost")!.Invoke(new Births.Price(), null);

    public static object? ByADynamicCall()
    {
        dynamic price = new Births.Price();
        return price.Cost();
    }

    // ---- code that runs without a call that names it --------------------------------------------------

    /// <summary>The code that makes the second delegate names the method <c>Invoke</c>, and not what the first one runs.</summary>
    public static int OfADelegateOfADelegate()
    {
        Func<int> rule = Births.Rule();
        return new Func<int>(rule)();
    }

    public static int OfTheInvokeOfADelegate()
    {
        Func<int> rule = Births.Rule().Invoke;
        return rule();
    }

    public static int OfAnArrayOfDelegates()
    {
        Func<int>[] rules = [Births.Rule()];
        return rules[0]();
    }

    /// <summary>The project gets its own delegate back, and no theorem about the method there says what that one runs.</summary>
    public static int OfADelegateForTheProject() => Births.Ask(Births.Rule());

    public static void OfAnActionForNet() => Parallel.Invoke(Births.Bell());

    private static class KeptFor<T> where T : Births.IItem, new()
    {
        private static Func<int>? s_cost;

        public static void Keep() => s_cost = static () => new T().Cost();

        public static int Cost() => s_cost!();
    }

    public static void BeforeOfALambdaForEachType() => KeptFor<Births.Price>.Keep();

    /// <summary>The lambda is the same one in the code, and another one for each type.</summary>
    public static int OfALambdaForEachType()
    {
        KeptFor<Births.Gift>.Keep();
        return KeptFor<Births.Price>.Cost();
    }

    /// <summary>The lambda needs the gift. So the object that has the gift keeps the delegate from one round to the next.</summary>
    public static int OfALambdaInALoop()
    {
        var gift = new Births.Gift();
        int cost = 0;
        for (int i = 0; i < 3; i++) cost += Enumerable.Range(0, 3).Sum(_ => gift.Cost());
        return cost;
    }

    /// <summary>Each lambda is kept where its variables are: in this round, or outside the loops.</summary>
    public static int OfLambdasInTwoLoops()
    {
        var gift = new Births.Gift();
        int cost = 0;
        for (int i = 0; i < 2; i++)
        {
            int round = i;
            for (int j = 0; j < 2; j++) cost += Enumerable.Range(0, 3).Sum(n => n > round ? gift.Cost() : 0) + Enumerable.Range(0, 3).Sum(round > 0 ? _ => gift.Cost() : n => n - gift.Cost());
        }
        return cost;
    }

    public static int OfALambdaInALambda()
    {
        var gift = new Births.Gift();
        Func<int, int> sum = n => Enumerable.Range(0, n).Sum(_ => gift.Cost());
        return sum(1) + sum(2);
    }

    public static int OfALambdaInAnAsyncLoop()
    {
        return Sum(new Births.Gift()).GetAwaiter().GetResult();

        static async Task<int> Sum(Births.Gift gift)
        {
            int sum = 0;
            for (int i = 0; i < 3; i++)
            {
                await Task.Yield();
                sum += Enumerable.Range(0, 3).Sum(_ => gift.Cost());
            }
            return sum;
        }
    }

    public static int OfALambdaInAGenericLoop()
    {
        return Count(new Births.Gift()) + Count("one");

        static int Count<T>(T one)
        {
            int count = 0;
            for (int i = 0; i < 3; i++) count += Enumerable.Repeat(one, 2).Count(other => ReferenceEquals(other, one) && one is Births.Gift gift && gift.Cost() == 0);
            return count;
        }
    }

    internal static object OfAnyNew<T>() where T : new() => new T()!;

    internal static object OfANewObjectOfNet() => OfAnyNew<Container>();

    internal static void OfADelegateForLater() => Births.Rule().BeginInvoke(null, null);

    /// <summary>The project writes to a variable of the test.</summary>
    public static int OfASwappedVariable()
    {
        Births.IItem item = Births.Best();
        Func<int> cost = () => item.Cost();
        Births.Swap(cost);
        return cost();
    }

    private static class Secret
    {
        private static Births.IItem s_item = new Births.Gift();

        public static Births.IItem Item => s_item;

        public static void Reset() => s_item = new Births.Gift();
    }

    public static void BeforeOfAFieldSetByReflection() => typeof(Secret).GetField("s_item", BindingFlags.NonPublic | BindingFlags.Static)!.SetValue(null, new Births.Price());

    /// <summary>All the code that names the field puts a gift into it.</summary>
    public static int OfAFieldSetByReflection()
    {
        int cost = Secret.Item.Cost();
        Secret.Reset();
        return cost;
    }

    public static object? ByAnInterfaceOfReflection()
        => ((IReflect)typeof(Births.Price)).InvokeMember("Cost", BindingFlags.InvokeMethod | BindingFlags.Public | BindingFlags.Instance, null, new Births.Price(), [], null, null, null);

    public static object? ByADescription() => TypeDescriptor.GetProperties(typeof(Births.Sized))["Size"]!.GetValue(new Births.Sized());

    public static object? ByADescriptionOfItsType() => TypeDescriptor.CreateInstance(null, typeof(Births.Sized), null, null);

    public static void ByTheNameOfAnEvent() => typeof(Births).GetEvent("Rung")!.AddEventHandler(null, static () => { });

    public static void ByTheHandleOfAClass() => RuntimeHelpers.RunClassConstructor(typeof(Births.Started).TypeHandle);

    /// <summary>What a class is marked with is made when somebody asks for it.</summary>
    public static int ByTheMarksOfAClass() => typeof(Births.Marked).GetCustomAttributes(false).Length;

    /// <summary>.NET has the method for a text, and that one calls another one of the same name.</summary>
    public static void OfAWriter() => new Births.Letters().Write("hi");

    public static void OfALine() => Births.Line().WriteLine('a');

    public static void OfSomethingToClose() => Births.Open().Dispose();

    public static int OfWhatALambdaGives() => Enumerable.Range(1, 1).SelectMany(static IEnumerable<int> (_) => new Births.Week()).Sum();

    public static int OfAStructWithABeginning()
    {
        Births.Limit limit = default;
        return limit.Most;
    }

    [UnsafeAccessor(UnsafeAccessorKind.Method, Name = "Cost")]
    private static extern int CostOfAny(Births.Price price);

    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "_Major")]
    private static extern ref int MajorOf(Version version);

    internal static int OfAnAccessorToNet() => MajorOf(new Version(1, 2));

    /// <summary>The accessor says the name of the method, and the class of the object says which one runs.</summary>
    public static int OfAnAccessorToAVirtualMethod() => CostOfAny(new Births.Sale());

    /// <summary>The project puts something into a list of .NET that can have anything.</summary>
    public static string OfAListOfAnything()
    {
        var all = new ArrayList();
        Births.Put(all);
        return $"{all[0]}";
    }

    /// <summary>Who runs the test hands over what it wants, also when nothing but this code can call the method.</summary>
    internal class Repeats
    {
        public virtual string Text(object item) => $"{item}";

        public virtual string? TextOfAReference(object item) => Same(ref item).ToString();

        public virtual string? TextOfAPair(KeyValuePair<int, object> pair)
        {
            object item = pair;
            return item.ToString();
        }
    }

    internal sealed class RepeatsOnce : Repeats;

    /// <summary>The framework makes an object of a class with tests, and can hand it what it likes.</summary>
    internal abstract class Asks(Births.IItem item)
    {
        protected Births.IItem Item => item;
    }

    internal sealed class AsksOne(Births.IItem item) : Asks(item)
    {
        public int AskTwice() => Item.Cost() + Item.Cost();
    }

    internal sealed class AsksAPrice(Births.Price price)
    {
        private readonly string _text = price.ToString();

        public int Length() => _text.Length;
    }

    public static int AsksAGift() => new AsksOne(new Births.Gift()).AskTwice();

    private sealed class Filled
    {
        private Births.IItem? _item;

        private Births.IItem Item => _item ??= new Births.Price();

        public void PutAGift() => _item = new Births.Gift();

        public int Cost() => _item!.Cost();

        public static readonly Filled One = new();
    }

    /// <summary>Whoever prints an object asks for all its properties.</summary>
    public static void BeforeOfAPropertyThatNobodyNames()
    {
        foreach (PropertyInfo property in typeof(Filled).GetProperties(BindingFlags.NonPublic | BindingFlags.Instance)) property.GetValue(Filled.One);
    }

    public static int OfAPropertyThatNobodyNames()
    {
        int cost = Filled.One.Cost();
        Filled.One.PutAGift();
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

    // ---- and where nobody can tell ------------------------------------------------------------------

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

    private struct OneGift
    {
        public Births.Gift Item;
    }

    private struct OnePrice
    {
        public Births.Price Item;
    }

    [StructLayout(LayoutKind.Explicit)]
    private struct BothInside
    {
        [FieldOffset(0)]
        public OneGift Gift;

        [FieldOffset(0)]
        public OnePrice Price;
    }

    public static int OfTwoStructsInOnePlace()
    {
        BothInside both = default;
        both.Gift.Item = new Births.Gift();
        both.Price.Item = new Births.Price();
        return both.Gift.Item.Cost();
    }

    /// <summary>The cast says that a gift is a price, and nobody checks it.</summary>
    public static int OfAnUncheckedCast()
    {
        Func<object, Births.Price> cast = Unsafe.As<Births.Price>;
        return cast(new Births.Gift())!.Cost();
    }

    /// <summary>.NET asks an object of this class with things that nobody has here.</summary>
    private sealed class OfOneLength : IEqualityComparer<object>
    {
        public new bool Equals(object? one, object? other) => one == other;

        public int GetHashCode(object one) => one.ToString()!.Length;
    }

    public static int OfAComparerOfTheTest() => new HashSet<object>(new OfOneLength()).Count;

    private abstract class Reader
    {
        public abstract string Read(object one);
    }

    private sealed class Aloud : Reader
    {
        public override string Read(object one) => one.ToString()!;
    }

    public static int OfAVirtualMethodForOthers() => new List<object>().ConvertAll(new Aloud().Read).Count;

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

/// <summary>Each of these reads a place that all tests share.</summary>
internal static class LeftBehind
{
    private sealed class Shelf
    {
        public Births.IItem? Item { get; set; }
    }

    private sealed class Tag
    {
        public readonly Births.Gift Gift = new();
        public int Count;
    }

    private sealed class Bag : List<Births.IItem>;

    private interface INobody
    {
        int Cost();
    }

    private static class Place<T>
    {
        public static T? One { get; set; }
    }

    private static class Changed
    {
        public static readonly Births.Price Price = new();
        public static readonly int Sum = Change(out Price);

        private static int Change(out Births.Price price)
        {
            price = new Births.Sale();
            return 1;
        }
    }

    private static readonly List<Births.IItem> s_items = [];
    private static readonly List<Births.Gift> s_gifts = [];
    private static readonly Births.IItem[] s_array = [new Births.Gift()];
    private static readonly Births.IItem s_best = Births.Best();
    private static readonly Births.Price s_price = new();
    private static readonly Births.Price s_chosen = Environment.ProcessorCount > 0 ? new Births.Price() : new Births.Sale();
    private static readonly object s_gate = new();
    private static readonly object s_anything = Births.Best();
    private static readonly Births.Stock s_stock = new();
    private static readonly Shelf s_shelf = new();
    private static readonly Tag s_tag = new();
    private static readonly Bag s_bag = [];
    private static readonly string[] s_names = ["one"];
    private static readonly Random s_random = new(1);
    private static readonly Dictionary<string, int> s_numbers = new(2) { ["one"] = 1, ["two"] = 2 };
    private static readonly Dictionary<string, int> s_compared = new(StringComparer.Ordinal) { ["one"] = 1 };
    private static readonly ArrayList s_oldList = new();
    private static readonly Lazy<int> s_lazy = new(Births.Special);
    private static readonly Func<int> s_firstRule = Births.Special;
    private static readonly Func<int> s_ownRule = static () => 1;
    private static readonly Func<int> s_ruleOfAPrice = new Births.Price().Cost;
    private static readonly Func<IEnumerable<int>> s_ruleOfAStock = new Births.Stock().Read;
    private static readonly Func<IEnumerable<int>> s_chosenRule = (Environment.ProcessorCount == 0 ? null! : new Births.Stock()).Read;
    private static readonly Func<int> s_givenRule = Births.RuleOf(new Births.Gift());
    private static Dictionary<string, int> s_otherNumbers = [];
    private static List<int> s_list = [];
    private static Queue<int> s_queue = [];
    private static KeyValuePair<string, Births.IItem> s_pair;
    private static Memory<int> s_memory;
    private static Births.Price s_otherPrice = new();
    private static INobody? s_nobody;
    private static CultureInfo? s_culture;
    private static Func<int>? s_rule;
    private static Births.Gift? s_gift;
    private static int s_count;

    private static Births.IItem? Item { get; set; }

    /// <summary>This is the other test.</summary>
    public static void Leave()
    {
        s_pair = new("one", Births.Best());
        s_memory = Births.Part();
        s_otherPrice = new Births.Sale();
        s_nobody = null;
        Place<Births.IItem>.One = Births.Best();
        Item = Births.Best();
        s_shelf.Item = Item;
        s_stock.Numbers = [1];
        s_otherNumbers = new Dictionary<string, int>(StringComparer.Ordinal);
        s_list = [1];
        s_queue = [];
        s_culture = CultureInfo.InvariantCulture;
        s_rule = Births.Special;
        s_gift = new Births.Gift();
        s_tag.Count++;
        s_count++;
    }

    public static int OfAnItem() => Item is null ? 0 : Item.Cost();

    public static int OfAList() => s_items.Sum(static i => i.Cost());

    public static int OfAnArray() => s_array[0].Cost();

    public static int OfAReadonlyItem() => s_best.Cost();

    public static int OfAChosenPrice() => s_chosen.Cost();

    public static int OfAnything() => s_anything.GetHashCode();

    public static int OfAnObjectOfTheProject() => s_stock.Numbers.Count();

    public static int OfAnObjectOfTheTest() => s_shelf.Item is null ? 0 : 1;

    public static int OfABag() => s_bag.Count;

    public static int OfAComparer() => s_compared["one"];

    public static int OfOtherNumbers() => s_otherNumbers.Count;

    public static int OfAnotherList() => s_list.Count;

    public static int OfAPair() => s_pair.Value.Cost();

    public static int OfAMemory() => s_memory.Span.Length;

    public static int OfAnotherPrice() => s_otherPrice.Cost();

    public static int OfNobody() => s_nobody is null ? 0 : s_nobody.Cost();

    public static int OfATypeParameter() => Place<Births.IItem>.One is null ? 0 : 1;

    public static int OfAnOldList() => s_oldList.Count;

    public static int OfAChangedPrice() => Changed.Price.Cost() + Changed.Sum;

    public static int OfAMethodOfAnObject() => s_ruleOfAStock().Count();

    public static int OfAMethodOfAChosenObject() => s_chosenRule().Count();

    public static int OfALazyNumber() => s_lazy.Value;

    public static int OfARule() => s_rule is null ? 0 : s_rule();

    public static int OfARuleOfAnObject() => s_ruleOfAPrice();

    public static int OfARuleOfSomebody() => s_givenRule();

    public static int OfANewPrice() => s_price.Cost();

    public static int OfAGate()
    {
        lock (s_gate) return 1;
    }

    public static int OfATag() => s_tag.Gift.Cost() + s_tag.Count;

    public static int OfAListOfOneClass() => s_gifts.Sum(static g => g.Cost());

    public static int OfAnObjectOfOneClass() => s_gift is null ? 0 : s_gift.Cost();

    public static int OfNumbersAndTexts() => s_count + s_names.Length + s_random.Next(1) + s_queue.Count + 1.ToString(s_culture).Length;

    public static int OfNumbersByName() => s_numbers["two"];

    public static int OfAReadonlyRule() => s_firstRule() + s_ownRule();

    public static int OfALambda() => Enumerable.Range(0, 3).Sum(static n => n);

    public static int OfADynamicCall()
    {
        dynamic text = "one";
        return text.Length;
    }
}
