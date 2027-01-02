// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Collections.Generic;
using System.ComponentModel;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Linq.Expressions;
using System.Numerics;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.Samples.OldTests;

/// <summary>Old tests, one for each way in which a test reaches the code it is about.</summary>
internal sealed class OldTests
{
    private readonly Counter _counter = new();

    public static void Sign() => Require(Integers.Sign(-5) == -1);

    public static void SignThroughHelpers()
    {
        foreach (int x in Inputs(4)) Check(x);

        static void Check(int x) => Require(Integers.Sign(x) == Math.Sign(x));
    }

    /// <summary>The method of the project that an example was copied from has changed, and only this test would notice.</summary>
    public static void SignAndMidpoint()
    {
        Sign();
        Require(Integers.Midpoint(2, 4) == 3);
    }

    public static void SignAndFail()
    {
        Sign();
        Require(false);
    }

    /// <summary>This test keeps only an object of its own class. But it asks the one that is there, and <see cref="KeepAPrice"/> can have run before.</summary>
    public static void SignOfAKeptObject()
    {
        Require(Kept.Item.Cost() < 20);
        Kept.Keep(new SignOfOne());
    }

    public static void KeepAPrice() => Kept.Keep(new Births.Price());

    private static class Kept
    {
        private static Births.IItem s_item = new SignOfOne();

        public static Births.IItem Item => s_item;

        public static void Keep(Births.IItem item) => s_item = item;
    }

    private sealed class SignOfOne : Births.IItem
    {
        public int Cost() => Integers.Sign(-5);
    }

    /// <summary>No instruction names the method that runs: the type is beside the test, and stands for a type parameter.</summary>
    public static void SignThroughATypeParameter()
    {
        Sign();
        Require(Through<Middle>(2) == 3);
    }

    /// <summary>Here the type has the method from the class above it.</summary>
    public static void SignThroughAnInheritedMethod()
    {
        Sign();
        Require(Through<InheritsTheMiddle>(2) == 3);
    }

    /// <summary>And here the type and the interface are of the project.</summary>
    public static void SignThroughATypeOfTheProject()
    {
        Sign();
        Require(Made<InterfaceCalls.MakesStruct>(2) == 7 && Made<InterfaceCalls.MakesOne>(2) == 3);
    }

    /// <summary>The code of one of the types stands in an interface that it has.</summary>
    public static void SignThroughAnInterfaceBelow()
    {
        Sign();
        Require(Gone<ForATypeParameter.GoesOn>(2) == 3 && Gone<ForATypeParameter.Goes>(2) == 3);
    }

    /// <summary>The same with a method of an object.</summary>
    public static void SignThroughAnObjectWithAnInterfaceBelow()
    {
        Sign();
        ForATypeParameter.IGoes[] both = [new ForATypeParameter.GoesOn(), new ForATypeParameter.Goes()];
        Require(both[0].Come(2) == 4 && both[1].Come(2) == 4);
    }

    /// <summary>The compiler has written the method of the property, but not the value that it gives.</summary>
    public static void SignAndAValueOfAType()
    {
        Sign();
        Require(First<ForATypeParameter.StartsInTheMiddle>() == 3);
    }

    /// <summary>And it has written <c>==</c>, which calls what a person has written.</summary>
    public static void SignAndEqualRecords()
    {
        Sign();
        Require(AreEqual(new ForATypeParameter.Parity(3), new ForATypeParameter.Parity(5)));
    }

    public static void SignAndTwoRecords()
    {
        Sign();
        Require(new ForATypeParameter.Parity(3) == new ForATypeParameter.Parity(5));
    }

    public static void SignAndTwoRecordsOfAType()
    {
        Sign();
        Require(new ForATypeParameter.ParityOf<string>("a", 3) == new ForATypeParameter.ParityOf<string>("b", 5));
    }

    public static void SignAndAWrittenProperty()
    {
        Sign();
        ForATypeParameter.Middle.Last = 7;
    }

    /// <summary>It has written all of this, for a type of which the theorem says nothing.</summary>
    public static void SignAndAPropertyOfAnotherType()
    {
        Sign();
        Require(default(Cell).Row == 0);
    }

    public static void SignAndTwoValuesOfAnotherType()
    {
        Sign();
        Cell[] two = new Cell[2];
        Require(two[0] == two[1]);
    }

    /// <summary>The code names no property.</summary>
    public static void SignAndHiddenProperties()
    {
        Sign();
        Type middle = Type.GetType("Diesis.Samples.ForATypeParameter+Middle, Diesis.Samples", throwOnError: true)!, cell = Type.GetType("Diesis.Samples.Cell, Diesis.Samples", throwOnError: true)!;
        PropertyInfo last = middle.GetProperty("Last")!;
        last.SetValue(null, 7);
        Require(last.GetValue(null) is 7);
        Require(cell.GetProperty("Row")!.GetValue(Activator.CreateInstance(cell)) is 0);
    }

    public static void PaymentsAdd()
    {
        Payment one = new(3, "euro"), other = new(5, "euro");
        Require(one.Plus(other) == other.Plus(one) && one.Plus(other).Cents == 8 && one.Currency == other.Currency);
    }

    private static int Gone<T>(int x) where T : ForATypeParameter.IGoes => T.Go(x);

    private static int First<T>() where T : ForATypeParameter.IStarts => T.First;

    private static bool AreEqual<T>(T a, T b) where T : IEqualityOperators<T, T, bool> => a == b;

    private static int Through<T>(int x) where T : IFind => T.Find(x);

    private static int Made<T>(int x) where T : InterfaceCalls.IMakes<T> => T.Make(x);

    public static void Copied() => Require(Copy.Sign(-5) == -1);

    public static void InLambda() => Require(Enumerable.Range(-3, 7).All(static x => Integers.Sign(x) == Math.Sign(x)));

    public static void AsDelegate() => Require(Enumerable.Range(-3, 7).Select(Integers.Sign).Sum() == 0);

    public static async Task Later()
    {
        await Task.Yield();
        Require(Integers.Sign(7) == 1);
    }

    public static ValueTask LaterAsValue => new(Later());

    public static Task<int> LaterWithNumber() => Task.Run(static () => Integers.Sign(7));

    /// <summary>Nobody can wait for this one, and a test framework waits for it all the same.</summary>
    public static async void LaterAndSilent() => await Later();

    public static void Wait(Task later, out int done)
    {
        later.GetAwaiter().GetResult();
        done = 1;
    }

    public static void Iterated() => Require(Signs().Sum() == 0);

    private static IEnumerable<int> Signs()
    {
        for (int x = -3; x <= 3; x++) yield return Integers.Sign(x);
    }

    public static void InLocalType()
    {
        IComparer<int> by = new BySign();
        Require(by.Compare(-4, 4) < 0);
    }

    public static void InStaticConstructor() => Require(Expected.Value == 1);

    public static void InGenericType() => Require(new Box<int>(3).Sign(static x => x) == 1);

    public static void ThroughInterface()
    {
        IShelf[] shelves = [new Shelf(5) { Label = 2 }];
        foreach (IShelf shelf in shelves) Require(shelf.Put(3) && shelf.Free == 2 && !shelf.Put(9));
    }

    public static void ThroughUnknownObject(IShelf shelf) => Require(shelf.Put(3));

    public static void ThroughBaseType()
    {
        object shelf = new Shelf(5);
        Require(shelf.ToString() == "0 of 5");
    }

    /// <summary>Its own code names one method of the project. .NET calls the others for it.</summary>
    public static void SignAndHidden()
    {
        Sign();
        Type shelf = Type.GetType("Diesis.Samples.Shelf, Diesis.Samples", throwOnError: true)!, counter = Type.GetType("Diesis.Samples.Counter, Diesis.Samples", throwOnError: true)!;
        Require(string.Concat(Activator.CreateInstance(shelf, 5)) == "0 of 5");
        Require(counter.GetMethod("Next")!.Invoke(Activator.CreateInstance(counter), []) is 1);
    }

    /// <summary>It looks for the project among all assemblies that are loaded, and finds the one that was loaded first.</summary>
    public static void SignAndLoadedFirst()
    {
        Sign();
        Assembly first = AppDomain.CurrentDomain.GetAssemblies().First(static a => a.GetName().Name == "Diesis.Samples");
        Require(first.GetType("Diesis.Samples.Integers", throwOnError: true)!.GetMethod("Midpoint")!.Invoke(null, [2, 4]) is 3);
    }

    /// <summary>The same with each other way to get at an assembly that is loaded already, or at another process.</summary>
    public static void SignAndFile() => Midpoint(Assembly.LoadFrom(Assembly.Load("Diesis.Samples").Location));

    public static void SignAndUsual() => Midpoint(AssemblyLoadContext.Default.LoadFromAssemblyPath(Assembly.Load("Diesis.Samples").Location));

    public static void SignAndBytes() => Midpoint(Assembly.Load(File.ReadAllBytes(Assembly.Load("Diesis.Samples").Location)));

    /// <summary>The same code, as the compiler writes it without optimization.</summary>
    public static void SignAndOtherBuild() => Midpoint(new AssemblyLoadContext("another build").LoadFromAssemblyPath(Path.Combine(AppContext.BaseDirectory, "samples", "plain", "Diesis.Samples.dll")));

    public static void SignAndName() => Midpoint(Assembly.Load("Diesis.Samples"));

    /// <summary>Who calls <c>Assembly.Load</c> here is code that .NET makes, and that is not where this test is.</summary>
    public static void SignAndExpression()
    {
        Expression<Func<string, Assembly>> load = static name => Assembly.Load(name);
        Midpoint(load.Compile()("Diesis.Samples"));
    }

    /// <summary>And here it is LINQ.</summary>
    public static void SignAndHandle()
        => Midpoint(Enumerable.Repeat("Diesis.Samples", 1).Zip(Enumerable.Repeat("Diesis.Samples.Counter", 1), Activator.CreateInstance).First()!.Unwrap()!.GetType().Assembly);

    /// <summary>Nothing of the project runs. But nobody could tell.</summary>
    public static void SignAndProcess()
    {
        Sign();
        using Process? other = Process.Start(new ProcessStartInfo("dotnet", "--version") { RedirectStandardOutput = true });
        other?.WaitForExit();
    }

#if NET11_0_OR_GREATER
    /// <summary>.NET 11 starts a program in these ways, too.</summary>
    public static void SignAndRun()
    {
        Sign();
        Process.Run("dotnet", ["--version"]);
    }

    public static void SignAndForget()
    {
        Sign();
        Process.StartAndForget("dotnet", ["--version"]);
    }
#endif

    /// <summary>It only looks at the process in which it runs.</summary>
    public static void SignAndOwnProcess()
    {
        Sign();
        using var own = Process.GetCurrentProcess();
        Require(own.Id == Environment.ProcessId && own.ProcessName.Length > 0);
    }

    /// <summary>.NET looks for the converter of a type by its name, from its own code.</summary>
    public static void SignAndConverter()
    {
        Sign();
        Require(TypeDescriptor.GetConverter(typeof(Priced)).CanConvertFrom(typeof(string)));
    }

    public static void SignAndNative()
    {
        Sign();
        Require(OperatingSystem.IsWindows() ? Native.OfWindows() != 0 : Native.OfOthers() != 0);
    }

    /// <summary>No code calls the function.</summary>
    public static void SignAndHiddenNative()
    {
        Sign();
        Type native = Type.GetType("Diesis.Samples.OldTests.Native", throwOnError: true)!;
        Require(native.GetMethod(OperatingSystem.IsWindows() ? "OfWindows" : "OfOthers")!.Invoke(null, []) is not null);
    }

    /// <summary>.NET calls the method, at a time of its own.</summary>
    public static void SignAndFinalizer()
    {
        Sign();
        Require(new LooksAtTheEnd(0).ToString() is not null);
    }

    /// <summary>The finalizer makes another such object, and only the last one calls the method.</summary>
    public static void SignAndFinalizers()
    {
        Sign();
        Require(new LooksAtTheEnd(3).ToString() is not null);
    }

    /// <summary>For the console .NET gives something to the operating system that it can call, and that runs nothing of a project.</summary>
    public static void SignWithConsole()
    {
        Sign();
        Console.WriteLine(Console.In.ReadLine());
    }

    /// <summary>There is nobody who could write something.</summary>
    public static void SignWithInput()
    {
        Sign();
        using Stream input = Console.OpenStandardInput();
        Require(Console.IsInputRedirected && input.ReadByte() < 0);
    }

    /// <summary>With these, code in another language can ask an object for its fields. Only Windows has them, and the others throw an exception.</summary>
    public static void SignAndObjectForOthers()
    {
        Sign();
        foreach ((string name, object[] given) in new (string, object[])[] { ("GetIDispatchForObject", ["text"]), ("GetIUnknownForObject", ["text"]), ("GetComInterfaceForObject", ["text", typeof(IComparable)]) })
        {
            try
            {
                typeof(Marshal).GetMethod(name, Type.GetTypeArray(given))!.Invoke(null, given);
            }
            catch (TargetInvocationException)
            {
            }
        }
    }

    public static void SignAndFinalizerWithTimer()
    {
        Sign();
        Require(new BeginsAtTheEnd().ToString() is not null);
    }

    public static void SignAndFinalizersForEver()
    {
        Sign();
        Require(new NeverEnds().ToString() is not null);
    }

    /// <summary>These end before something that they have begun, and pass whatever comes out there. In none of them does a Task get lost in the code.</summary>
    public static void SignAndNotWaited()
    {
        Sign();
        _ = Task.Run(WaitForEver);
    }

    public static void SignAndOperation()
    {
        Sign();
        Task kept = Tomorrow();
        s_kept = kept;
        Require(!kept.IsFaulted);
    }

    public static void SignAndConfigured()
    {
        Sign();
        _ = Tomorrow().ConfigureAwait(false);
    }

    public static void SignAndTimer()
    {
        Sign();
        s_kept = new Timer(static _ => Midpoint(Assembly.Load("Diesis.Samples")), null, TimeSpan.FromDays(1), Timeout.InfiniteTimeSpan);
    }

    public static void SignAndQueue()
    {
        Sign();
        ThreadPool.QueueUserWorkItem(static _ => WaitForEver());
    }

    public static void SignAndThread()
    {
        Sign();
        new Thread(WaitForEver) { IsBackground = true }.Start();
    }

    /// <summary>It takes nothing along from here, so nobody sees whether it has ended.</summary>
    public static void SignAndUnseenThread()
    {
        Sign();
        var thread = new Thread(Sign);
        thread.UnsafeStart();
        thread.Join();
    }

    private static object? s_kept;

    public static void Keep(object it) => s_kept = it;

    private static async Task Tomorrow()
    {
        await Task.Delay(TimeSpan.FromDays(1));
        Midpoint(Assembly.Load("Diesis.Samples"));
    }

    private static void WaitForEver() => Thread.Sleep(Timeout.Infinite);

    /// <summary>It begins something in each of these ways, and waits for all of it.</summary>
    public static void SignAndWaited()
    {
        Sign();
        var thread = new Thread(Sign);
        thread.Start();
        thread.Join();
        using var done = new ManualResetEventSlim();
        ThreadPool.QueueUserWorkItem(_ => done.Set());
        done.Wait();
        using (var timer = new Timer(static _ => { }, null, TimeSpan.FromDays(1), Timeout.InfiniteTimeSpan)) timer.Change(Timeout.Infinite, Timeout.Infinite);
        using (var enough = new CancellationTokenSource(TimeSpan.FromDays(1)))
        {
            Task other = Task.Delay(TimeSpan.FromDays(1), enough.Token);
            Task.WhenAny(Later(), other).GetAwaiter().GetResult();
            enough.Cancel();
        }
        Parallel.For(0, 10, static i => Require(Integers.Sign(i + 1) == 1));
        Task.Run(Later).GetAwaiter().GetResult();
        Task.Factory.StartNew(Sign, CancellationToken.None, TaskCreationOptions.LongRunning, TaskScheduler.Default).ContinueWith(static _ => Sign(), TaskScheduler.Default).GetAwaiter().GetResult();
    }

    /// <summary>With each of these a test can call a function that is not .NET's. Here nothing of somebody else is called.</summary>
    public static void SignAndLibrary()
    {
        Sign();
        Require(!NativeLibrary.TryLoad("Diesis.Samples.NotThere", out _));
    }

    public static void SignAndDelegateOfAddress()
    {
        Action sign = Sign;
        Marshal.GetDelegateForFunctionPointer<Action>(Marshal.GetFunctionPointerForDelegate(sign))();
        GC.KeepAlive(sign);
    }

    public static unsafe void SignAndAddress()
    {
        delegate*<void> sign = &Sign;
        sign();
    }

    public static void SignAndWrittenAddress()
    {
        Sign();
        var call = new DynamicMethod("call", typeof(void), []);
        ILGenerator code = call.GetILGenerator();
        code.Emit(OpCodes.Ldftn, typeof(GC).GetMethod(nameof(GC.Collect), [])!);
        code.EmitCalli(OpCodes.Calli, CallingConventions.Standard, typeof(void), [], null);
        code.Emit(OpCodes.Ret);
        call.CreateDelegate<Action>()();
    }

    /// <summary>.NET calls these back when the test has ended already, or never.</summary>
    public static void SignAndEndOfProcess()
    {
        Sign();
        AppDomain.CurrentDomain.ProcessExit += static (_, _) => Midpoint(Assembly.Load("Diesis.Samples"));
    }

    public static void SignAndUnloading()
    {
        Sign();
        AssemblyLoadContext.Default.Unloading += static _ => Midpoint(Assembly.Load("Diesis.Samples"));
    }

    public static void SignAndHandleOfTheSystem()
    {
        Sign();
        ThreadPool.RegisterWaitForSingleObject(new AutoResetEvent(false), static (_, _) => Midpoint(Assembly.Load("Diesis.Samples")), null, Timeout.Infinite, executeOnlyOnce: true);
    }

    public static void SignAndSignal()
    {
        Sign();
        s_kept = PosixSignalRegistration.Create(PosixSignal.SIGHUP, static _ => Midpoint(Assembly.Load("Diesis.Samples")));
    }

    public static void SignAndExit()
    {
        Sign();
        Console.WriteLine("The last words.");
        Environment.Exit(3);
    }

    public static void Endless()
    {
        Console.WriteLine("It has begun.");
        Thread.Sleep(Timeout.Infinite);
    }

    public static void Midpoint(Assembly samples)
    {
        Sign();
        Require(samples.GetType("Diesis.Samples.Integers", throwOnError: true)!.GetMethod("Midpoint")!.Invoke(null, [2, 4]) is 3);
    }

    /// <summary>At the same time the process does something else, which the one who asks has left there.</summary>
    public static void SignWhileOthersRun()
    {
        Sign();
        (AppContext.GetData("Diesis.Samples.Others") as Action)?.Invoke();
    }

    /// <summary>What another test may run. .NET makes one method of the four at once, and that takes it a while.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public static int Busy(int x) => Takers.Through(x, static y => y + 1) + Takers.Both(x, static y => y * 3, static y => y - 7) + Takers.AtTwoPlaces(x, static y => y ^ 5);

    public static void Fields() => Require(new Counter { Count = 2 }.Count < Shelf.Largest);

    public static void GenericCode()
    {
        var drawer = new Drawer<int>();
        drawer.Add(3);
        Require(drawer.Count == 1);
    }

    public static void OverloadsProved() => Require(Overloads.Of(3) == 4 && Overloads.Of(default(Whole.Range)) == 8);

    /// <summary>C# takes the method for an int here.</summary>
    public static void OverloadOfChar() => Require(Overloads.Of('a') == 98);

    public static void OverloadOfUint() => Require(Overloads.Of(3u) == 5);

    public static void OverloadOfLong() => Require(Overloads.Of(3L) == 6);

    /// <summary>The two types have the same last name.</summary>
    public static void OverloadOfOtherRange() => Require(Overloads.Of(default(Range)) == 9);

    public static void EitherOfInt() => Require(Either.Of(true, 3, 4) == 3 && Either.Of(false, 3, 4) == 4);

    public static void EitherOfLong() => Require(Either.Of(true, 3L, 4L) == 3L && Either.Of(false, 3, 4) == 4);

    public static void EitherThroughHelper() => Require(One(3, 4) == 3);

    private static T One<T>(T a, T b) => Either.Of(true, a, b);

    public static void GivenDelegate(Func<int, int> sign) => Require(sign(-3) == -1);

    public static void SignOfGiven(int x) => Require(Integers.Sign(x) == Math.Sign(x));

    public static void Reflected() => Require(typeof(Integers).GetMethod("Sign", BindingFlags.Public | BindingFlags.Static)!.Invoke(null, [-3]) is -1);

    /// <summary>Only texts say here which method runs.</summary>
    public static void SignByItsName() => Require(Type.GetType("Diesis.Samples.Integers, Diesis.Samples", throwOnError: true)!.GetMethod("Sign", BindingFlags.Public | BindingFlags.Static)!.Invoke(null, [-3]) is -1);

    public void WithObjectOfTheClass() => Require(_counter.Next() == 1);

    public static void Nothing() => Require(Inputs(3).Count() == 3);

    private static IEnumerable<int> Inputs(int count) => Enumerable.Range(-count / 2, count);

    public static void Require(bool holds)
    {
        if (!holds) throw new InvalidOperationException("The old test failed.");
    }

    private sealed class BySign : IComparer<int>
    {
        public int Compare(int x, int y) => Integers.Sign(x).CompareTo(Integers.Sign(y));
    }

    private interface IFind
    {
        static abstract int Find(int x);
    }

    private readonly struct Middle : IFind
    {
        public static int Find(int x) => Integers.Midpoint(x, 4);
    }

    private class HasTheMiddle
    {
        public static int Find(int x) => Integers.Midpoint(x, 4);
    }

    private sealed class InheritsTheMiddle : HasTheMiddle, IFind;

    private static class Expected
    {
        public static readonly int Value = Integers.Sign(12);
    }

    private sealed class Box<T>(T content)
    {
        public int Sign(Func<T, int> number) => Integers.Sign(number(content));
    }
}

/// <summary>An example that somebody has copied from the project.</summary>
internal static class Copy
{
    public static int Sign(int x) => x > 0 ? 1 : x < 0 ? -1 : 0;
}

/// <summary>An old test that needs an object. A class below inherits it.</summary>
internal class SignOfAnObject
{
    public int Sign { get; } = Integers.Sign(-5);

    public void IsBelowZero(string message)
    {
        if (Sign >= 0) throw new InvalidOperationException(message);
    }
}

/// <summary>This class does more before the test that it inherits.</summary>
internal sealed class SignAfterMidpoint : SignOfAnObject
{
    public SignAfterMidpoint()
    {
        if (Integers.Midpoint(2, 4) != 3) throw new InvalidOperationException("Not in the middle.");
    }
}

/// <summary>Here the code of the constructor does not name the method.</summary>
internal sealed class SignAfterHidden : SignOfAnObject
{
    public SignAfterHidden()
    {
        if (Type.GetType("Diesis.Samples.Integers, Diesis.Samples", throwOnError: true)!.GetMethod("Midpoint")!.Invoke(null, [2, 4]) is not 3) throw new InvalidOperationException("Not in the middle.");
    }
}

/// <summary>What it does depends on what the one who has made it has put in.</summary>
internal sealed class SignOfGivenObject
{
    public string? Also { get; init; }

    public void IsBelowZero(string reason)
    {
        if (Integers.Sign(-5) != -1) throw new InvalidOperationException(reason);
        if (Also is { } name && Type.GetType("Diesis.Samples.Integers, Diesis.Samples", throwOnError: true)!.GetMethod(name)!.Invoke(null, [2, 4]) is not 3) throw new InvalidOperationException("Not in the middle.");
    }
}

/// <summary>Two times in one second look the same when they are written down.</summary>
internal sealed class SignOfGivenTime
{
    public DateTime Time { get; init; }

    public void IsBelowZero(string reason)
    {
        if (Integers.Sign(-5) != -1) throw new InvalidOperationException(reason);
        if (Time.Ticks > 0 && Type.GetType("Diesis.Samples.Integers, Diesis.Samples", throwOnError: true)!.GetMethod("Midpoint")!.Invoke(null, [2, 4]) is not 3) throw new InvalidOperationException("Not in the middle.");
    }
}

/// <summary>Each of these values looks like another one as long as nobody writes down its type.</summary>
internal sealed class SignOfGivenValue
{
    public object Value { get; init; } = new First();

    public object Number { get; init; } = 5;

    public object Text { get; init; } = "";

    public double Rate { get; init; } = double.NaN;

    public void IsBelowZero(string reason)
    {
        if (Integers.Sign(-5) != -1) throw new InvalidOperationException(reason);
        if ((Value is not First || Number is not 5 || Text is not "" || BitConverter.DoubleToInt64Bits(Rate) != BitConverter.DoubleToInt64Bits(double.NaN)) && Type.GetType("Diesis.Samples.Integers, Diesis.Samples", throwOnError: true)!.GetMethod("Midpoint")!.Invoke(null, [2, 4]) is not 3) throw new InvalidOperationException("Not in the middle.");
    }

    public readonly struct First;

    public readonly struct Second;
}

/// <summary>Anybody may have put something into the list.</summary>
internal sealed class SignOfGivenList
{
    private readonly List<int> _numbers = [-5];

    public void IsBelowZero(string reason)
    {
        if (_numbers.Any(static x => Integers.Sign(x) != -1)) throw new InvalidOperationException(reason);
    }
}

/// <summary>An old test that stands in a generic class, for the classes below it.</summary>
internal abstract class SignFor<T> where T : struct
{
    protected abstract int Number(T value);

    public void IsBelowZero(string reason)
    {
        if (Integers.Sign(Number(default) - 5) != -1) throw new InvalidOperationException(reason);
    }
}

internal sealed class SignForIntegers : SignFor<int>
{
    protected override int Number(int value) => value;
}

internal sealed class LooksAtTheEnd(int more)
{
    ~LooksAtTheEnd()
    {
        if (more == 0) OldTests.Midpoint(Assembly.Load("Diesis.Samples"));
        else _ = new LooksAtTheEnd(more - 1);
    }
}

internal sealed class BeginsAtTheEnd
{
    ~BeginsAtTheEnd() => OldTests.Keep(new Timer(static _ => { }, null, TimeSpan.FromDays(1), Timeout.InfiniteTimeSpan));
}

internal sealed class NeverEnds
{
    ~NeverEnds() => GC.ReRegisterForFinalize(this);
}

/// <summary>No method of this project gives back the <c>Task</c> here: a delegate does.</summary>
internal static class Kept
{
    public static Func<Task> Later { get; } = OldTests.Later;
}

[TypeConverter(typeof(PricedConverter))]
internal sealed class Priced;

internal sealed class PricedConverter : TypeConverter
{
    public override bool CanConvertFrom(ITypeDescriptorContext? context, Type sourceType) => Integers.Midpoint(2, 4) == 3 && sourceType == typeof(string);
}

internal static class Native
{
    [DllImport("kernel32", EntryPoint = "GetTickCount"), DefaultDllImportSearchPaths(DllImportSearchPath.System32)]
    public static extern int OfWindows();

    [DllImport("libc", EntryPoint = "getpid"), DefaultDllImportSearchPaths(DllImportSearchPath.System32)]
    public static extern int OfOthers();
}

/// <summary>An old test of a record, one method of which only has the mark of the compiler.</summary>
internal static class MarkedTests
{
    public static void Prices()
    {
        var price = new MarkedPrice(2) { Rate = 3 };
        price.Changed += static () => { };
        price.Tell();
        if (price.Gross(1) != 6 || price.Twice != 6 || price.More()(1) != 3 || price == new MarkedPrice(4)) throw new InvalidOperationException("A price is wrong.");
    }
}
