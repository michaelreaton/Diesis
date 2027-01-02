// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.Samples.Memory;

internal sealed class Refusing { public Refusing() => throw new RefusedException(3); }

internal sealed class Hidden { private Hidden() { } public static Hidden One { get; } = new(); }

/// <summary>Locks that are free, and threads that do nothing to what the method has in its hands.</summary>
internal static class Threads
{
    public static int Sleeps(int n) { Thread.Sleep(n & 1); return n + 1; }
    public static int SleepsFor(int n) { Thread.Sleep(n < -1 ? n : 0); return n + 1; }
    public static int Yields(int n) { Thread.Yield(); Thread.SpinWait(3); Thread.MemoryBarrier(); return n + 1; }
    public static bool Tries(Node it) { bool isMine = Monitor.TryEnter(it); if (isMine) { it.Number++; Monitor.Exit(it); } return isMine; }
    public static bool TriesFor(Node it, int n) { bool isMine = false; try { Monitor.TryEnter(it, n & 3, ref isMine); it.Number += 2; } finally { if (isMine) Monitor.Exit(it); } return isMine; }
    public static int Held(Node it) { lock (it) { lock (it) { return Monitor.IsEntered(it) ? it.Number : -1; } } }
    public static int And(ref int a, int b) => Interlocked.And(ref a, b) ^ (a * 3);
    public static long Or(ref long a, long b) => Interlocked.Or(ref a, b) ^ (a * 3);
    public static int OfLock(int n) { var it = new Lock(); lock (it) { n += it.IsHeldByCurrentThread ? 1 : 100; } return it.IsHeldByCurrentThread ? -1 : n; }
    public static int OfLockTwice(int n) { var it = new Lock(); using (it.EnterScope()) { it.Enter(); n += it.TryEnter() ? 10 : 20; it.Exit(); it.Exit(); } return n; }
    public static bool ExitsTooOften() { var it = new Lock(); it.Exit(); return true; }
    public static int OfSemaphore(int n) { using var it = new SemaphoreSlim(1, 2); it.Wait(); int count = it.CurrentCount; it.Release(); return n + count * 10 + it.CurrentCount; }
    public static int ReleasesTooOften(int n) { using var it = new SemaphoreSlim(1, 1); return it.Release() + n; }
    public static bool OfEvent(bool isSet) { using var it = new ManualResetEventSlim(isSet); if (!isSet) it.Set(); it.Wait(); it.Reset(); return it.IsSet; }
    public static int OfReaders(int n) { using var it = new ReaderWriterLockSlim(); it.EnterReadLock(); int count = it.CurrentReadCount; it.ExitReadLock(); it.EnterWriteLock(); count += it.IsWriteLockHeld ? 10 : 20; it.ExitWriteLock(); return n + count; }
    public static bool OfCountdown(int n) { using var it = new CountdownEvent((n & 3) + 1); bool isLast = false; for (int i = 0; i <= (n & 3); i++) isLast = it.Signal(); return isLast && it.IsSet; }
    public static int OfLazy(int n) { int calls = 0; var it = new Lazy<int>(() => { calls++; return n + 1; }); return (it.Value + it.Value) * 10 + calls; }
    public static int OfLazyThatFails(int n) { var it = new Lazy<int>(() => n > 2 ? throw new RefusedException(n) : n); int sum = 0; for (int i = 0; i < 2; i++) { try { sum += it.Value; } catch (RefusedException) { sum += 100; } } return sum; }
    public static string OfInitializer(string? it) => LazyInitializer.EnsureInitialized(ref it, static () => "made");
    public static int OfThread(int n) { Thread it = Thread.CurrentThread; return it.ManagedThreadId == Environment.CurrentManagedThreadId ? n : -n; }
    public static int Starts(Node it) { var thread = new Thread(() => it.Kind()) { IsBackground = true, Name = "one" }; int n = it.Number; thread.Start(); thread.Join(); return n + thread.Name!.Length; }
}

/// <summary>Tasks that are done at once, and such as another thread ends.</summary>
internal static class Tasks
{
    public static int OfResult(int n) => Task.FromResult(n).Result + 1;
    public static bool IsDone() => Task.CompletedTask.IsCompletedSuccessfully;
    public static bool Faulted(Exception it) { Task task = Task.FromException(it); return task.IsFaulted && task.Exception!.InnerException == it; }
    public static int WaitsForFault(string text) { try { Task.FromException(new ArgumentException(text)).Wait(); return 0; } catch (AggregateException all) { return all.InnerExceptions.Count; } }
    public static int AwaitsFault(string text) { try { Task.FromException(new ArgumentException(text)).GetAwaiter().GetResult(); return 0; } catch (ArgumentException it) { return it.Message.Length; } }
    public static bool Canceled() { Task task = Task.FromCanceled(new CancellationToken(true)); return task.IsCanceled && task.Exception is null; }
    public static bool NotCanceled() => Task.FromCanceled(new CancellationToken(false)).IsCanceled;
    public static bool OfSource(int n) { var it = new TaskCompletionSource<int>(); bool isFirst = it.TrySetResult(n); return isFirst && !it.TrySetResult(n + 1) && it.Task.Result == n; }
    public static async Task<int> Waits(int n) { await Task.CompletedTask.ConfigureAwait(false); return n + 1; }
    public static int OfAsync(int n) => Waits(n).Result;
    public static async Task Throws(int n) { await Task.CompletedTask.ConfigureAwait(false); if (n > 3) throw new RefusedException(n); }
    public static bool OfAsyncThatThrows(int n) => Throws(n).IsFaulted;
    public static async ValueTask<int> Value(int[] all) { int sum = 0; foreach (int one in all) sum += await new ValueTask<int>(one).ConfigureAwait(false); return sum; }
    public static int OfValue(int[] all) { ValueTask<int> task = Value(all); return task.IsCompletedSuccessfully ? task.Result : -1; }
    public static bool Throwing(CancellationToken it) { it.ThrowIfCancellationRequested(); return it.CanBeCanceled; }
    public static int Cancels(int n) { using var it = new CancellationTokenSource(); int calls = n; using (it.Token.Register(() => calls++)) it.Cancel(); return it.IsCancellationRequested ? calls : -1; }
    public static int Runs(int n) => Task.Run(() => n + 1).Result;
    public static Exception OfToken(bool isCanceled) => new OperationCanceledException("no more", new CancellationToken(isCanceled));
}

/// <summary>What only the system, the runtime or the collector can say. Of some of it, a little is known all the same.</summary>
internal static class Asked
{
    public static int OfGuid() { Guid it = Guid.NewGuid(); return it.Version * 10 + (it.Variant >> 2); }
    public static int OfVariable(string name) => Environment.GetEnvironmentVariable(name) is { } it && it.Length + 1 < 1 ? 1 : 2;
    public static bool OfVariableWithoutName() => Environment.GetEnvironmentVariable(null!) is null;
    public static bool OfProcess() => Environment.ProcessId == Environment.ProcessId;
    public static long OfCollector(Node it) { GC.KeepAlive(it); GC.ReRegisterForFinalize(it); using var one = new Closed(); return it.Number; }
    public static int OfFinalizer(object it) { GC.ReRegisterForFinalize(it); return 1; }
    public static int OfNoFinalizer(object it) { Action<object> ends = GC.SuppressFinalize; ends(it); return 1; }
    public static bool OfWatch() { var it = Stopwatch.StartNew(); it.Stop(); return it.IsRunning; }
    public static int OfMade(bool refuses) { object it = refuses ? Activator.CreateInstance<Refusing>() : Activator.CreateInstance<Node>(); return it is Node ? 1 : 2; }
    public static int OfRefusing(int n) { try { Activator.CreateInstance<Refusing>(); return n; } catch (System.Reflection.TargetInvocationException it) { return ((RefusedException)it.InnerException!).Code; } }
    public static object OfHidden() => Activator.CreateInstance<Hidden>();
    public static DateTimeKind OfNow() => DateTime.Now.Kind;
    public static bool OfSwitch(string name) => AppContext.TryGetSwitch(name, out bool isOn) && isOn;
}

/// <summary>It tells the collector that nothing is left to do for it.</summary>
internal sealed class Closed : IDisposable
{
    public void Dispose() => GC.SuppressFinalize(this);
}
