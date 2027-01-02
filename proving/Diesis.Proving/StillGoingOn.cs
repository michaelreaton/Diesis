// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics.Tracing;
using System.Linq;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.Proving;

/// <summary>
/// What an old test has begun and what has not ended yet. .NET says of each operation and of each thread when it begins, and it counts its timers and the work for its pool. So no list is needed of the ways in which a test can begin something.
/// </summary>
internal sealed class StillGoingOn : EventListener
{
    // How often to look before there is no answer.
    private const int Tries = 1000;

    private const EventKeywords Operations = (EventKeywords)0x8;

    private readonly Func<bool> _mark;
    private readonly ConcurrentDictionary<int, string> _open = [];
    private readonly ConcurrentDictionary<nint, bool> _starting = [];
    private readonly ConcurrentDictionary<Thread, bool> _seen = [];
    private readonly AsyncLocal<bool> _isOfTest;
    private int _threads;
    private int _others;

    /// <param name="dotnet">Who is told the events of .NET itself. Only one can ask for them.</param>
    /// <param name="mark">Waits until the events are here of all that has happened by now, and says whether they are.</param>
    public StillGoingOn(EventListener dotnet, Func<bool> mark)
    {
        _mark = mark;
        Thread own = Thread.CurrentThread;
        // A thread and a piece of work take this along from where they are begun.
        _isOfTest = new(change =>
        {
            if (change.CurrentValue && Thread.CurrentThread is { IsThreadPoolThread: false } thread && thread != own) _seen.TryAdd(thread, true);
        });
        // The operations have a source that is there from the first one on, and the timers a thread.
        Task.Run(static () => { }).Wait();
        using (new Timer(static _ => { }, null, TimeSpan.FromDays(1), Timeout.InfiniteTimeSpan))
        {
        }
        dotnet.EventWritten += (_, written) => OnEventWritten(written);
        foreach (EventSource source in EventSource.GetSources())
            if (source.Name == "System.Threading.Tasks.TplEventSource") EnableEvents(source, EventLevel.Informational, Operations);
    }

    /// <summary>Makes sure that .NET tells everything. What begins from now on is of the test.</summary>
    public void Begin()
    {
        _mark();
        int before = _threads;
        _isOfTest.Value = true;
        var thread = new Thread(static () => { });
        thread.Start();
        thread.Join();
        using var goOn = new ManualResetEventSlim();
        var work = new Task(goOn.Wait);
        work.Start();
        bool isOpen = _open.ContainsKey(work.Id);
        goOn.Set();
        work.Wait();
        for (int i = 0; i < Tries; i++)
        {
            _mark();
            // Of each thread that begins it is known now whether it is one of the pool.
            if (!_starting.IsEmpty) continue;
            _others = _threads - _seen.Count;
            if (isOpen && _open.IsEmpty && _threads > before && _seen.ContainsKey(thread) && Timer.ActiveCount == 0) return;
        }
        throw new CodeNotReadException("This .NET does not say what a test begins.");
    }

    /// <summary>Waits as long as something runs that the test has begun. Each look waits for an event, and none for a time.</summary>
    /// <returns>How much has been done by then.</returns>
    /// <exception cref="CodeNotReadException">Something goes on, and nobody can tell what that will run.</exception>
    public (long Work, int Threads) Rest()
    {
        string left = "";
        (long, int) last = Done();
        for (int i = 0, same = 0; i < Tries; i++)
        {
            bool runs = Look(out left);
            (long, int) done = Done();
            // A timer can begin work, and work a timer, between two questions of one look. Then more is done at the next one.
            same = runs || done != last ? 0 : same + 1;
            last = done;
            if (same == 2 && left.Length == 0) return last;
            if (same == 2) break;
            _mark();
        }
        throw new CodeNotReadException($"The old test has ended, and something that it has begun goes on: {left}. Nobody can see what that will still run. Let the test wait for it, or end it: "
            + "a Timer and a CancellationTokenSource with a time end with Dispose, and a Task.Delay that nobody needs any more ends with its CancellationToken.");
    }

    private (long, int) Done() => (ThreadPool.CompletedWorkItemCount, Volatile.Read(ref _threads));

    /// <returns>Whether something runs, and does not only wait.</returns>
    private bool Look(out string left)
    {
        ThreadPool.GetMaxThreads(out int most, out _);
        ThreadPool.GetAvailableThreads(out int free, out _);
        bool isPoolBusy = free < most || ThreadPool.PendingWorkItemCount > 0;
        // One that was begun without what it takes along is not seen, and then nobody can tell whether it has ended.
        bool hasThread = Volatile.Read(ref _threads) != _others + _seen.Count || _seen.Keys.Any(static t => t.IsAlive);
        string[] all = [.. _open.Values.Order(StringComparer.Ordinal).Distinct(), .. Timer.ActiveCount > 0 ? ["a timer"] : Array.Empty<string>(), .. isPoolBusy ? ["work of the thread pool"] : Array.Empty<string>(), .. hasThread ? ["a thread"] : Array.Empty<string>()];
        left = string.Join(", ", all);
        return isPoolBusy || hasThread;
    }

    protected override void OnEventWritten(EventWrittenEventArgs eventData)
    {
        if (eventData.PayloadNames is not { } names || eventData.Payload is not { } values || eventData.EventName is not { } kind) return;
        object? Value(string name) => names.IndexOf(name) is >= 0 and int at ? values[at] : null;
        if (kind == "TraceOperationBegin" && Value("TaskID") is int begun) _open[begun] = Value("OperationName") as string ?? "";
        else if (kind == "TraceOperationEnd" && Value("TaskID") is int ended) _open.TryRemove(ended, out _);
        else if (kind.StartsWith("ThreadCreating", StringComparison.Ordinal) && Value("ID") is nint starting)
        {
            _starting[starting] = true;
            Interlocked.Increment(ref _threads);
        }
        else if (kind.StartsWith("ThreadCreated", StringComparison.Ordinal) && Value("ManagedThreadID") is ulong created && _starting.ContainsKey((nint)created))
        {
            // The pool counts by itself what its threads do.
            if (Value("Flags") is uint flags && (flags & 4) != 0) Interlocked.Decrement(ref _threads);
            _starting.TryRemove((nint)created, out _);
        }
    }
}
