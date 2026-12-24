// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.ExceptionServices;
using System.Threading;

namespace Diesis.Cli.Changed;

/// <summary>Runs one piece of work on several threads at once and waits for all of them.</summary>
internal static class Workers
{
    /// <summary>
    /// Calls <paramref name="body"/> with 0 to <paramref name="jobs"/> - 1, each on a thread of its
    /// own, the first on this one. An exception of any of them is thrown here after all have ended.
    /// </summary>
    public static void Run(int jobs, Action<int> body)
    {
        if (jobs <= 1)
        {
            body(0);
            return;
        }

        ExceptionDispatchInfo? failure = null;
        void Guarded(int job)
        {
            try { body(job); }
            catch (Exception ex) { Interlocked.CompareExchange(ref failure, ExceptionDispatchInfo.Capture(ex), null); }
        }

        var threads = new Thread[jobs - 1];
        for (int i = 0; i < threads.Length; i++)
        {
            int job = i + 1;
            threads[i] = new Thread(() => Guarded(job));
            threads[i].Start();
        }
        Guarded(0);
        foreach (Thread thread in threads) thread.Join();
        failure?.Throw();
    }

    /// <summary>Calls <paramref name="body"/> once for every number below <paramref name="count"/>, in any order.</summary>
    public static void Each(int jobs, int count, Action<int> body)
    {
        int next = -1;
        Run(Math.Min(jobs, Math.Max(count, 1)), _ =>
        {
            int i;
            while ((i = Interlocked.Increment(ref next)) < count) body(i);
        });
    }
}
