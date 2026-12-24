// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.Cli;

/// <summary>Independent pieces of work on several threads.</summary>
internal static class SharedWork
{
    /// <summary>
    /// Calls <paramref name="work"/> once for each index below <paramref name="count"/>, with the
    /// number of the worker that has it. Returns when all calls have returned, and throws when one threw.
    /// </summary>
    public static void Run(int count, int workers, Action<int, int> work)
    {
        workers = Math.Min(workers, count);
        if (workers <= 1)
        {
            for (int i = 0; i < count; i++) work(0, i);
            return;
        }

        int next = -1;
        Parallel.For(0, workers, new ParallelOptions { MaxDegreeOfParallelism = workers }, worker =>
        {
            for (int i; (i = Interlocked.Increment(ref next)) < count;) work(worker, i);
        });
    }
}
