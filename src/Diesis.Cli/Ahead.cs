// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.ExceptionServices;
using System.Threading;

namespace Diesis.Cli;

/// <summary>
/// An answer worked out on a thread of its own while the caller does something else. What it reads
/// must stay as it is until <see cref="Result"/> or <see cref="Wait"/> returns, or the caller
/// must find out that it did not and leave the answer alone.
/// </summary>
/// <remarks>
/// The thread sees all that was written before it started, and who waited for its end sees all that
/// it wrote. It is a background thread: a process that no longer needs the answer does not wait for it.
/// </remarks>
internal sealed class Ahead<T>
{
    private readonly Func<T> _work;
    private readonly Thread? _thread;
    private T? _result;
    private ExceptionDispatchInfo? _failure;

    public Ahead(Func<T> work)
    {
        _work = work;
        var thread = new Thread(Run) { IsBackground = true };
        try
        {
            thread.Start();
            _thread = thread;
        }
        catch (OutOfMemoryException)
        {
            // No thread to be had: worked out when it is asked for.
        }
    }

    private void Run()
    {
        try
        {
            _result = _work();
        }
        catch (Exception e)
        {
            _failure = ExceptionDispatchInfo.Capture(e);
        }
    }

    /// <summary>Returns when nothing is read any more.</summary>
    public void Wait() => _thread?.Join();

    /// <summary>The answer, or the exception the work ended with.</summary>
    public T Result()
    {
        if (_thread is null) return _work();
        _thread.Join();
        _failure?.Throw();
        return _result!;
    }
}
