// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Per-test-class fixture enforcing that every value-kernel test class variant genuinely
/// executes <see cref="ValueChecker"/> (non-zero operations across the class) and that every
/// classic-kernel variant executes zero <see cref="ValueChecker"/> operations.
/// </summary>
public sealed class ValueKernelClassGuard : IDisposable
{
    private long _totalOps;
    private int _recorded;
    private bool _expectValueKernel;
    private string _className = string.Empty;

    public void Record(string className, bool useValueChecker, long deltaOps)
    {
        _className = className;
        _expectValueKernel = useValueChecker;
        Interlocked.Increment(ref _recorded);
        Interlocked.Add(ref _totalOps, deltaOps);
    }

    public void Dispose()
    {
        if (Volatile.Read(ref _recorded) == 0)
            return;

        long total = Interlocked.Read(ref _totalOps);
        if (_expectValueKernel)
        {
            Assert.True(
                total > 0,
                $"{_className} claims UseValueChecker=true but recorded 0 ValueChecker operations; " +
                "the test class silently bypassed the value kernel.");
        }
        else
        {
            Assert.True(
                total == 0,
                $"{_className} claims UseValueChecker=false (classic kernel) but recorded {total} ValueChecker operations.");
        }
    }
}

public abstract class DualKernelTestBase : IClassFixture<ValueKernelClassGuard>, IDisposable
{
    private readonly ValueKernelClassGuard _guard;
    private readonly long _startOps;
    private readonly int _startThread = Environment.CurrentManagedThreadId;

    protected DualKernelTestBase(ValueKernelClassGuard guard)
    {
        _guard = guard;
        _startOps = CurrentThreadOps();
    }

    protected abstract bool UseValueChecker { get; }

    private static long CurrentThreadOps()
        => TypeChecker.ThreadValueCheckerOperations + Diesis.Cli.CheckExport.ThreadValueCheckerOperations;

    protected virtual void DisposeCore() { }

    public void Dispose()
    {
        try
        {
            DisposeCore();
        }
        finally
        {
            long delta = CurrentThreadOps() - _startOps;
            _guard.Record(GetType().Name, UseValueChecker, delta);
            GC.SuppressFinalize(this);
            // The operations are counted for each thread, so the difference means nothing between two of them.
            Assert.True(
                Environment.CurrentManagedThreadId == _startThread,
                $"A test of {GetType().Name} ended on another thread than it began on. Tests under this guard must not be asynchronous.");
        }
    }
}
