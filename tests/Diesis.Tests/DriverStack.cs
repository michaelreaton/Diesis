// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Tests;

/// <summary>Deep reductions can exhaust the default test thread on Windows and macOS.</summary>
internal static class DriverStack
{
    /// <summary>Runs <paramref name="check"/> on a thread with the stack the driver's checker has.</summary>
    internal static void Run(Action check)
    {
        long operations = 0;
        System.Runtime.ExceptionServices.ExceptionDispatchInfo? failure = null;
        var thread = new System.Threading.Thread(() =>
        {
            try
            {
                check();
            }
            catch (Exception ex)
            {
                failure = System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(ex);
            }
            finally
            {
                operations = TypeChecker.ThreadValueCheckerOperations;
            }
        }, maxStackSize: int.MaxValue);
        thread.Start();
        thread.Join();
        // DualKernelTestBase checks the caller's thread-local count at teardown.
        TypeChecker.RecordThreadValueCheckerOperations(operations);
        failure?.Throw();
    }
}
