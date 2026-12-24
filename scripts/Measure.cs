// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

// Standalone Cachegrind harness. Never linked into a submitted checker.
using System;
using System.Runtime.InteropServices;
using Diesis.Cli;

internal static class Measure
{
    [DllImport("meterprobe")]
    private static extern void start_measure();

    [DllImport("meterprobe")]
    private static extern void stop_measure();

    private static int Main(string[] args)
    {
        int warm = CheckExport.Run(args[0], reportTop: 10, jobs: 1);
        if (warm != 0) return warm;
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        Console.WriteLine("MEASURE");
        start_measure();
        int measured = CheckExport.Run(args[0], reportTop: 10, jobs: 1);
        stop_measure();
        return measured;
    }
}
