using System;
using System.Diagnostics;
using BenchmarkDotNet.Running;
using LeanSharp;

namespace LeanSharp.Bench;

public static class Program
{
    public static int Main(string[] args)
    {
        if (args.Length > 0 && args[0] == "--gate")
        {
            RunGate();
            return 0;
        }

        // Forwarded to LeanSharp.Cli, which now owns the driver so that it can be published with
        // NativeAOT. Kept here because it is the command every document records.
        if (args.Length > 1 && args[0] == "--check-export")
            return LeanSharp.Cli.CheckExport.Run(args[1], reportTop: 10);

        if (args.Length > 2 && args[0] == "--show")
            return LeanSharp.Cli.ShowConstant.Run(args[1], args[2..]);

        if (args.Length == 0)
            BenchmarkRunner.Run<ArenaBench>();
        else
            BenchmarkSwitcher.FromAssembly(typeof(Program).Assembly).Run(args);
        return 0;
    }

    /// <summary>
    /// A quick, coarse pass over the M0 gate criteria. Deliberately separate from the
    /// BenchmarkDotNet suite: this answers "does the data layout survive 10 million nodes and
    /// what does it cost in memory", which is a question about scale rather than about
    /// nanoseconds.
    /// </summary>
    private static void RunGate()
    {
        const int Nodes = 10_000_000;

        Console.WriteLine($"Node size:            {System.Runtime.CompilerServices.Unsafe.SizeOf<Node>()} bytes");
        Console.WriteLine($"Contains references:  {System.Runtime.CompilerServices.Unsafe.SizeOf<Node>() > 0 && System.Runtime.CompilerServices.RuntimeHelpers.IsReferenceOrContainsReferences<Node>()}");

        GC.Collect();
        GC.WaitForPendingFinalizers();
        long before = GC.GetTotalMemory(true);

        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels, blockShift: 20, expectedNodes: Nodes * 2);
        ExprId f = arena.Const(names.FromParts("f"), ReadOnlySpan<LevelId>.Empty);

        var sw = Stopwatch.StartNew();
        for (int i = 0; i < Nodes; i++)
            arena.App(f, arena.BVar((uint)i));
        sw.Stop();

        long after = GC.GetTotalMemory(false);
        Process p = Process.GetCurrentProcess();

        double perSec = arena.Count / sw.Elapsed.TotalSeconds;
        Console.WriteLine($"Nodes constructed:    {arena.Count:N0}");
        Console.WriteLine($"Elapsed:              {sw.Elapsed.TotalSeconds:F2} s");
        Console.WriteLine($"Throughput:           {perSec / 1e6:F1} M nodes/sec");
        Console.WriteLine($"Bytes per node:       {(after - before) / (double)arena.Count:F1}");
        Console.WriteLine($"Extrapolated to 1e8:  {1e8 / perSec:F0} s, {(after - before) / (double)arena.Count * 1e8 / (1024 * 1024 * 1024):F1} GiB");
        Console.WriteLine($"Managed heap delta:   {(after - before) / (1024.0 * 1024.0):F0} MB");
        Console.WriteLine($"Peak working set:     {p.PeakWorkingSet64 / (1024.0 * 1024.0):F0} MB");
        Console.WriteLine($"Gen0/1/2 collections: {GC.CollectionCount(0)}/{GC.CollectionCount(1)}/{GC.CollectionCount(2)}");

        GC.KeepAlive(arena);
    }
}
