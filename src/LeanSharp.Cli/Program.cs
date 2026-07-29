using System;

namespace LeanSharp.Cli;

/// <summary>
/// The checker as a standalone executable.
/// </summary>
/// <remarks>
/// Deliberately has no benchmark dependency: this is the binary that gets published with
/// NativeAOT so its verdicts can be compared against the JIT's. A kernel whose answers depend on
/// which code generator compiled it has a bug in one of them, and that comparison is only
/// possible if something in the tree can actually be AOT-published.
/// </remarks>
public static class Program
{
    public static int Main(string[] args)
    {
        if (args.Length > 1 && args[0] == "--check-export")
            return CheckExport.Run(args[1], reportTop: 10);

        if (args.Length > 2 && args[0] == "--show")
            return ShowConstant.Run(args[1], args[2..]);

        Console.Error.WriteLine("usage: leansharp --check-export <export.ndjson>");
        Console.Error.WriteLine("       leansharp --show <export.ndjson> <Name>...");
        return 2;
    }
}
