using System;
using LeanSharp;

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
            return RunGuarded(args[1], budget => CheckExport.Run(args[1], reportTop: 10, resourceBudget: budget));

        if (args.Length > 2 && args[0] == "--show")
            return RunGuarded(args[1], budget => ShowConstant.Run(args[1], args[2..], budget));

        if (args.Length == 3 && args[0] == "--show-inductive-block")
            return RunGuarded(args[1], budget => ShowInductiveBlock.Run(args[1], args[2], budget));

        Console.Error.WriteLine("usage: leansharp --check-export <export.ndjson>");
        Console.Error.WriteLine("       leansharp --show <export.ndjson> <Name>...");
        Console.Error.WriteLine("       leansharp --show-inductive-block <export.ndjson> <InductiveMember>");
        return 2;
    }

    private static int RunGuarded(string path, Func<IResourceBudget, int> body)
    {
        if (!ResourceGuard.TryEnter(path, Console.Error, out ResourceGuardBudget? budget, out _))
            return ResourceGuard.ResourceLimitExitCode;

        try
        {
            // CheckExport.Run owns the single large reduction stack. The show commands do not
            // recurse through terms, so wrapping either path in another stack-sized thread only
            // reserves virtual address space and adds a context switch.
            return body(budget!);
        }
        catch (ResourceLimitException ex)
        {
            ResourceGuard.Report(ex, Console.Error);
            return ResourceGuard.ResourceLimitExitCode;
        }
    }
}
