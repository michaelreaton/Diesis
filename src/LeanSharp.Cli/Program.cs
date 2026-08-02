using System;
using System.Threading;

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
    /// <summary>
    /// Stack for the thread the check runs on.
    /// </summary>
    /// <remarks>
    /// Reduction nests on the CLR stack — <c>Whnf</c> calls iota, which reduces the major premise
    /// by calling <c>Whnf</c> — and the depth is a property of the term, not of the loop. On the
    /// default stack the full `Lean` environment reached 179,316 frames and killed the process:
    /// no verdict, no diagnostic, and the other 163,395 declarations lost with it.
    ///
    /// The kernel now refuses at <see cref="TypeChecker.MaxWhnfDepth"/> and reports EXHAUSTED,
    /// which is the sound answer. This stack exists so that limit is the one that binds. Setting
    /// it here rather than in the PE header keeps it visible and keeps it applying to the AOT
    /// build as well.
    /// </remarks>
    private const int CheckStackBytes = 256 * 1024 * 1024;

    public static int Main(string[] args)
    {
        if (args.Length > 1 && args[0] == "--check-export")
            return OnDeepStack(() => CheckExport.Run(args[1], reportTop: 10));

        if (args.Length > 2 && args[0] == "--show")
            return OnDeepStack(() => ShowConstant.Run(args[1], args[2..]));

        if (args.Length == 3 && args[0] == "--show-inductive-block")
            return OnDeepStack(() => ShowInductiveBlock.Run(args[1], args[2]));

        Console.Error.WriteLine("usage: leansharp --check-export <export.ndjson>");
        Console.Error.WriteLine("       leansharp --show <export.ndjson> <Name>...");
        Console.Error.WriteLine("       leansharp --show-inductive-block <export.ndjson> <InductiveMember>");
        return 2;
    }

    /// <summary>Runs <paramref name="body"/> on a thread with a stack sized for reduction.</summary>
    private static int OnDeepStack(Func<int> body)
    {
        int result = 2;
        var t = new Thread(() => result = body(), CheckStackBytes);
        t.Start();
        t.Join();
        return result;
    }
}
