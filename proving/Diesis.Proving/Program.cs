// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Cli;

namespace Diesis.Proving;

/// <summary><c>diesis</c> with the commands about compiled code. Every other command line goes to Diesis itself, unchanged.</summary>
internal static class Program
{
    // An old test that runs here has to be the first one that uses any other assembly. So that question stands in a method of its own.
    internal static int Main(string[] args) => args is [OldTestRun.Command, { } answer, { } question] ? OldTestRun.Start(answer, question) : Command(args);

    private static int Command(string[] args)
    {
        switch (args)
        {
            case ["--model", ..]:
                return ModelCommand.Run(args.AsSpan(1), Cli.Program.RunGuarded);
            case ["--propose", ..]:
                return ProposeCommand.Run(args.AsSpan(1), Cli.Program.RunGuarded);
            case ["--prove", ..]:
                return ProveCommand.Run(args.AsSpan(1), Cli.Program.RunGuarded);
            case ["--claims", ..]:
                return ClaimsCommand.Run(args.AsSpan(1), Cli.Program.RunGuarded);
            case ["--proved", ..]:
                return ProvedCommand.Run(args.AsSpan(1), Cli.Program.RunGuarded);
            case ["--changed-tests", ..]:
                return ChangedTestsCommand.Run(args.AsSpan(1), Cli.Program.RunGuarded);
            case ["--slow-tests", ..]:
                return SlowTestsCommand.Run(args.AsSpan(1), Cli.Program.RunGuarded);
        }
        int exit = Cli.Program.Main(args);
        if (exit == CheckExport.ExitUsage)
        {
            // Below what Diesis has said about its own commands.
            Console.Error.WriteLine(ModelCommand.Usage);
            Console.Error.WriteLine(ProposeCommand.Usage);
            Console.Error.WriteLine(ProveCommand.Usage);
            Console.Error.WriteLine(ClaimsCommand.Usage);
            Console.Error.WriteLine(ProvedCommand.Usage);
            Console.Error.WriteLine(SlowTestsCommand.Usage);
            Console.Error.WriteLine(ChangedTestsCommand.Usage);
        }
        return exit;
    }
}
