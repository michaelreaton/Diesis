// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics;
using System.IO;
using System.Threading;

namespace Diesis.Largo;

/// <summary>Reads files that lean4export has written, and checks them. The exit status is 0 for accepted, 1 for rejected and 2 for declined, the greatest one if there is more than one file.</summary>
public static class Program
{
    private const string Usage = """
        usage: Diesis.Largo.Checker [--declarations N] [--without-rules] [--why] [--trace] [--trees] FILE...

          --declarations N   stop after so many declarations, the basic ones counted
          --without-rules    let the interpreter check every declaration alone
          --why              tell how many declarations the rules answered for, and why not the others
          --trace            tell on the way how far it is, and which declarations the rules did not answer for
          --trees            the files hold trees, not what lean4export writes
        """;

    public static int Main(string[] arguments)
    {
        int status = 64;
        // A name or a level in a file can stand in others very often, and the reader calls itself for each.
        var thread = new Thread(() => status = Run(arguments), 1 << 30);
        thread.Start();
        thread.Join();
        return status;
    }

    private static int Run(string[] arguments)
    {
        int status = 0;
        int declarations = int.MaxValue;
        bool trees = false, rules = true, why = false, trace = false;
        int files = 0;
        for (int i = 0; i < arguments.Length; i++)
        {
            if (arguments[i] == "--declarations" && i + 1 < arguments.Length) declarations = int.Parse(arguments[++i]);
            else if (arguments[i] == "--trees") trees = true;
            else if (arguments[i] == "--without-rules") rules = false;
            else if (arguments[i] == "--why") why = true;
            else if (arguments[i] == "--trace") trace = true;
            else
            {
                files++;
                long begin = Stopwatch.GetTimestamp();
                var checker = new Checker(AppContext.BaseDirectory) { MostDeclarations = declarations, UseRules = rules, Trace = trace };
                Verdict verdict = checker.Check(arguments[i], trees);
                Console.WriteLine($"{Path.GetFileName(arguments[i])}\t{verdict.ToString().ToLowerInvariant()}\t{checker.Declarations} declarations\t{checker.Cells} cells\t{Stopwatch.GetElapsedTime(begin).TotalMilliseconds:F0} ms\t{checker.Reason}");
                if (why && checker.Answers != null)
                {
                    Console.WriteLine($"  {checker.Answers.Answered} of {checker.Accepted} declarations with answers of the rules, {Environment.CpuUsage.TotalTime.TotalSeconds:F2} s of processor time, {Process.GetCurrentProcess().PeakWorkingSet64 >> 20} MiB");
                    foreach (var (reason, times) in checker.Answers.Refused) Console.WriteLine($"  {times} without: {reason}");
                }
                status = Math.Max(status, (int)verdict);
            }
        }
        if (files > 0) return status;
        Console.Error.WriteLine(Usage);
        return 64;
    }
}
