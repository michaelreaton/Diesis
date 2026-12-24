// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// The full check of <c>--check-export</c> for a command that has its own report to give about a
/// file the kernel accepted.
/// </summary>
internal static class QuietCheck
{
    /// <summary>
    /// Checks the file and, if every declaration was accepted, calls <paramref name="then"/> with
    /// it. The check's own report is long. It is held back, and shown in full unless the kernel
    /// accepted the file.
    /// </summary>
    /// <returns>The exit status of the check.</returns>
    public static int Run(string path, int jobs, long? memoryLimit, Action<ExportFile, TypeChecker, IResourceBudget?> then)
    {
        TextWriter output = Console.Out;
        using var held = new StringWriter { NewLine = output.NewLine };
        bool accepted = false;
        Console.SetOut(held);
        CheckExport.WhenAccepted = (file, checker, budget) =>
        {
            accepted = true;
            then(file, checker, budget);
        };
        try
        {
            return CheckExport.RunCli(path, null, jobs, memoryLimit);
        }
        finally
        {
            CheckExport.WhenAccepted = null;
            Console.SetOut(output);
            // Nor when the report failed after that: the kernel's verdict is not this run's.
            if (!accepted) output.Write(held.ToString());
        }
    }
}
