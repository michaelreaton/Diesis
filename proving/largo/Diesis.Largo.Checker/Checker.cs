// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;

namespace Diesis.Largo;

public enum Verdict
{
    Accepted,
    Rejected,
    Declined,
}

/// <summary>Gives the declarations of a file to a <see cref="Machine"/>, one after the other. Nothing is proved about this class. It says "accepted" only with an <see cref="Acceptance"/> for all declarations of the file, and that comes from the machine.</summary>
/// <param name="folder">Where <c>prelude.trees</c> is: what comes before every file, and the values that some checks compare with. It is checked like any other data.</param>
public sealed class Checker(string folder)
{
    /// <summary>The machine forgets what its functions have given when it remembers more than this after a declaration. That changes no answer, only the time and the memory.</summary>
    public int MostAnswers { get; init; } = 8_000_000;

    /// <summary>Whether the rules answer what the check asks about types, where they can.</summary>
    public bool UseRules { get; init; } = true;

    /// <summary>Whether to tell on the way how far it is.</summary>
    public bool Trace { get; init; }

    public Answers? Answers { get; private set; }

    public int MostDeclarations { get; init; } = int.MaxValue;

    /// <summary>A file whose values need more cells than this is declined.</summary>
    public int MostCells { get; init; } = Trees.MostCells;

    /// <summary>A declaration for which the search needs more new terms is for the interpreter alone.</summary>
    public int MostTerms { get; init; } = Steps.MostTerms;

    /// <summary>How many declarations the file has. The basic ones that come before every file are not counted.</summary>
    public int Declarations { get; private set; }

    /// <summary>How many declarations the check has accepted, with the basic ones. An accepted <c>sorryAx</c> is counted here, but the machine does not store it.</summary>
    public int Accepted { get; private set; }

    /// <summary>How many cells the values of the machine take, with those of the file.</summary>
    public int Cells { get; private set; }

    public string Reason { get; private set; } = "";

    /// <summary>Is there only for an accepted file.</summary>
    public Acceptance? Acceptance { get; private set; }

    /// <summary>Checks one file. Every file gets a machine and counts of its own.</summary>
    public Verdict Check(string path, bool holdsTrees = false)
    {
        (Declarations, Accepted, Cells, Reason, Acceptance, Answers) = (0, 0, 0, "", null, null);
        Verdict refusal = Verdict.Declined;
        var machine = new Diesis.Rules.Rules();
        try
        {
            Acceptance = CheckAll(machine, path, holdsTrees);
            if (Declarations == 0) Reason = "The file has no declaration.";
        }
        catch (RejectedException error)
        {
            (refusal, Reason) = (Verdict.Rejected, error.Message);
        }
        catch (Exception error) when (error is DeclinedException or OutOfMemoryException || IsRefusal(error))
        {
            Reason = error.Message;
            if (Trace)
            {
                string at = "";
                try { at = Answers?.At() ?? ""; }
                catch (Exception stop) when (IsRefusal(stop)) { }
                Console.WriteLine($"  stopped at {at} {error}");
            }
        }
        Cells = machine.Cells();
        // The one place that says "accepted".
        return Acceptance?.Declarations == Declarations ? Verdict.Accepted : refusal;
    }

    /// <summary>What the machine throws if something does not fit. A tree that has another shape than the program expects can also lead to a place that is not there, and the search to a thing that it does not know.</summary>
    private static bool IsRefusal(Exception error) => error is InvalidOperationException or ArgumentException or OverflowException or IndexOutOfRangeException or NullReferenceException or System.Collections.Generic.KeyNotFoundException;

    /// <summary>What the machine says about the declarations of the file. Every other answer is an exception.</summary>
    private Acceptance CheckAll(Diesis.Rules.Rules machine, string path, bool holdsTrees)
    {
        var trees = new Trees(machine, MostCells);
        var order = new DeclarationOrder(trees);
        (int? pins, List<int> declarations) = TreeFile.Read(trees, holdsTrees ? path : Path.Combine(folder, "prelude.trees"));
        // These, as they were read, are what the answer is about. The order is only for the check.
        int[] file = holdsTrees ? [.. declarations] : [.. ExportFile.Read(trees, path)];
        Declarations = file.Length;
        if (!holdsTrees) declarations = order.Prepare(declarations, file);
        machine.UsePins(pins ?? trees.List([]));
        Answers answers = Answers = new Answers(machine, new Trees(machine, MostCells) { GivesParts = true }, MostTerms) { Trace = Trace ? Console.Out : null };
        for (int i = 0; i < declarations.Count; i++)
        {
            if (Accepted >= MostDeclarations) throw new DeclinedException("stopped after as many declarations as asked for");
            if (Trace && i % 20000 == 0) Console.WriteLine($"  at {i} of {declarations.Count}: {Environment.CpuUsage.TotalTime.TotalSeconds:F0} s, {Environment.WorkingSet >> 20} MiB, {machine.Cells()} cells");
            if (UseRules && answers.TryDeclare(declarations[i]))
            {
                Accepted++;
                if (machine.Answers() > MostAnswers) machine.Forget();
                continue;
            }
            int refusal;
            try
            {
                refusal = answers.Declare(declarations[i]);
            }
            catch (Exception stop) when (IsRefusal(stop) && machine.HasNoRule())
            {
                // Two questions of con-leche have no program, because their answer only chooses between two refusals. What they are about is in the first values.
                string place = $"declaration {i + 1} of {declarations.Count}, with the basic ones";
                bool isProjection = machine.ValueAtWork(0) == Trees.SmallNumber(0);
                throw isProjection
                    ? Refused($"a projection in {place}", order.IsProjectionDeclined(machine.ValueAtWork(4), machine.ValueAtWork(3), machine.ValueAtWork(2), machine.ValueAtWork(1)))
                    : Refused($"an unknown constant in {place}", order.IsUnknownDeclined(machine.ValueAtWork(0), machine.ValueAtWork(1)));
            }
            if (refusal != 0) throw Refused($"declaration {i + 1} of {declarations.Count}, with the basic ones", trees.Tag(refusal) != 1);
            Accepted++;
            if (machine.Answers() > MostAnswers) machine.Forget();

            Exception Refused(string reason, bool isDeclined) => isDeclined && !order.UsesUndeclaredSorry(declarations, i) && !order.DeclaresQuotientsTwice(file) ? new DeclinedException(reason) : new RejectedException(reason);
        }
        if (!holdsTrees && new FileNames(trees).Fault(file, declarations) is { } fault) throw new RejectedException(fault);
        return Acceptance.Of(machine, file);
    }
}
