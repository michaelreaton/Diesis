// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.ExceptionServices;
using System.Threading;

namespace Diesis.Second;

/// <summary>What the second kernel says about a file.</summary>
public enum SecondVerdict
{
    /// <summary>Every declaration was checked and is correct.</summary>
    Accepted,

    /// <summary>A rule of Lean is broken.</summary>
    Rejected,

    /// <summary>No answer. The reason says why.</summary>
    CannotFinish,
}

/// <summary>The answer of the second kernel. Only a check makes one.</summary>
public sealed class SecondAnswer
{
    internal SecondAnswer(SecondVerdict verdict, string? declaration, string reason, string? rules, int declarations, int taken, int skipped, IReadOnlyList<string> unfolded, string? stricter)
    {
        Verdict = verdict;
        Declaration = declaration;
        Reason = reason;
        Rules = rules;
        Declarations = declarations;
        Taken = taken;
        Skipped = skipped;
        Unfolded = unfolded;
        Stricter = stricter;
    }

    /// <summary>What it says.</summary>
    public SecondVerdict Verdict { get; }

    /// <summary>The declaration at which it stopped, or null.</summary>
    public string? Declaration { get; }

    /// <summary>Why it stopped, or an empty text.</summary>
    public string Reason { get; }

    /// <summary>The version of Lean whose rules were used, such as 4.38, or null if none was chosen.</summary>
    public string? Rules { get; }

    /// <summary>How many declarations were checked.</summary>
    public int Declarations { get; }

    /// <summary>How many of these were axioms, definitions and theorems whose terms were not looked at. None, outside of our own tests.</summary>
    internal int Taken { get; }

    /// <summary>How many were unsafe or partial, which Lean's replay leaves out too.</summary>
    public int Skipped { get; }

    /// <summary>Operations on numerals the file defines in an unknown way. They were not computed but unfolded.</summary>
    public IReadOnlyList<string> Unfolded { get; }

    /// <summary>What Diesis asks of a file and Lean does not, if the file breaks it. It has no part in the verdict.</summary>
    public string? Stricter { get; }
}

/// <summary>
/// A second, small kernel for Lean 4 export files, written from Lean's own source. It shares no code
/// with the fast one.
/// </summary>
public static class SecondKernel
{
    /// <summary>Nested terms need a deep stack. When this one is used up, there is no answer.</summary>
    private const int StackBytes = 1 << 30;

    /// <summary>Checks a whole export file.</summary>
    /// <param name="file">The file, read once from its present position.</param>
    /// <param name="cancel">Ends the check without an answer.</param>
    /// <exception cref="IOException">The file could not be read to its end. That says nothing about the export, so there is no answer.</exception>
    public static SecondAnswer Check(Stream file, CancellationToken cancel = default) => Check(file, termsToo: true, cancel);

    /// <summary>For tests: a check that can leave something out. What it says then is no answer about the file.</summary>
    /// <param name="file">The file, read once from its present position.</param>
    /// <param name="termsToo">
    /// Whether the terms of axioms, definitions and theorems are checked. Without it only their names and
    /// universe parameters are, and everything about inductive types, recursors, quotients and arithmetic.
    /// </param>
    /// <param name="cancel">Ends the check without an answer.</param>
    internal static SecondAnswer Check(Stream file, bool termsToo, CancellationToken cancel = default)
    {
        ArgumentNullException.ThrowIfNull(file);
        SecondAnswer? answer = null;
        ExceptionDispatchInfo? unread = null;
        // An exception that leaves a thread ends the program, so it goes to the caller by hand.
        Thread thread = new(
            () =>
            {
                try
                {
                    answer = Answer(file, termsToo, cancel);
                }
                catch (IOException e)
                {
                    unread = ExceptionDispatchInfo.Capture(e);
                }
            },
            StackBytes);
        thread.Start();
        thread.Join();
        unread?.Throw();
        return answer!;
    }

    private static SecondAnswer Answer(Stream file, bool termsToo, CancellationToken cancel)
    {
        Run? run = null;
        Replay? replay = null;
        try
        {
            using IEnumerator<byte[]> lines = Reader.Lines(file).GetEnumerator();
            Reader.Header header = Reader.ReadHeader(lines.MoveNext() ? lines.Current : []);
            run = new Run(header.Rules, cancel.ThrowIfCancellationRequested);
            Reader read = Reader.Read(Rest(lines), run.Terms, header, run.Pause);
            if (header.MayRunNativeCode)
            {
                NativeReduction.CannotBeNeeded(read.Constants.Values, run.Terms, header.Lean, run.Pause);
            }

            replay = new Replay(run, read.Constants, termsToo, read.Stricter);
            run.Terms.Keeping = false;
            replay.All();
            return run.Known.Doubt is { } doubt ? Say(SecondVerdict.CannotFinish, doubt) : Say(SecondVerdict.Accepted, "");
        }
        catch (RefusedException e)
        {
            return Say(SecondVerdict.Rejected, e.Message);
        }
        catch (CannotFinishException e)
        {
            return Say(SecondVerdict.CannotFinish, e.Message);
        }
        catch (OperationCanceledException)
        {
            return Say(SecondVerdict.CannotFinish, "stopped by the caller");
        }
        catch (InsufficientExecutionStackException)
        {
            return Say(SecondVerdict.CannotFinish, "terms nested too deeply for its stack");
        }
        catch (Exception e) when (e is NullReferenceException or IndexOutOfRangeException or ArgumentException
            or InvalidCastException or InvalidOperationException or OverflowException or OutOfMemoryException)
        {
            return Say(SecondVerdict.CannotFinish, "a fault of its own: " + e.GetType().Name + ": " + e.Message);
        }

        SecondAnswer Say(SecondVerdict verdict, string reason) => new(
            verdict,
            verdict == SecondVerdict.Accepted ? null : replay?.Current?.ToString(),
            reason,
            run is null ? null : "4." + run.Rules,
            replay?.Done ?? 0,
            replay?.Taken ?? 0,
            replay?.Skipped ?? 0,
            [.. run?.Known.Unverified ?? []],
            replay?.Stricter);
    }

    private static IEnumerable<byte[]> Rest(IEnumerator<byte[]> lines)
    {
        while (lines.MoveNext())
        {
            yield return lines.Current;
        }
    }
}
