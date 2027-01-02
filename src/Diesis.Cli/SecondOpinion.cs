// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.IO;
using System.Threading;
using Diesis.Load;
using Diesis.Second;

namespace Diesis.Cli;

/// <summary>
/// Asks a second kernel about a file on which the first one has a verdict, and says what follows:
/// the verdict stands if both agree, and there is none if they do not (docs/second.md).
/// </summary>
/// <remarks>
/// The second kernel is slow and shares nothing with the first. It may take a stated processor time, the same
/// for every file, so everybody knows the longest wait for a second opinion. Whatever is not checked twice is
/// reported as such.
/// </remarks>
internal static class SecondOpinion
{
    /// <summary>The limit that is used unless another is asked for, in seconds. It is enough for most projects, see docs/second.md.</summary>
    public const int UsualLimit = 10;

    /// <summary>
    /// How much of a file the second kernel checks in a second at best, measured with real proofs. If the file is too
    /// large for the limit, it is not asked. A wrong figure only means that it is asked in vain or not at all, and the
    /// report says so.
    /// </summary>
    private const double BytesPerSecond = 4e6;

    /// <summary>Reads a limit: <c>off</c>, <c>all</c> or a whole number of seconds such as <c>10s</c>. Null if it is none of them.</summary>
    public static double? ParseLimit(string text) => text switch
    {
        "off" => 0,
        "all" => double.PositiveInfinity,
        _ => int.TryParse(text.EndsWith('s') ? text[..^1] : text, NumberStyles.None, CultureInfo.InvariantCulture, out int seconds)
            ? seconds
            : null,
    };

    /// <summary>What tells whether a file was written to: its size and the time of the last change. Null if there is none.</summary>
    public static (long Size, DateTime Written)? Stamp(string path)
    {
        if (!File.Exists(path))
        {
            return null;
        }

        // The size and the time of a link are its own.
        FileInfo file = new(path);
        return (file.LinkTarget is null ? file : file.ResolveLinkTarget(returnFinalTarget: true)) is FileInfo { Exists: true } named
            ? (named.Length, named.LastWriteTimeUtc)
            : null;
    }

    /// <summary>The verdict of both kernels together.</summary>
    /// <param name="path">The file, which is read again.</param>
    /// <param name="before">Its stamp from before the first kernel read it. A file that changed since is not the one it judged.</param>
    /// <param name="exit">The verdict of the first kernel. Only an acceptance or a rejection can be confirmed.</param>
    /// <param name="line">How the report states it.</param>
    /// <param name="seconds">How much processor time the second kernel may take.</param>
    /// <param name="host">Where the report goes, and who may stop the check.</param>
    /// <param name="ownRule">The reason of the first kernel, if it refused the file for a rule that Lean does not have.</param>
    public static (int Exit, string Line) Join(string path, (long Size, DateTime Written)? before, int exit, string line, double seconds, CheckHost host, string? ownRule = null)
        => Join(() => CompressedExport.Open(path), before is { } file && seconds > 0 ? LengthOf(path, file.Size) : 0, () => before is not null && Stamp(path) == before, exit, line, seconds, host, ownRule);

    // Of a compressed file it is the text that takes the time. A file that cannot be opened any more is reported where the second kernel opens it.
    private static long LengthOf(string path, long size)
    {
        try
        {
            return CompressedExport.LengthOf(path);
        }
        catch (Exception e) when (e is IOException or UnauthorizedAccessException)
        {
            return size;
        }
    }

    /// <summary>The same for a text that may be in memory.</summary>
    /// <param name="open">Opens the text at its beginning.</param>
    /// <param name="size">Its length in bytes.</param>
    /// <param name="isUnchanged">Whether it still is what the first kernel judged.</param>
    public static (int Exit, string Line) Join(Func<Stream> open, long size, Func<bool> isUnchanged, int exit, string line, double seconds, CheckHost host, string? ownRule = null)
    {
        if (seconds <= 0 || exit is not (CheckExport.ExitAccepted or CheckExport.ExitRejected))
        {
            return (exit, line);
        }

        // From here on, whatever the first kernel or an earlier check in this process has used.
        TimeSpan start = host.ProcessorTime;
        string limit = string.Create(CultureInfo.InvariantCulture, $"{seconds:0.##} s");
        const string Changed = "was not used, because the file was changed during the check";
        if (!isUnchanged())
        {
            return None(Changed);
        }

        if (size / BytesPerSecond > seconds)
        {
            return None($"was not asked, because a file of this size would take it longer than {limit}");
        }

        host.First(Spoken(line), double.IsFinite(seconds) ? "at most " + limit : "without a limit");
        SecondAnswer answer;
        try
        {
            using CancellationTokenSource stop = new();
            Timer watch = new(
                _ =>
                {
                    if (host.Stop is { Requested: true } || (host.ProcessorTime - start).TotalSeconds > seconds)
                    {
                        stop.Cancel();
                    }
                },
                null, 10, 10);
            try
            {
                using Stream file = open();
                answer = SecondKernel.Check(file, cancel: stop.Token);
            }
            finally
            {
                // Waits for a tick that is still running. Dispose does not, and that tick would then use what is gone.
                watch.DisposeAsync().AsTask().Wait();
            }

            host.ThrowIfStopped();
            if (!isUnchanged())
            {
                return None(Changed);
            }

            if (stop.IsCancellationRequested && answer.Verdict == SecondVerdict.CannotFinish)
            {
                return None($"was stopped after {limit}");
            }
        }
        catch (Exception e) when (e is IOException or UnauthorizedAccessException or OutOfMemoryException)
        {
            return None("could not run: " + e.Message);
        }

        string said = answer.Declaration is null ? answer.Reason : $"{answer.Declaration}: {answer.Reason}";
        bool accepted = exit == CheckExport.ExitAccepted;
        switch (answer.Verdict)
        {
            case SecondVerdict.CannotFinish:
                return None($"came to no verdict: {said}");
            case SecondVerdict.Accepted when accepted:
                host.Second(true, "accepted too: a second kernel, written apart from the first, " + (answer.Declarations == 0
                    ? "found no declaration either"
                    : string.Create(CultureInfo.InvariantCulture, $"checked all {answer.Declarations:N0} declarations")));
                return (exit, line);
            case SecondVerdict.Rejected when !accepted:
                host.Second(true, $"rejected too: {said}");
                return (exit, line);
            case SecondVerdict.Accepted when (ownRule ?? answer.Stricter) is { } rule:
                host.Second(false, $"none, this verdict was not checked twice. Lean allows this file, but Diesis asks more of one: {rule}");
                return (exit, line);
            default:
                host.Second(false, "the two kernels of Diesis do not agree:");
                host.Out.WriteLine($"  first     {Spoken(line)}");
                host.Out.WriteLine($"  second    {(accepted ? "rejected: " + said : "accepted: " + CheckExport.WhatWasChecked(answer.Declarations))}");
                host.Out.WriteLine("  One of them has a fault, so there is no verdict on this file. Please report it with the file:");
                host.Out.WriteLine("  https://github.com/michaelreaton/Diesis/issues");
                host.Disagreement(answer.Declaration, accepted
                    ? $"The two kernels of Diesis do not agree. The first accepts the file, the second rejects it: {said}"
                    : "The two kernels of Diesis do not agree. The first rejects the file, the second accepts it.");
                return (CheckExport.ExitDeclined, "VERDICT   declined: the two kernels of Diesis do not agree");
        }

        (int, string) None(string why)
        {
            host.Second(false, $"none, this verdict was not checked twice. The second kernel {why}");
            return (exit, line);
        }
    }

    /// <summary>A line of the report without the word it begins with.</summary>
    private static string Spoken(string line) =>
        line.StartsWith("VERDICT ", StringComparison.Ordinal) ? line["VERDICT ".Length..].TrimStart() : line;
}
