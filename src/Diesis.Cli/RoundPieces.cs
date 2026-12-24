// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Threading;

namespace Diesis.Cli;

/// <summary>
/// Hands out the declarations of one round to its threads, each exactly once.
/// </summary>
/// <remarks>
/// <para>
/// Declarations that lie together share terms, and what one thread found about them another
/// finds again. So a thread takes its whole share of what is left (<see
/// cref="CheckExport.TryClaimRange"/>), and the file is cut as rarely as the end of the round
/// allows. How long a piece takes is not known before. In the last round, which holds most of a
/// large file, a thread with nothing left takes the back half of the longest piece still open,
/// so none waits while another has more than the declaration it is checking. The rounds before
/// it are short: there the thread would begin again on terms the other knows, for less time
/// than it saves.
/// </para>
/// <para>
/// A piece is one 64-bit word, its first index above its end. It changes only by a
/// compare-and-exchange or, while it is empty, by the thread it belongs to. An index leaves a
/// piece once and never comes back to it, so a word seen twice stands for the same indices,
/// and no index is handed out twice or lost.
/// </para>
/// <para>
/// A thread goes through a piece from its first index up and takes another only when it has
/// finished. So whatever lies before an index in its piece is checked before it by one thread.
/// For the earliest invalid declaration of a round these are valid ones, and so are all that
/// lie in pieces before it. Their checks end: it is reached whatever later checks do.
/// </para>
/// </remarks>
internal sealed class RoundPieces(int count, int threads, int maxPiece, bool wholeShares, bool halve)
{
    // The work up to and with each index, where it is known: it never falls from one to the next.
    private readonly uint[]? _work;

    /// <summary>
    /// For the last round: each thread begins with a share of its own, one after the other and
    /// each with about the same work, and a thread that has finished takes the back half of the
    /// piece with the most work left. So the file is cut once for each thread and then only
    /// where one is late.
    /// </summary>
    /// <param name="work">For each index an estimate of the work up to and with it, not falling.</param>
    /// <param name="threads">The number of threads.</param>
    public RoundPieces(uint[] work, int threads) : this(work.Length, threads, int.MaxValue, wholeShares: true, halve: true)
    {
        _work = work;
        int start = 0;
        for (int t = 0; t < threads; t++)
        {
            int end = work.Length;
            if (t < threads - 1 && start < end)
            {
                long upTo = (long)work[end - 1] * (t + 1) / threads;
                end = start + FirstPast(work.AsSpan(start), upTo);
            }

            Piece(t) = Pack(start, end);
            start = end;
        }

        _next = work.Length;
    }

    // How many of these, from the first, do not reach past this much work.
    private static int FirstPast(ReadOnlySpan<uint> work, long upTo)
    {
        int low = 0, high = work.Length;
        while (low < high)
        {
            int middle = (int)(((uint)low + (uint)high) >> 1);
            if (work[middle] <= upTo) low = middle + 1;
            else high = middle;
        }

        return low;
    }

    // One piece to a cache line, since its thread writes it for every declaration.
    private const int Spacing = 16;
    private readonly long[] _pieces = new long[checked((threads + 1) * Spacing)];
    private int _next;

    private ref long Piece(int thread) => ref _pieces[(thread + 1) * Spacing];

    private static long Pack(int start, int end) => ((long)start << 32) | (uint)end;

    /// <summary>The next index for this thread, or false when nothing is left for it to take.</summary>
    public bool TryTake(int thread, out int index)
    {
        ref long own = ref Piece(thread);
        while (true)
        {
            long seen = Volatile.Read(ref own);
            index = (int)(seen >> 32);
            int end = (int)seen;
            if (index < end)
            {
                if (Interlocked.CompareExchange(ref own, Pack(index + 1, end), seen) == seen) return true;
                continue;
            }

            if (!CheckExport.TryClaimRange(ref _next, count, threads, maxPiece, out index, out end, wholeShares ? 1 : 4)
                && !(halve && TryTakeHalf(out index, out end)))
                return false;
            Volatile.Write(ref own, Pack(index + 1, end));
            return true;
        }
    }

    // What another thread is just taking is that thread's to check, and is not found here.
    private bool TryTakeHalf(out int start, out int end)
    {
        while (true)
        {
            if (_work is not null) return TryTakeHalfOfTheWork(_work, out start, out end);
            int longest = 0, from = 0;
            long seen = 0;
            for (int t = 0; t < threads; t++)
            {
                long piece = Volatile.Read(ref Piece(t));
                int length = (int)piece - (int)(piece >> 32);
                if (length > longest) (longest, from, seen) = (length, t, piece);
            }

            int first = (int)(seen >> 32);
            start = first + longest / 2;
            end = (int)seen;
            if (longest == 0) return false;
            if (Interlocked.CompareExchange(ref Piece(from), Pack(first, start), seen) == seen) return true;
        }
    }

    private bool TryTakeHalfOfTheWork(uint[] work, out int start, out int end)
    {
        while (true)
        {
            long most = -1, seen = 0;
            int from = 0;
            for (int t = 0; t < threads; t++)
            {
                long piece = Volatile.Read(ref Piece(t));
                int first = (int)(piece >> 32), last = (int)piece - 1;
                if (first > last) continue;
                long left = work[last] - (long)(first == 0 ? 0 : work[first - 1]);
                if (left > most) (most, from, seen) = (left, t, piece);
            }

            start = end = 0;
            if (most < 0) return false;

            // The thread keeps what lies in the front half. That can be nothing, and what is
            // taken is one index at least.
            int begin = (int)(seen >> 32);
            end = (int)seen;
            long half = (begin == 0 ? 0 : work[begin - 1]) + most / 2;
            start = begin + FirstPast(work.AsSpan(begin, end - begin - 1), half);
            if (Interlocked.CompareExchange(ref Piece(from), Pack(begin, start), seen) == seen) return true;
        }
    }
}
