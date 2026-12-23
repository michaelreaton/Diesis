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
}
