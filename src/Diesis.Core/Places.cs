// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
#if DIESIS_PLACES
using System.Threading;
#else
using System.Diagnostics;
#endif

namespace Diesis;

/// <summary>
/// The place in the file of the latest constant that a kept answer has read.
/// </summary>
/// <remarks>
/// <para>
/// An answer is given again only within a session, and a session goes on only with a check that sees
/// every constant its earlier ones could see, or with one whose terms lead to earlier constants only
/// (<c>ValueChecker.PrepareSession</c>). Either way whatever an answer has read is still visible
/// (<c>kept_in_order</c> and <c>kept_any_place</c> in proofs/reuse), so the kernel does not note
/// what that was.
/// </para>
/// <para>
/// With <c>-p:DiesisPlaces=true</c> it notes the place with every answer, as it did up to version
/// 1.7, and compares it whenever one is given again. Without that the entries keep their room for a
/// place and nothing is noted there: smaller entries save no work. It also looks up the constants of a compiled
/// match again for every check, and compares them with what the shipped kernel takes for granted.
/// <see cref="Unseen"/> counts where the two disagree: for a declaration there must be nothing to count.
/// Only where a session may go back a kept answer can be refused for its place, as that is noted for
/// more than was read. <see cref="Again"/> counts what was found once more because of that.
/// </para>
/// </remarks>
internal static class Places
{
#if DIESIS_PLACES
    private static long _unseen;

    /// <summary>How often the shipped kernel would have given an answer that did not hold any more, for
    /// all that is noted.</summary>
    internal static long Unseen => Volatile.Read(ref _unseen);

    /// <summary>Called each time, with the place that was read and the bound of the check.</summary>
    internal static Action<int, int>? OnUnseen { get; set; }

    internal static bool Seen(int latest, int visibleBelow)
    {
        if (latest < visibleBelow) return true;
        Differs(latest, visibleBelow);
        return false;
    }

    private static long _again, _changed;

    /// <summary>How often a type was found although one was kept, since that one was refused.</summary>
    internal static long Again => Volatile.Read(ref _again);

    /// <summary>How often it had another number than the one kept. That may still be the same type, in the
    /// words of a renamed copy.</summary>
    internal static long Changed => Volatile.Read(ref _changed);

    internal static void FoundAgain(uint kept, uint found)
    {
        Interlocked.Increment(ref _again);
        if (kept != found) Interlocked.Increment(ref _changed);
    }

    internal static void Differs(int latest, int visibleBelow)
    {
        Interlocked.Increment(ref _unseen);
        OnUnseen?.Invoke(latest, visibleBelow);
    }
#else
    internal static bool Seen(int latest, int visibleBelow) => true;
#endif
}

internal sealed partial class ValueChecker
{
#if DIESIS_PLACES
    // The latest place that the judgment being made has read so far, and whether it has met an
    // absent constant.
    private int _subtreeMaxOrder = -1;
    private bool _absentRead;
#else
    private static int _subtreeMaxOrder { get => -1; set { } }
    // What an absent constant has led to is as good as anything else until the declaration ends,
    // for what is visible does not change before. Then _absentMet ends the session.
    private static bool _absentRead { get => false; set { } }
#endif

    // Every constant that this session can have found has an earlier place than this.
    private int _seenBelow;

    // Whether a check with this bound sees every constant that this session can have found. That is
    // what lets its answers stand.
    private bool SeesWhatWasSeen(int visibleBelow) => visibleBelow >= _seenBelow;

    // The end of the environment and not the bound itself, which is no place when all is visible.
    private void NoteView(int visibleBelow)
    {
        _seenBelow = Math.Max(_seenBelow, Math.Min(visibleBelow, _env.NextOrder));
#if DIESIS_PLACES
        base.MayGoBack = AnyPlaceNow;
#endif
    }

#if DIESIS_PLACES
    // Goes on, so that the places of the answers decide, and tests can see that they do.
    private static bool MayGoOn(int visibleBelow) => true;

    // The stamp from which on the shipped kernel would not look again.
    private long _sessionLookupsFrom = 1;
    private bool StandsInSession(long stamp) => stamp >= _sessionLookupsFrom;

    private void BeginLookups(bool again)
    {
        _lookupsFrom++;
        if (again) _sessionLookupsFrom = _lookupsFrom;
    }
#else
    private bool MayGoOn(int visibleBelow) => SeesWhatWasSeen(visibleBelow);

    private void BeginLookups(bool again)
    {
        if (again) _lookupsFrom++;
    }
#endif

    private void LookAgain() => BeginLookups(again: true);

    // Whether this check may see all that a kept answer has read.
#if DIESIS_PLACES
    // Where a session may go back, a place that is noted says no more than that nothing later was
    // read: a list of arguments has one place for all of them, also when only the first are used
    // again. So there the answer is found once more, and Places.FoundAgain compares the two.
    private bool Sees(int latest) => latest < _visibleBelow || (!AnyPlaceNow && Places.Seen(latest, _visibleBelow));
#if DIESIS_V5
    private bool AnyPlaceNow => AnyPlace;
#else
    private static bool AnyPlaceNow => false;
#endif
#if DIESIS_GRAPH
    private bool Sees(in Closure entry) => Sees(entry.MaxOrder);
#endif
#else
    // By reference, so that a caller does not read the field for nothing: such a read is a test for null.
    private static bool Sees(in int latest) => true;
#if DIESIS_GRAPH

    // The place of a field is a test for null too where the entry has just been looked up again.
    private static bool Sees(in Closure entry) => true;
#endif
#endif

#if DIESIS_PLACES
    private void NoteRead(int place)
    {
        if (place > _subtreeMaxOrder) _subtreeMaxOrder = place;
    }
#else
    [Conditional("DIESIS_PLACES")]
    private static void NoteRead(int place) { }
#endif
}

internal partial class ValueStore
{
    // The same for the answers that the store looks up itself.
#if DIESIS_PLACES
    internal bool MayGoBack { get; set; }

    private bool Sees(int latest, int visibleBelow)
        => latest < visibleBelow || (!MayGoBack && Places.Seen(latest, visibleBelow));
#else
    private static bool Sees(int latest, int visibleBelow) => Places.Seen(latest, visibleBelow);
#endif
}
