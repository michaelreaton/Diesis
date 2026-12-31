// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
using System.Threading;

namespace Diesis;

/// <summary>
/// Names every loaded term by the first one that differs from it only by an order-preserving
/// renaming of loose variables, in one pass over the terms.
/// </summary>
/// <remarks>
/// <para>
/// A term's number is its representative. A closed term is its own. Which loose variables a term
/// reads is not said here but in <see cref="Node.Reads"/>, up to the 63rd. The top bit is set in the
/// number of a representative that a later term is named by.
/// </para>
/// <para>
/// A term that reads a later variable is looked at again after the others of its block. If all its
/// parts have names and it reads no more than 63 variables, it gets one too: <see cref="WideNames"/>
/// holds its exact variables and its representative, and its number says where, with
/// <see cref="Named"/>. It is compared by the same rule as any other term, with the others in their
/// places and with the far ones in a smaller table, so it meets the copies of it that read near
/// variables only. About all other far terms nothing is claimed: their number is
/// <see cref="Named"/> alone.
/// </para>
/// <para>
/// Two parts of a term are described by their representatives and by the ranks of their
/// variables among those of the whole term, which one bit extract gives. Terms get one
/// representative only where all of this, and every other field, is equal. By induction such
/// terms are equal up to a renaming that keeps the order, so with the same captured values, taken
/// in order, they are the same term.
/// </para>
/// <para>
/// The name written at a binder is not compared, as it is not part of a term's identity in
/// <see cref="ExprArena"/> either: no rule reads it, and which variable is meant is said by an
/// index alone. The binder annotation is compared, because it is part of that identity.
/// </para>
/// <para>
/// Where a term is looked for depends on the representatives of its parts alone, so a place that
/// is still free says without another look that no earlier term has this one's parts. That is so
/// for most new terms. A place that is taken holds a term and nothing else, and the two are
/// compared.
/// </para>
/// <para>
/// No entry gives way to another. If one did, the next copy of its term would get a name of its
/// own, and every term above the two would be split in two as well. That adds up over a large
/// file until the names do more harm than good.
/// </para>
/// <para>
/// Children precede their parents in the loaded array, so each number is made before it is read.
/// </para>
/// </remarks>
internal static class ShapeNumbers
{
    /// <summary>Set in the number of a term that a later one is named by.</summary>
    internal const uint Repeated = 1U << 31;

    internal const uint Name = Repeated - 1;

    /// <summary>
    /// Set in the number of a term that reads a variable past the 63rd: the rest is a place in
    /// <see cref="WideNames"/>, or zero when nothing is claimed about the term. Files with so many
    /// terms that an id could have this bit are not numbered.
    /// </summary>
    internal const uint Named = 1U << 30;

    private const uint WidePlace = Named - 1;

    // The name of a bare variable. No term has this id, as an array of nodes holds fewer.
    internal const uint BareVar = Named - 1;

    // How many more places a term may look at after its first. A projection has so many of its own. The
    // applications and binders of a block have as many for each term, but all of them together: whoever comes
    // after they are used up names itself. The places of parts never come near it with a table that has more
    // places than entries. A file made to collide costs no more than this.
    private const int MostSteps = 64;

    private const int MostSlots = 1 << 28;

    // How many terms are numbered at a time.
    private const int Block = 1 << 15;

    // The most places in a row that a far term looks at, in each of the two tables. Few need more than
    // one, and to find a copy further on costs more than it saves.
    private const int WideSteps = 16;

    // From one place to the next that is tried. An odd number leads to all of them.
    private const uint Stride = 0x2545F49;

    /// <summary>The most terms that can be numbered. The last id of all stands for a bare variable.</summary>
    internal const int MostTerms = (int)BareVar / TermNodes.Step;

    internal static int SlotsFor(int terms) => (int)Math.Min(BitOperations.RoundUpToPowerOf2((uint)terms), MostSlots);
    internal static bool IsSupported => Bmi2.X64.IsSupported && Sse42.X64.IsSupported;
    /// <summary>The most that <see cref="Number"/> holds at once, for so many terms.</summary>
    /// <remarks>But for the names of far terms, which take room as they come. Without it they get none.</remarks>
    internal static long BytesFor(int terms) => terms * ((long)sizeof(ushort) * TermNodes.Step) + SlotsFor(terms) * 11L;

    // Where the terms named so far are found again: two places for each slot asked for. Term zero has
    // no parts and is never entered, so it marks a free place.
    private sealed class Known
    {
        // Applications have Count places of their own, after Others places for all other terms. So
        // whatever an application finds at a place is one too.
        internal readonly uint[] Places;
        internal readonly int Count, Others;

        // The names of the terms past the 63rd variable, and the places of those that are the first
        // ones of their kind. There are far fewer than other terms.
        internal readonly WideNames Wide = new();
        internal uint[] WidePlaces = [];

        // Such terms of the block being numbered, in their order.
        internal readonly uint[] FarTerms = new uint[Block];

        internal Known(int slots)
        {
            Count = Math.Max(slots * 2, 2);
            Others = Math.Max(slots / 2, 2);
            Places = LargePages.Allocate<uint>(Count + Others);
        }

        internal void Discard()
        {
            LargePages.Discard(WidePlaces);
            LargePages.Discard(Places);
        }
    }

    /// <summary>
    /// One number for each term. Needs <see cref="IsSupported"/>, and fewer terms than
    /// <see cref="Named"/>.
    /// </summary>
    internal static ushort[] Number(ReadOnlySpan<ulong> terms, int slotCount, out WideNames wide)
    {
        ArgumentOutOfRangeException.ThrowIfGreaterThan(terms.Length / TermNodes.Step, MostTerms);
        ArgumentOutOfRangeException.ThrowIfGreaterThan(slotCount, MostSlots);
        ushort[] numbers = LargePages.AllocateUninitialized<ushort>(terms.Length);
        var known = new Known(slotCount);
        FillBlocks(terms, 0, numbers, known);
        known.Discard();
        wide = known.Wide;
        return numbers;
    }

    // The names of all terms from the one given on. The far terms follow block by block, while the
    // others are near at hand. The names would be the same in any other order.
    private static void FillBlocks(ReadOnlySpan<ulong> terms, int from, ushort[] numbers, Known known)
    {
        while (from < terms.Length)
        {
            int to = (int)Math.Min((long)from + TermNodes.Step * Block, terms.Length);
            Fill(terms, from, to, numbers, known);
            from = to;
        }
    }

    // At most Block terms. Those before them have their names.
    private static void Fill(ReadOnlySpan<ulong> terms, int from, int to, ushort[] numbers, Known known)
    {
        ArgumentOutOfRangeException.ThrowIfGreaterThan(to, numbers.Length);
        ArgumentOutOfRangeException.ThrowIfGreaterThan(to, terms.Length);
        var extent = new Extent
        {
            Count = to, LastPlace = (uint)known.Count - 1, LastOfLater = (uint)known.Count - 1,
            OtherBits = -(nint)known.Others, StepsLeft = MostSteps * Block, FarTerms = ref MemoryMarshal.GetArrayDataReference(known.FarTerms),
        };
        ref ulong nodes = ref MemoryMarshal.GetReference(terms);
        ref ushort names = ref MemoryMarshal.GetArrayDataReference(numbers);
        ref uint places = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(known.Places), known.Others);
        // Up to the last term that is no application only such terms need be asked whether they are the last.
        int others = to;
        while (others > from && NodeAt(ref nodes, others - TermNodes.Step).Tag == ExprKind.App) others -= TermNodes.Step;
        if (others > from)
        {
            extent.Count = others;
            FillPlaces<EndsAtOther>(ref nodes, from, ref names, ref places, ref extent);
            extent.Count = to;
        }
        if (others < to) FillPlaces<EndsAnywhere>(ref nodes, others, ref names, ref places, ref extent);
        if (extent.FarCount != 0) NameFarTerms(ref nodes, known.FarTerms.AsSpan(0, extent.FarCount), ref names, numbers.Length / TermNodes.Step, known);
    }

    // What the loop over the terms needs once a term or less. Behind one reference they take
    // one register, and there are not enough for each to have its own.
    // What the last of some terms may be.
    private interface IEnd { static abstract bool AtApp { get; } }
    private readonly struct EndsAnywhere : IEnd { public static bool AtApp => true; }
    private readonly struct EndsAtOther : IEnd { public static bool AtApp => false; }

    private ref struct Extent
    {
        internal nint Count;
        // One less than the number of places, a power of two of at most 2^29.
        internal uint LastPlace;
        // The same again for the second and later places of a term. Most terms ask for one, and
        // then the compiler need not keep the mask in a register that it has to load first.
        internal uint LastOfLater;
        // The bits that every place of another term has. Such places are counted from -1 down.
        internal nint OtherBits;
        // How many second and later places the binders and applications of a block may still ask for.
        internal int StepsLeft;
        internal ref uint FarTerms;
        internal int FarCount;
    }

    /// <summary>
    /// Numbers the terms of a file on a thread of its own while the file is still being read.
    /// </summary>
    /// <remarks>
    /// The terms are gone through in their order, whichever thread that is at the time, so the numbers
    /// are those that <see cref="Number"/> gives with as many slots. The reader says how many
    /// terms are complete, a block at a time. It never writes to those again, and before
    /// <see cref="Stop"/> has returned nothing else reads their names.
    /// </remarks>
    internal sealed class Follower
    {
        private readonly ulong[] _terms;
        private readonly ushort[] _numbers;
        private readonly Known _known;
        private readonly object _news = new();
        private readonly Thread _thread;
        private int _complete;
        private int _numbered;
        private volatile bool _stop;

        /// <summary>Starts with the storage that the reader is about to fill.</summary>
        internal Follower(ulong[] terms)
        {
            _terms = terms;
            _numbers = LargePages.AllocateUninitialized<ushort>(terms.Length);
            _known = new Known(SlotsFor(terms.Length / TermNodes.Step));
            _thread = new Thread(Follow) { IsBackground = true, Name = "Diesis term numbers" };
            _thread.Start();
        }

        /// <summary>
        /// Says that so many terms are written for good. Those past the storage given are left.
        /// </summary>
        internal void Completed(int terms)
        {
            lock (_news)
            {
                _complete = Math.Min(terms, _terms.Length);
                Monitor.PulseAll(_news);
            }
        }

        private void Follow()
        {
            while (true)
            {
                int complete;
                lock (_news)
                {
                    while (_complete - _numbered < TermNodes.Step * Block && !_stop) Monitor.Wait(_news);
                    complete = _complete;
                }
                if (_stop) return;
                while (complete - _numbered >= TermNodes.Step * Block && !_stop)
                {
                    int to = _numbered + TermNodes.Step * Block;
                    Fill(_terms, _numbered, to, _numbers, _known);
                    _numbered = to;
                }
            }
        }

        /// <summary>Returns once the thread has ended. The storage may be moved after that.</summary>
        internal void Stop()
        {
            lock (_news)
            {
                _stop = true;
                Monitor.PulseAll(_news);
            }
            _thread.Join();
        }

        /// <summary>After <see cref="Stop"/>: numbers the rest of the terms, wherever they are now.</summary>
        /// <remarks>The array may go on past the last term, with numbers that claim nothing.</remarks>
        internal ushort[] Finish(ReadOnlySpan<ulong> terms, out WideNames wide)
        {
            ushort[] numbers = _numbers;
            if (terms.Length <= numbers.Length && numbers.Length - terms.Length <= terms.Length / 8)
            {
                for (int id = terms.Length; id < numbers.Length; id += TermNodes.Step)
                    Write(ref MemoryMarshal.GetArrayDataReference(numbers), id, Named);
            }
            else
            {
                numbers = LargePages.AllocateUninitialized<ushort>(terms.Length);
                _numbers.AsSpan(0, Math.Min(_numbered, terms.Length)).CopyTo(numbers);
            }
            FillBlocks(terms, _numbered, numbers, _known);
            _known.Discard();
            wide = _known.Wide;
            return numbers;
        }
    }

    /// <summary>
    /// The exact variables and the representative of a term whose number has <see cref="Named"/>. It
    /// has <see cref="Repeated"/> as well if another term has the same representative.
    /// </summary>
    internal struct WideName
    {
        internal ulong Support;
        internal uint Name;
        // Where the words of the set begin if one is not enough. Then Support has every bit. A set of
        // just these 64 variables lies there as well, so every bit never stands for itself.
        internal uint Far;
    }

    /// <summary>The names of the terms past the 63rd variable, and the sets of those past the 64th.</summary>
    /// <remarks>Entry zero stands for no name. It has every variable, so it is like no term that is compared with it.</remarks>
    internal sealed class WideNames
    {
        internal static readonly WideNames None = new();
        internal WideName[] Entries = [];
        internal ulong[] Far = [];
        internal int Count = 1, FarCount = 1;
        // Set when there was no memory for more of them. The terms after that get no name.
        internal bool Closed;
        internal long Bytes => Entries.Length * 16L + Far.Length * 8L;
    }

    // Room for a block more. Without it nothing is lost but time. A large file
    // used fewer than one name for every sixteen places in the wide table.
    // Start there, then double as needed. Untouched pages cost no physical
    // memory, but the collector counts the full reservation against its limit.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool GrowWide(WideNames wide, int places)
    {
        // After a block without names no later term may get one: its parts would point to no entry.
        if (wide.Closed) return false;
        WideName[]? next = null;
        long least = Math.Max(4L * Block, wide.Entries.Length * 2L);
        if (wide.Entries.Length == 0 && places / 16 > least) next = RoomFor(places / 16);
        next ??= RoomFor((int)Math.Min(Array.MaxLength, least));
        if (next is null) { wide.Closed = true; return false; }
        wide.Entries.AsSpan(0, Math.Min(wide.Count, wide.Entries.Length)).CopyTo(next);
        next[0] = new WideName { Support = ulong.MaxValue, Name = Named };
        LargePages.Discard(wide.Entries);
        wide.Entries = next;
        return true;
    }

    private static WideName[]? RoomFor(int names)
    {
        try { return LargePages.AllocateUninitialized<WideName>(names); }
        catch (OutOfMemoryException) { return null; }
    }

    private ref struct WideWork
    {
        internal ref uint Places, WidePlaces;
        internal ref ushort Words;
        internal uint LastPlace, LastWide;
        internal nint OtherBits;
        internal uint Count;
        internal WideNames Names;
        internal int Terms;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref Node NodeAt(ref ulong nodes, nint id) => ref Unsafe.As<ulong, Node>(ref Unsafe.Add(ref nodes, id));

    // Kind, binder annotation and traits. The last are equal wherever all parts have equal names.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint HeaderOf(ref Node node) => Unsafe.As<Node, ushort>(ref node);

    // The names of the far terms of a block, in their order.
    private static void NameFarTerms(ref ulong nodes, ReadOnlySpan<uint> ids, ref ushort words, int terms, Known known)
    {
        WideNames names = known.Wide;
        if (names.Closed) return;
        if (known.WidePlaces.Length == 0)
        {
            // A file without such terms needs no room for their names.
            try { known.WidePlaces = LargePages.Allocate<uint>(Math.Max(known.Count / 8, 2)); }
            catch (OutOfMemoryException) { names.Closed = true; return; }
        }
        if (names.Entries.Length - names.Count < Block && !GrowWide(names, known.WidePlaces.Length)) return;
        ref WideName wide = ref MemoryMarshal.GetArrayDataReference(names.Entries);
        var work = new WideWork
        {
            Places = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(known.Places), known.Others), OtherBits = -(nint)known.Others, Words = ref words,
            WidePlaces = ref MemoryMarshal.GetArrayDataReference(known.WidePlaces), LastWide = (uint)known.WidePlaces.Length - 1,
            LastPlace = (uint)known.Count - 1, Count = (uint)names.Count, Names = names, Terms = terms,
        };
        foreach (uint id in ids)
        {
            ref Node node = ref NodeAt(ref nodes, (nint)id);
            if (node.Loose <= 128 && node.Tag is (ExprKind.App or ExprKind.Lam or ExprKind.ForallE)) NamePast(ref nodes, id, ref node, ref wide, ref work);
            else NameFar(ref nodes, id, ref node, ref wide, ref work);
        }
        names.Count = (int)work.Count;
    }

    // Where the terms are that may be like the one given: first the others with the same parts, by the
    // names of these, then the far ones.
    private struct Search
    {
        internal uint Start, At;
        internal int Left;
        internal bool Wide;
        private readonly bool _app;

        internal Search(uint start, bool app)
        {
            _app = app;
            Start = At = start;
            Left = WideSteps;
        }

        internal readonly nint PlaceIn(ref WideWork work) => _app ? (nint)(At & work.LastPlace) : (nint)At | work.OtherBits;
    }

    // The next earlier term, or zero after the last. Then the term given is among the far ones, if there is room.
    // A place that a later term has was free when the turn of this one came, as none is ever given
    // up. So the search ends there, and finds the same whether the later ones are there by now or not.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Next(ref Search search, uint id, ref WideWork work)
    {
        while (true)
        {
            if (search.Left != 0)
            {
                search.Left--;
                ref uint place = ref (search.Wide ? ref Unsafe.Add(ref work.WidePlaces, (nint)(search.At & work.LastWide)) : ref Unsafe.Add(ref work.Places, search.PlaceIn(ref work)));
                uint term = place;
                search.At += Stride;
                if (term - 1 < id - 1) return term;
                if (search.Wide)
                {
                    place = id;
                    return 0;
                }
            }
            if (search.Wide) return 0;
            search.Wide = true;
            search.Left = WideSteps;
            search.At = search.Start;
        }
    }

    // The variables of a term, in one word or several, and its name. Empty if it has no name.
    private static ReadOnlySpan<ulong> SetOf(ref ulong nodes, ref ushort words, uint term, ref ulong room, ref WideName wide, WideNames names, out uint name)
    {
        ref Node node = ref NodeAt(ref nodes, (nint)term);
        name = Read(ref words, (nint)term) & Name;
        room = node.Reads;
        if ((long)room >= 0) return new ReadOnlySpan<ulong>(ref room);
        ref WideName entry = ref Unsafe.Add(ref wide, (nint)(name & WidePlace));
        name = entry.Name;
        room = entry.Support;
        if (room != ulong.MaxValue) return new ReadOnlySpan<ulong>(ref room);
        return entry.Far == 0 || name == Named ? [] : names.Far.AsSpan((int)entry.Far, Node.WordsFor(node.LooseBVars));
    }

    // The representative of a term that another one is like.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint NameAndRepeat(ref ulong nodes, ref ushort words, uint term, ref WideName wide)
    {
        uint name = Read(ref words, (nint)term) & Name;
        if ((name & Named) != 0) name = Unsafe.Add(ref wide, (nint)(name & WidePlace)).Name;
        Repeat((nint)name, ref words);
        return name;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void Enter(ref ushort words, nint id, ulong own, uint name, ref WideName wide, ref WideWork work)
    {
        uint place = work.Count;
        ref WideName entry = ref Unsafe.Add(ref wide, (nint)place);
        entry.Support = own;
        entry.Name = name;
        work.Count = place + 1;
        Write(ref words, id, place | (name == (uint)id ? Named : Named | Repeated));
    }

    // The variables of a term with these parts, written to the place given if there is one, and for each part
    // the ranks of its variables among them. One pass does it all, as most sets have three words or more. A body
    // has every variable one less than its own, and whether it reads its own is the lowest bit of its ranks.
    // False if there are more than 63 variables: with the bound one they have to fit in a word.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool RanksOf(ReadOnlySpan<ulong> part, ReadOnlySpan<ulong> rest, bool body, int count, ref ulong own, out ulong first, out ulong second)
    {
        first = 0;
        second = 0;
        int before = 0;
        ulong next = rest.Length != 0 ? rest[0] : 0;
        ulong bound = next & 1;
        for (int i = 0; i < count; i++)
        {
            ulong one = i < part.Length ? part[i] : 0;
            ulong other = next;
            next = i + 1 < rest.Length ? rest[i + 1] : 0;
            if (body) other = (other >> 1) | (next << 63);
            ulong both = one | other;
            if (!Unsafe.IsNullRef(ref own)) Unsafe.Add(ref own, i) = both;
            // Most sets lie at both ends of a long row.
            if (both == 0) continue;
            // Below 64 here, and what is shifted out of the word is refused right after.
            first |= Bmi2.X64.ParallelBitExtract(one, both) << before;
            second |= Bmi2.X64.ParallelBitExtract(other, both) << before;
            before += BitOperations.PopCount(both);
            if (before > 63) return false;
        }
        if (body) second = second * 2 + bound;
        return true;
    }

    // Whether the term consists of these parts, by rank among its own variables.
    private static bool IsFarCopy(ref ulong nodes, uint term, uint kind, uint one, uint other, ulong first, ulong second, ref WideName wide, ref WideWork work)
    {
        ref ushort words = ref work.Words;
        ref Node known = ref NodeAt(ref nodes, (nint)term);
        uint header = known.Tag == ExprKind.App ? (byte)known.Tag : HeaderOf(ref known);
        if (header != kind) return false;
        if ((Read(ref words, (nint)term) & Name) == Named) return false;
        ulong roomOne = 0, roomTwo = 0;
        // A projection has one part with all its variables. Their ranks then only say how many there are.
        bool projection = (byte)kind == (byte)ExprKind.Proj;
        ReadOnlySpan<ulong> part = SetOf(ref nodes, ref words, projection ? known.C : known.A, ref roomOne, ref wide, work.Names, out uint name);
        if (part.Length == 0 || name != one) return false;
        scoped ReadOnlySpan<ulong> rest = [];
        if (projection)
        {
            if (known.B != other || known.A != (uint)second) return false;
        }
        else
        {
            rest = SetOf(ref nodes, ref words, known.B, ref roomTwo, ref wide, work.Names, out name);
            if (rest.Length == 0 || name != other) return false;
        }
        return RanksOf(part, rest, !projection && kind != (byte)ExprKind.App, Node.WordsFor(known.LooseBVars), ref Unsafe.NullRef<ulong>(), out ulong itsFirst, out ulong itsSecond)
            && itsFirst == first && (projection || itsSecond == second);
    }

    // The variables of a term with none past the 128th, and its name.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint PairOf(ref ulong nodes, ref ushort words, uint term, ref WideName wide, ref ulong far, out ulong low, out ulong high)
    {
        uint name = Read(ref words, (nint)term) & Name;
        low = NodeAt(ref nodes, (nint)term).Reads;
        high = 0;
        if ((long)low >= 0) return name;
        ref WideName entry = ref Unsafe.Add(ref wide, (nint)(name & WidePlace));
        low = entry.Support;
        if (low == ulong.MaxValue && entry.Name != Named)
        {
            ref ulong set = ref Unsafe.Add(ref far, (nint)entry.Far);
            low = set;
            high = Unsafe.Add(ref set, 1);
        }
        return entry.Name;
    }

    // An application or a binder that reads a variable past the 63rd and none past the 128th. If its
    // body does, it is left to the method below.
    private static void NamePast(ref ulong nodes, uint id, ref Node node, ref WideName wide, ref WideWork work)
    {
        WideNames names = work.Names;
        if (NodeAt(ref nodes, (nint)node.B).Loose > 128 || names.Far.Length - names.FarCount < 2)
        {
            NameFar(ref nodes, id, ref node, ref wide, ref work);
            return;
        }
        ref ushort words = ref work.Words;
        ref ulong far = ref MemoryMarshal.GetArrayDataReference(names.Far);
        bool app = node.Tag == ExprKind.App;
        uint one = PairOf(ref nodes, ref words, node.A, ref wide, ref far, out ulong low, out ulong high);
        uint other = PairOf(ref nodes, ref words, node.B, ref wide, ref far, out ulong low2, out ulong high2);
        ulong bound = 0;
        if (!app)
        {
            bound = low2 & 1;
            low2 = (low2 >> 1) | (high2 << 63);
            high2 >>= 1;
        }
        ulong own = low | low2, own2 = high | high2;
        int before = BitOperations.PopCount(own);
        if (one == Named || other == Named || before + BitOperations.PopCount(own2) > 63) return;
        // With all of the first 64 variables the first shift below would be by 64. That is refused above.
        ulong first = Bmi2.X64.ParallelBitExtract(low, own) | (Bmi2.X64.ParallelBitExtract(high, own2) << before);
        ulong second = Bmi2.X64.ParallelBitExtract(low2, own) | (Bmi2.X64.ParallelBitExtract(high2, own2) << before);
        uint kind = app ? (byte)node.Tag : HeaderOf(ref node);
        if (!app) second = second * 2 + bound;
        uint name = id;
        var search = new Search(app ? one + other * 8 : other + one * 8, app);
        for (uint term; (term = Next(ref search, id, ref work)) != 0;)
        {
            ref Node known = ref NodeAt(ref nodes, (nint)term);
            if ((app ? (byte)known.Tag : HeaderOf(ref known)) != kind) continue;
            if (known.Loose > 128 || NodeAt(ref nodes, (nint)known.B).Loose > 128)
            {
                if (!IsFarCopy(ref nodes, term, kind, one, other, first, second, ref wide, ref work)) continue;
            }
            else
            {
                if (PairOf(ref nodes, ref words, known.A, ref wide, ref far, out ulong l, out ulong h) != one
                    || PairOf(ref nodes, ref words, known.B, ref wide, ref far, out ulong l2, out ulong h2) != other
                    || PairOf(ref nodes, ref words, term, ref wide, ref far, out ulong its, out ulong its2) == Named) continue;
                int first64 = BitOperations.PopCount(its);
                if ((Bmi2.X64.ParallelBitExtract(l, its) | (Bmi2.X64.ParallelBitExtract(h, its2) << first64)) != first) continue;
                ulong rank;
                if (app) rank = Bmi2.X64.ParallelBitExtract(l2, its) | (Bmi2.X64.ParallelBitExtract(h2, its2) << first64);
                else rank = (Bmi2.X64.ParallelBitExtract((l2 >> 1) | (h2 << 63), its) | (Bmi2.X64.ParallelBitExtract(h2 >> 1, its2) << first64)) * 2 + (l2 & 1);
                if (rank != second) continue;
            }
            name = NameAndRepeat(ref nodes, ref words, term, ref wide);
            break;
        }
        if (own2 == 0 && own != ulong.MaxValue)
        {
            Enter(ref words, (nint)id, own, name, ref wide, ref work);
            return;
        }
        ref ulong target = ref Unsafe.Add(ref far, (nint)names.FarCount);
        target = own;
        Unsafe.Add(ref target, 1) = own2;
        Unsafe.Add(ref wide, (nint)work.Count).Far = (uint)names.FarCount;
        names.FarCount += 2;
        Enter(ref words, (nint)id, ulong.MaxValue, name, ref wide, ref work);
    }

    // The name of any far term. One with a part that has no name gets none.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void NameFar(ref ulong nodes, uint id, ref Node node, ref WideName wide, ref WideWork work)
    {
        ref ushort words = ref work.Words;
        WideNames names = work.Names;
        // Every set has room for two words, which is what most have. The sets take no more room than
        // two words for each term.
        int count = Math.Max(Node.WordsFor(node.LooseBVars), 2), start = names.FarCount;
        if (count > work.Terms - start) return;
        if (count > names.Far.Length - start && !GrowFar(names, count, work.Terms)) return;
        Span<ulong> own = names.Far.AsSpan(start, count);
        uint kind = (byte)node.Tag, one = 0, other = 0;
        ulong first = 0, second = 0, roomOne = 0, roomTwo = 0, roomThree = 0;
        uint name = id;
        if (kind == (byte)ExprKind.BVar)
        {
            own.Clear();
            own[(int)(node.A >> 6)] = 1UL << (int)(node.A & 63);
            name = BareVar;
        }
        else if (kind == (byte)ExprKind.LetE)
        {
            ReadOnlySpan<ulong> type = SetOf(ref nodes, ref words, node.A, ref roomOne, ref wide, names, out _);
            ReadOnlySpan<ulong> value = SetOf(ref nodes, ref words, node.B, ref roomTwo, ref wide, names, out _);
            ReadOnlySpan<ulong> body = SetOf(ref nodes, ref words, node.C, ref roomThree, ref wide, names, out _);
            if (type.Length == 0 || value.Length == 0 || body.Length == 0) return;
            for (int i = 0; i < own.Length; i++)
            {
                ulong under = (i < body.Length ? body[i] >> 1 : 0) | (i + 1 < body.Length ? body[i + 1] << 63 : 0);
                own[i] = (i < type.Length ? type[i] : 0) | (i < value.Length ? value[i] : 0) | under;
            }
        }
        else
        {
            bool projection = kind == (byte)ExprKind.Proj;
            int under = kind == (byte)ExprKind.App || projection ? 0 : 1;
            if (kind != (byte)ExprKind.App) kind = HeaderOf(ref node);
            ReadOnlySpan<ulong> part = SetOf(ref nodes, ref words, projection ? node.C : node.A, ref roomOne, ref wide, names, out one);
            scoped ReadOnlySpan<ulong> rest = [];
            if (part.Length == 0) return;
            if (!projection)
            {
                rest = SetOf(ref nodes, ref words, node.B, ref roomTwo, ref wide, names, out other);
                if (rest.Length == 0) return;
            }
            if (!RanksOf(part, rest, under != 0, own.Length, ref MemoryMarshal.GetReference(own), out first, out second)) return;
            if (projection)
            {
                second = node.A;
                other = node.B;
            }
            var search = new Search(projection ? one + ((uint)second + other) * 8 : under == 0 ? one + other * 8 : other + one * 8, !projection && under == 0);
            for (uint term; (term = Next(ref search, id, ref work)) != 0;)
            {
                if (!IsFarCopy(ref nodes, term, kind, one, other, first, second, ref wide, ref work)) continue;
                name = NameAndRepeat(ref nodes, ref words, term, ref wide);
                break;
            }
        }
        // A set in one word needs no room of its own. The one of all 64 stands for a longer set.
        if (node.Loose <= 64 && own[0] != ulong.MaxValue)
        {
            Enter(ref words, (nint)id, own[0], name, ref wide, ref work);
            return;
        }
        names.FarCount = start + count;
        Unsafe.Add(ref wide, (nint)work.Count).Far = (uint)start;
        Enter(ref words, (nint)id, ulong.MaxValue, name, ref wide, ref work);
    }

    private static bool GrowFar(WideNames names, int count, int most)
    {
        long wanted = Math.Min(most, Math.Max(names.Far.Length * 2L, (long)names.FarCount + Math.Max(count, 1 << 16)));
        ulong[] next;
        try { next = LargePages.AllocateUninitialized<ulong>((int)Math.Max(wanted, (long)names.FarCount + count)); }
        catch (OutOfMemoryException) { return false; }
        names.Far.AsSpan(0, names.Far.Length == 0 ? 0 : names.FarCount).CopyTo(next);
        LargePages.Discard(names.Far);
        names.Far = next;
        return true;
    }

    // Whether two terms have the same name. That of a repeated one has a bit more.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool SameName(uint word, uint name) => ((word ^ name) & Name) == 0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong ReadsAt(ref ulong nodes, nint id) => Unsafe.Add(ref nodes, id + 1);

    // A term starts at a multiple of three words. Give its name the same index in an
    // array of halfwords: the first two hold the full number and the third is unused.
    // Every other number is unaligned. One thread writes them, and from the time any
    // other thread may read them they are immutable.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static uint Read(ushort[] numbers, uint id)
    {
        System.Diagnostics.Debug.Assert(id % TermNodes.Step == 0 && id + 1 < numbers.Length);
        return Read(ref MemoryMarshal.GetArrayDataReference(numbers), (nint)id);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Read(ref ushort first, nint id)
        => Unsafe.ReadUnaligned<uint>(ref Unsafe.As<ushort, byte>(ref Unsafe.Add(ref first, id)));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void Write(ref ushort first, nint id, uint number)
        => Unsafe.WriteUnaligned(ref Unsafe.As<ushort, byte>(ref Unsafe.Add(ref first, id)), number);

    // Says that a later term is named by this one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void Repeat(nint term, ref ushort names)
    {
        // Written out, for the one instruction that a compound assignment does not become.
        uint name = Read(ref names, term) | Repeated;
        Write(ref names, term, name);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint PlaceAfter(nint place, ref Extent extent) => (nint)(((uint)place + Stride) & extent.LastOfLater);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint OtherPlaceAfter(nint place, ref Extent extent) => (place + (nint)Stride) | extent.OtherBits;

    // The term at a place that was found taken. Read again, so that the test for a free place, which
    // is all that most terms need, compares in place and keeps nothing.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint TermAt(ref uint places, nint at) => (nint)Volatile.Read(ref Unsafe.Add(ref places, at));

    // Whether the parts of an application have the ranks among its variables that those given have.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool SameRanks(ulong readsA, ulong readsB, ulong own, ref ulong nodes, nint term)
    {
        ulong its = NodeAt(ref nodes, term).Reads;
        ulong first = Bmi2.X64.ParallelBitExtract(readsA, own) ^ Bmi2.X64.ParallelBitExtract(ReadsAt(ref nodes, (nint)NodeAt(ref nodes, term).A), its);
        ulong second = Bmi2.X64.ParallelBitExtract(readsB, own) ^ Bmi2.X64.ParallelBitExtract(ReadsAt(ref nodes, (nint)NodeAt(ref nodes, term).B), its);
        return (first | second) == 0;
    }

    // The names of the near terms. A place is chosen by the names of two parts. Its bits are too few for
    // the top bit of a name, which may be set or not, to reach it.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void FillPlaces<TEnd>(ref ulong nodes, nint id, ref ushort names, ref uint places, ref Extent extent) where TEnd : struct, IEnd
    {
        while (true)
        {
            if (NodeAt(ref nodes, id).Tag == ExprKind.App)
            {
                // A closed term is its own representative and no other term's, so it needs no place. A term that is
                // like it would be closed as well, and a file that shares its terms has no such pair. In another
                // file the two have two names, which gives up a reuse and claims nothing.
                if ((long)NodeAt(ref nodes, id).Reads <= 0) goto FarOrClosed;
                nint partA = (nint)NodeAt(ref nodes, id).A, partB = (nint)NodeAt(ref nodes, id).B;
                uint one = Read(ref names, partA), other = Read(ref names, partB);
                nint at = (nint)((one + other * 8) & extent.LastPlace);
                if (Unsafe.Add(ref places, at) == 0)
                {
                    // Written out, as most terms end here.
                    Unsafe.Add(ref places, at) = (uint)id;
                    Write(ref names, id, (uint)id);
                    id += TermNodes.Step;
                    if (!TEnd.AtApp || id != extent.Count) continue;
                    return;
                }

                AppAt:
                nint term = TermAt(ref places, at);
                one ^= Read(ref names, (nint)NodeAt(ref nodes, term).A);
                other ^= Read(ref names, (nint)NodeAt(ref nodes, term).B);
                if (((one | other) & Name) == 0)
                {
                    // The same parts. Are their variables the same ones, by rank?
                    // With a closed function, which has no other name than its own, the argument has them all.
                    ulong reads = ReadsAt(ref nodes, partA);
                    if (reads == 0 || SameRanks(reads, ReadsAt(ref nodes, partB), NodeAt(ref nodes, id).Reads, ref nodes, term))
                    {
                        Repeat(term, ref names);
                        Write(ref names, id, (uint)term);
                        id += TermNodes.Step;
                        if (!TEnd.AtApp || id != extent.Count) continue;
                        return;
                    }
                }
                // Seven in ten end at the first place. For the rest the names are read again, which
                // costs less than to keep them.
                one = Read(ref names, partA);
                other = Read(ref names, partB);
                at = PlaceAfter(at, ref extent);
                int left = extent.StepsLeft - 1;
                extent.StepsLeft = left;
                if (left < 0) goto Itself;
                if (Unsafe.Add(ref places, at) != 0) goto AppAt;
                Unsafe.Add(ref places, at) = (uint)id;
                goto Itself;
            }
            if (NodeAt(ref nodes, id).Tag is ExprKind.Lam or ExprKind.ForallE)
            {
                if ((long)NodeAt(ref nodes, id).Reads <= 0) goto FarOrClosed;
                uint one = Read(ref names, (nint)NodeAt(ref nodes, id).A), other = Read(ref names, (nint)NodeAt(ref nodes, id).B);
                nint at = ((nint)other + (nint)one * 8) | extent.OtherBits;
                if (Unsafe.Add(ref places, at) == 0)
                {
                    Unsafe.Add(ref places, at) = (uint)id;
                    goto Itself;
                }

                BinderAt:
                nint term = TermAt(ref places, at);
                if (HeaderOf(ref NodeAt(ref nodes, term)) == HeaderOf(ref NodeAt(ref nodes, id)))
                {
                    one ^= Read(ref names, (nint)NodeAt(ref nodes, term).A);
                    other ^= Read(ref names, (nint)NodeAt(ref nodes, term).B);
                    if (((one | other) & Name) == 0)
                    {
                        // A body that reads far, whose binder does not. The names of such bodies may claim nothing.
                        if ((long)ReadsAt(ref nodes, (nint)NodeAt(ref nodes, id).B) < 0) goto Itself;
                        ulong own = NodeAt(ref nodes, id).Reads, its = NodeAt(ref nodes, term).Reads;
                        ulong first = Bmi2.X64.ParallelBitExtract(ReadsAt(ref nodes, (nint)NodeAt(ref nodes, id).A), own)
                            ^ Bmi2.X64.ParallelBitExtract(ReadsAt(ref nodes, (nint)NodeAt(ref nodes, term).A), its);
                        // The bound variable of the body gets the lowest rank, and the others follow
                        // as in the binder, each one further.
                        ulong second = Bmi2.X64.ParallelBitExtract(ReadsAt(ref nodes, (nint)NodeAt(ref nodes, id).B), own * 2 + 1)
                            ^ Bmi2.X64.ParallelBitExtract(ReadsAt(ref nodes, (nint)NodeAt(ref nodes, term).B), its * 2 + 1);
                        if ((first | second) == 0)
                        {
                            Repeat(term, ref names);
                            Write(ref names, id, (uint)term);
                            goto next;
                        }
                    }
                }
                one = Read(ref names, (nint)NodeAt(ref nodes, id).A);
                other = Read(ref names, (nint)NodeAt(ref nodes, id).B);
                at = OtherPlaceAfter(at, ref extent);
                int left = extent.StepsLeft - 1;
                extent.StepsLeft = left;
                if (left < 0) goto Itself;
                if (Unsafe.Add(ref places, at) != 0) goto BinderAt;
                Unsafe.Add(ref places, at) = (uint)id;
                goto Itself;
            }
            if ((long)NodeAt(ref nodes, id).Reads < 0) goto Far;
            Write(ref names, id, OtherPlace(ref NodeAt(ref nodes, id), (uint)id, ref nodes, ref names, ref places, ref extent));

            next:
            if ((id += TermNodes.Step) == extent.Count) return;
            continue;

            Itself:
            Write(ref names, id, (uint)id);
            goto next;

            FarOrClosed:
            if (NodeAt(ref nodes, id).Reads == 0) goto Itself;

            Far:
            Write(ref names, id, Named);
            Unsafe.Add(ref extent.FarTerms, extent.FarCount) = (uint)id;
            extent.FarCount++;
            goto next;
        }
    }

    // The name of a near term that is no application, function or function type. The parents of a
    // let name it by its own id.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint OtherPlace(ref Node node, uint id, ref ulong nodes, ref ushort names, ref uint places, ref Extent extent)
    {
        if (node.Tag == ExprKind.BVar) return BareVar;
        if (node.Tag != ExprKind.Proj || node.Reads == 0) return id;
        uint one = Read(ref names, (nint)node.C) & Name;
        nint at = (nint)(one + (node.A + node.B) * 8) | extent.OtherBits;
        for (int step = 0; step < MostSteps; step++, at = OtherPlaceAfter(at, ref extent))
        {
            uint term = Unsafe.Add(ref places, at);
            if (term == 0)
            {
                Unsafe.Add(ref places, at) = id;
                break;
            }
            ref Node known = ref NodeAt(ref nodes, (nint)term);
            // The variables of a projection are those of its structure.
            if (known.Tag != ExprKind.Proj || known.A != node.A || known.B != node.B
                || !SameName(Read(ref names, (nint)known.C), one) || BitOperations.PopCount(known.Reads) != BitOperations.PopCount(node.Reads)) continue;
            Repeat((nint)term, ref names);
            return term;
        }
        return id;
    }
}
