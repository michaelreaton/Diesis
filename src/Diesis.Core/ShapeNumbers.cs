// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics.X86;
using System.Threading;

namespace Diesis;

/// <summary>
/// Names every loaded term by the first one that differs from it only by an order-preserving
/// renaming of loose variables, in one pass over the terms.
/// </summary>
/// <remarks>
/// <para>
/// A term's word holds its representative in the low half and, in the high half, one bit for
/// each loose variable it reads. A closed term is its own representative. The top bit says that
/// nothing is claimed: the term, or a part of it, reads a variable past the thirtieth. The top
/// bit of the low half is set in the word of a representative that a later term is named by.
/// </para>
/// <para>
/// The high half is <see cref="ExprArena.SupportMask"/> of the term in every word, also in one
/// that claims nothing, so the arena needs no other copy of the masks. It is there before the
/// term gets its name: the reader works it out with the term, or <see cref="Supports"/> does.
/// Naming a term writes the low half only. So while one thread enters terms and another names
/// those before them, each half has one writer, and the reader never looks at a low one.
/// </para>
/// <para>
/// Two parts of a term are described by their representatives and by the ranks of their
/// variables among those of the whole term. One bit extract makes both at once, because the
/// extraction mask keeps the representative as it is and leaves out the bit above it. Terms get
/// one representative only where all of this, and every other field, is equal. By induction such
/// terms are equal up to a renaming that keeps the order, so with the same captured values, taken
/// in order, they are the same term.
/// </para>
/// <para>
/// Where a term is looked for depends on the representatives of its parts alone, so a place that
/// is still free says without another look that no earlier term has this one's parts. That is so
/// for most new terms. A place that is taken holds a term and nothing else, and the two are
/// compared. With fewer places than terms, which only the largest files have, the table holds
/// hashes over all that is compared as well.
/// </para>
/// <para>
/// No entry gives way to another. If one did, the next copy of its term would get a name of its
/// own, and every term above the two would be split in two as well. That adds up over a large
/// file until the names do more harm than good.
/// </para>
/// <para>
/// Children precede their parents in the loaded array, so each word is made before it is read.
/// </para>
/// </remarks>
internal static class ShapeNumbers
{
    /// <summary>Set in the word of a term about which nothing is claimed.</summary>
    internal const ulong Unknown = 1UL << 63;

    /// <summary>The bit of variable zero. The word of a closed term is below it.</summary>
    internal const ulong Support = 1UL << 32;

    /// <summary>Set in the word of a term that a later one is named by.</summary>
    internal const uint Repeated = 1U << 31;

    // The bits of a representative. No term has the last of these ids, which stands for a bare
    // variable: an array holds fewer elements.
    internal const uint Name = Repeated - 1;

    // Past so many slots in a row a term names itself. Random hashes never come near it with a
    // table that has more slots than entries. A file made to collide costs no more than this.
    private const int MostSteps = 64;

    private const int MostSlots = 1 << 28;

    // Term zero has no parts and is never entered, so it marks an empty slot.
    private struct Slot
    {
        internal uint Term, Hash;
    }

    internal static int SlotsFor(int terms) => (int)Math.Min(BitOperations.RoundUpToPowerOf2((uint)terms), MostSlots);

    internal static bool IsSupported => Bmi2.X64.IsSupported && Sse42.X64.IsSupported;

    /// <summary>The most that <see cref="Number"/> holds at once, for so many terms.</summary>
    internal static long BytesFor(int terms) => ((long)terms + SlotsFor(terms) + MostSteps) * sizeof(ulong);

    // Where the terms named so far are found again: two places for each slot asked for, or slots
    // with hashes where there are fewer than terms. Both take the same memory.
    private sealed class Known
    {
        internal readonly Slot[] Slots = [];
        internal readonly uint[] Places = [];
        internal readonly int Count;

        internal Known(int terms, int slots)
        {
            if (slots >= terms && slots <= MostSlots)
            {
                Count = Math.Max(slots * 2, 2);
                Places = LargePages.Allocate<uint>(Count);
                return;
            }
            Count = slots;
            // A search goes on past the slot its hash chooses without turning back at the end.
            Slots = LargePages.Allocate<Slot>(slots + MostSteps);
        }

        internal void Discard()
        {
            if (Places.Length != 0) LargePages.Discard(Places);
            else LargePages.Discard(Slots);
        }
    }

    /// <summary>One word for each term. Needs <see cref="IsSupported"/>.</summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static ulong[] Number(ReadOnlySpan<Node> terms, int slotCount = 0)
        => Number(terms, [], 0, slotCount != 0 ? slotCount : SlotsFor(terms.Length));

    /// <summary>
    /// The same where the supports of the first terms are in the words given, which are used
    /// for the result if there are as many as terms.
    /// </summary>
    internal static ulong[] Number(ReadOnlySpan<Node> terms, ulong[] words, int supported, int slotCount)
    {
        ulong[] numbers = words.Length == terms.Length ? words : Moved(terms.Length, words, supported);
        var known = new Known(terms.Length, slotCount);
        Supports(terms, Math.Min(supported, terms.Length), numbers);
        Fill(terms, 0, numbers, known);
        known.Discard();
        return numbers;
    }

    // Room for so many words, with those of the first terms. The old ones stay as they are.
    private static ulong[] Moved(int terms, ulong[] words, int supported)
    {
        ulong[] numbers = LargePages.AllocateUninitialized<ulong>(terms);
        words.AsSpan(0, Math.Min(supported, terms)).CopyTo(numbers);
        return numbers;
    }

    /// <summary>
    /// Writes the high halves of the words of all terms from the one given on. Those before it
    /// have theirs. The rule is the one by which the arena derives the support of a new term.
    /// </summary>
    /// <remarks>
    /// Every term that was entered has earlier parts only. What has not is no term but what was
    /// in the storage before: its parts are not looked at, and nothing is claimed about it.
    /// </remarks>
    internal static void Supports(ReadOnlySpan<Node> terms, int from, ulong[] words)
    {
        for (int id = from; id < terms.Length; id++)
        {
            ref readonly Node node = ref terms[id];
            uint support = !PartsAreEarlier(in node, (uint)id) ? ExprArena.SupportWideBit : node.Tag switch
            {
                ExprKind.BVar => node.A < 31 ? 1u << (int)node.A : ExprArena.SupportWideBit,
                ExprKind.App => SupportOf(words, node.A) | SupportOf(words, node.B),
                ExprKind.Lam or ExprKind.ForallE => SupportOf(words, node.A) | Under(terms, words, node.B),
                ExprKind.LetE => SupportOf(words, node.A) | SupportOf(words, node.B) | Under(terms, words, node.C),
                ExprKind.Proj => SupportOf(words, node.C),
                _ => 0u,
            };
            HighHalf(ref words[id]) = support;
        }
    }

    private static bool PartsAreEarlier(ref readonly Node node, uint id) => node.Tag switch
    {
        ExprKind.App or ExprKind.Lam or ExprKind.ForallE => Math.Max(node.A, node.B) < id,
        ExprKind.LetE => Math.Max(Math.Max(node.A, node.B), node.C) < id,
        ExprKind.Proj => node.C < id,
        _ => true,
    };

    private static uint SupportOf(ulong[] words, uint term) => HighHalf(ref words[term]);

    // A body without any but its own variable adds nothing, whatever lies deep inside it.
    private static uint Under(ReadOnlySpan<Node> terms, ulong[] words, uint body)
        => terms[(int)body].LooseBVars <= 1 ? 0 : ExprArena.ShiftSupportUnder(SupportOf(words, body));

    // Another thread may be writing the other half.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref uint HighHalf(ref ulong word) => ref Unsafe.Add(ref Unsafe.As<ulong, uint>(ref word), 1);

    // The names of all terms from the one given on. Those before it have theirs.
    private static void Fill(ReadOnlySpan<Node> terms, int from, ulong[] numbers, Known known)
    {
        ArgumentOutOfRangeException.ThrowIfGreaterThan(terms.Length, numbers.Length);
        if (from >= terms.Length) return;
        ref Node nodes = ref MemoryMarshal.GetReference(terms);
        var extent = new Extent
        {
            Count = terms.Length,
            Nodes = ref Unsafe.As<Node, uint>(ref nodes),
            Chosen = ((ulong)known.Count - 1) * 8,
            LastPlace = (uint)known.Count - 1,
            LastOfLater = (uint)known.Count - 1,
        };
        ref ulong words = ref MemoryMarshal.GetArrayDataReference(numbers);
        if (known.Places.Length != 0) FillPlaces(ref extent.Nodes, from, ref words, ref MemoryMarshal.GetArrayDataReference(known.Places), ref extent);
        else Fill(ref extent.Nodes, from, ref words, ref MemoryMarshal.GetArrayDataReference(known.Slots), ref extent);
    }

    // What the loop over the terms needs once a term or less. Behind one reference they take
    // one register, and there are not enough for each to have its own.
    private ref struct Extent
    {
        // The first term, as five words a term.
        internal ref uint Nodes;
        internal nint Count;
        // The bits of a hash that choose a slot.
        internal ulong Chosen;
        // One less than the number of places, a power of two of at most 2^29.
        internal uint LastPlace;
        // The same again for the second and later places of a term. Most terms ask for one, and
        // then the compiler need not keep the mask in a register that it has to load first.
        internal uint LastOfLater;
    }

    /// <summary>
    /// Numbers the terms of a file on a thread of its own while the file is still being read.
    /// </summary>
    /// <remarks>
    /// One thread goes through the terms in their order, whichever thread that is at the time,
    /// so the words are those that <see cref="Number"/> gives with as many slots. The reader
    /// says how many terms are complete, with their supports, a block at a time. It never writes
    /// to those again, and before <see cref="Stop"/> has returned nothing else reads their names.
    /// </remarks>
    internal sealed class Follower
    {
        // How many terms are numbered between two looks at whether to stop.
        private const int Step = 1 << 15;

        private readonly Node[] _terms;
        private readonly ulong[] _numbers;
        private readonly Known _known;
        private readonly object _news = new();
        private readonly Thread _thread;
        private int _complete;
        private int _numbered;
        private volatile bool _stop;

        /// <summary>How many slots the table has.</summary>
        internal int Slots { get; }

        /// <summary>Starts with the storage that the reader is about to fill.</summary>
        internal Follower(Node[] terms, ulong[] words)
        {
            ArgumentOutOfRangeException.ThrowIfNotEqual(words.Length, terms.Length);
            Slots = SlotsFor(terms.Length);
            _terms = terms;
            _numbers = words;
            _known = new Known(terms.Length, Slots);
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
                Monitor.Pulse(_news);
            }
        }

        private void Follow()
        {
            while (true)
            {
                int complete;
                lock (_news)
                {
                    while (_complete == _numbered && !_stop) Monitor.Wait(_news);
                    complete = _complete;
                }
                if (_stop) return;
                while (_numbered < complete && !_stop)
                {
                    int to = Math.Min(complete, _numbered + Step);
                    Fill(_terms.AsSpan(0, to), _numbered, _numbers, _known);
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
                Monitor.Pulse(_news);
            }
            _thread.Join();
        }

        /// <summary>After <see cref="Stop"/>: numbers the rest of the terms, wherever they are now.</summary>
        /// <remarks>
        /// So many of them have their supports. The array may go on past the last term, with words
        /// that claim nothing.
        /// </remarks>
        internal ulong[] Finish(ReadOnlySpan<Node> terms, int supported)
        {
            ulong[] numbers = _numbers;
            if (terms.Length <= numbers.Length && numbers.Length - terms.Length <= terms.Length / 8)
            {
                numbers.AsSpan(terms.Length).Fill(Unknown);
            }
            else
            {
                numbers = Moved(terms.Length, _numbers, supported);
            }
            Supports(terms, Math.Min(supported, terms.Length), numbers);
            Fill(terms, _numbered, numbers, _known);
            _known.Discard();
            return numbers;
        }
    }

    // The word of a term, by the term.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref ulong WordOf(ref ulong words, uint term) => ref Unsafe.Add(ref words, (nint)term);

    // The first slot for a hash.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint SlotOf(ulong hash, ref Extent extent) => (nint)Bmi2.X64.ParallelBitExtract(hash, extent.Chosen);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref Slot SlotAt(ref Slot table, nint at) => ref Unsafe.Add(ref table, at);

    // A field of a term by five times its place: 0 is the header, 2, 3 and 4 are A, B and C.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref uint Field(ref uint nodes, nint at, int field) => ref Unsafe.Add(ref nodes, at + field);

    // The mask that keeps a name and the ranks of the variables that the word has. The low half
    // of the word is not looked at: it may not be written yet, or say that the term is repeated.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong OwnMask(ref ulong word)
        => ((ulong)Unsafe.Add(ref Unsafe.As<ulong, uint>(ref word), 1) << 32) | Name;

    // The bound variable of the body gets the lowest rank, and the others follow as in the
    // binder: the mask is that of the binder with every variable one further, and the bound one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong BodyMask(ulong own) => (own * 2 + 2) | Name;

    // Whether an application consists of these parts, by rank among its own variables.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsApp(nint term, ulong function, ulong argument, ref uint nodes, ref ulong words)
    {
        nint at = term * 5;
        if ((byte)Field(ref nodes, at, 0) != (byte)ExprKind.App) return false;
        ulong own = OwnMask(ref Unsafe.Add(ref words, term));
        return Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, at, 2)), own) == function
            && Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, at, 3)), own) == argument;
    }

    // Whether a function or function type has this kind, binder annotation and name, and these parts.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsBinder(nint term, ulong first, ulong second, ulong rest, ref uint nodes, ref ulong words)
    {
        nint at = term * 5;
        if ((((ulong)(ushort)Field(ref nodes, at, 0) << 32) | Field(ref nodes, at, 4)) != rest) return false;
        // A copy has as many variables, but not the same ones.
        ulong own = OwnMask(ref Unsafe.Add(ref words, term));
        return Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, at, 2)), own) == first
            && Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, at, 3)), BodyMask(own)) == second;
    }

    // Says that a later term is named by this one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void Repeat(nint term, ref ulong words) => Unsafe.As<ulong, uint>(ref Unsafe.Add(ref words, term)) |= Repeated;

    // Names a term. Its support is in the other half already.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void Put(ref ulong words, nint id, nint name)
        => Unsafe.As<ulong, uint>(ref Unsafe.Add(ref words, id)) = (uint)name;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong HashOf(ulong first, ulong second) => Sse42.X64.Crc32(Sse42.X64.Crc32(0, first), second);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong HashOf(ulong first, ulong second, ulong rest)
        => Sse42.X64.Crc32(Sse42.X64.Crc32(Sse42.X64.Crc32(0, first), second), rest);

    // The hash, of 32 bits, once more, where it is so seldom needed that keeping it would cost more. In the
    // upper half is the slot given, so that the caller need not keep that over the call either.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static ulong Again(ulong first, ulong second, ulong rest, nint at, bool app)
        => (app ? HashOf(first, second) : HashOf(first, second, rest)) | ((ulong)at << 32);

    // The first term is never an application or a binder, since those have earlier parts. So
    // a free slot, which names it, holds a copy of neither.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void Fill(ref uint nodes, nint id, ref ulong words, ref Slot table, ref Extent extent)
    {
        while (true)
        {
            nint node = id * 5;
            if ((byte)Field(ref nodes, node, 0) == (byte)ExprKind.App)
            {
                ulong function = WordOf(ref words, Field(ref nodes, node, 2));
                ulong argument = WordOf(ref words, Field(ref nodes, node, 3));
                ulong mask = OwnMask(ref Unsafe.Add(ref words, id));
                if ((long)mask < 0)
                {
                    Put(ref words, id, id);
                    goto next;
                }
                function = Bmi2.X64.ParallelBitExtract(function, mask);
                argument = Bmi2.X64.ParallelBitExtract(argument, mask);
                ulong hash = HashOf(function, argument);
                nint at = SlotOf(hash, ref extent), end;
                if (SlotAt(ref table, at).Hash == (uint)hash) goto AppSame;
                if (SlotAt(ref table, at).Term == 0) goto AppNew;
                end = at + MostSteps;

                AppNext:
                at++;
                if (at == end) goto AppNamed;
                if (SlotAt(ref table, at).Hash == (uint)hash) goto AppSame;
                if (SlotAt(ref table, at).Term != 0) goto AppNext;

                AppNew:
                SlotAt(ref table, at).Term = (uint)id;
                SlotAt(ref table, at).Hash = (uint)hash;
                AppNamed:
                Put(ref words, id, id);
                if (++id != extent.Count) continue;
                return;

                AppSame:
                nint term = (nint)SlotAt(ref table, at).Term;
                if (IsApp(term, function, argument, ref nodes, ref words))
                {
                    Repeat(term, ref words);
                    Put(ref words, id, term);
                    goto next;
                }
                // Two terms with one hash, or a free slot and a hash of zero. That is rare
                // enough to work out again what need not be kept while terms are compared.
                ulong again = Again(function, argument, 0, at, app: true);
                hash = (uint)again;
                at = (nint)(again >> 32);
                end = SlotOf(hash, ref extent) + MostSteps;
                if (SlotAt(ref table, at).Term != 0) goto AppNext;
                goto AppNew;
            }
            if ((byte)Field(ref nodes, node, 0) is (byte)ExprKind.Lam or (byte)ExprKind.ForallE)
            {
                ulong first = WordOf(ref words, Field(ref nodes, node, 2));
                ulong second = WordOf(ref words, Field(ref nodes, node, 3));
                ulong own = OwnMask(ref Unsafe.Add(ref words, id));
                // Nothing is claimed, or the term is closed.
                if ((long)own < (long)Support)
                {
                    Put(ref words, id, id);
                    goto next;
                }
                first = Bmi2.X64.ParallelBitExtract(first, own);
                second = Bmi2.X64.ParallelBitExtract(second, BodyMask(own));
                // Kind and binder annotation, and the name.
                ulong rest = ((ulong)(ushort)Field(ref nodes, node, 0) << 32) | Field(ref nodes, node, 4);
                ulong hash = HashOf(first, second, rest);
                nint at = SlotOf(hash, ref extent), end;
                if (SlotAt(ref table, at).Hash == (uint)hash) goto BinderSame;
                if (SlotAt(ref table, at).Term == 0) goto BinderNew;
                end = at + MostSteps;

                BinderNext:
                at++;
                if (at == end) goto BinderNamed;
                if (SlotAt(ref table, at).Hash == (uint)hash) goto BinderSame;
                if (SlotAt(ref table, at).Term != 0) goto BinderNext;

                BinderNew:
                SlotAt(ref table, at).Term = (uint)id;
                SlotAt(ref table, at).Hash = (uint)hash;
                BinderNamed:
                Put(ref words, id, id);
                if (++id != extent.Count) continue;
                return;

                BinderSame:
                nint term = (nint)SlotAt(ref table, at).Term;
                if (IsBinder(term, first, second, rest, ref nodes, ref words))
                {
                    Repeat(term, ref words);
                    Put(ref words, id, term);
                    goto next;
                }
                // Two terms with one hash, or a free slot and a hash of zero. That is rare
                // enough to work out again what need not be kept while terms are compared.
                ulong again = Again(first, second, rest, at, app: false);
                hash = (uint)again;
                at = (nint)(again >> 32);
                end = SlotOf(hash, ref extent) + MostSteps;
                if (SlotAt(ref table, at).Term != 0) goto BinderNext;
                goto BinderNew;
            }
            Put(ref words, id, (nint)Other(ref Unsafe.As<uint, Node>(ref Unsafe.Add(ref nodes, node)), (uint)id, ref words, ref table, ref extent));

            next:
            if (++id == extent.Count) return;
        }
    }

    // From one place to the next that is tried. An odd number leads to all of them.
    private const uint Stride = 0x2545F49;

    // The first place to look at, by the names of two parts: the top bit of a word's low half, which
    // may be set at any time, does not reach the places. A variable adds what no term does.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint PlaceOf(ulong one, ulong other, ref Extent extent) => (nint)(((uint)one + (uint)other * 8) & extent.LastPlace);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint PlaceAfter(nint place, ref Extent extent) => (nint)(((uint)place + Stride) & extent.LastOfLater);

    // The term at a place that was found taken. Read again, so that the test for a free place, which
    // is all that most terms need, compares in place and keeps nothing.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint TermAt(ref uint places, nint at) => (nint)Volatile.Read(ref Unsafe.Add(ref places, at));

    // The first term has no parts and is never entered, so it marks a free place, as above.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void FillPlaces(ref uint nodes, nint id, ref ulong words, ref uint places, ref Extent extent)
    {
        while (true)
        {
            nint node = id * 5;
            if ((byte)Field(ref nodes, node, 0) == (byte)ExprKind.App)
            {
                ulong function = WordOf(ref words, Field(ref nodes, node, 2));
                ulong argument = WordOf(ref words, Field(ref nodes, node, 3));
                nint at = PlaceOf(function, argument, ref extent);
                // A term about which nothing is claimed may stand here too. It has a part that no
                // other term is named by, so it is like none that is compared with it.
                if (Unsafe.Add(ref places, at) == 0) goto New;
                ulong mask = OwnMask(ref Unsafe.Add(ref words, id));
                if ((long)mask < 0) goto Named;
                function = Bmi2.X64.ParallelBitExtract(function, mask);
                argument = Bmi2.X64.ParallelBitExtract(argument, mask);
                nint term = TermAt(ref places, at);
                int left = MostSteps;
                while (!IsApp(term, function, argument, ref nodes, ref words))
                {
                    at = PlaceAfter(at, ref extent);
                    if (--left == 0) goto Named;
                    term = (nint)Unsafe.Add(ref places, at);
                    if (term == 0) goto New;
                }
                Repeat(term, ref words);
                Put(ref words, id, term);
                goto next;

                New:
                Unsafe.Add(ref places, at) = (uint)id;
                Named:
                Put(ref words, id, id);
                if (++id != extent.Count) continue;
                return;
            }
            if ((byte)Field(ref nodes, node, 0) is (byte)ExprKind.Lam or (byte)ExprKind.ForallE)
            {
                ulong first = WordOf(ref words, Field(ref nodes, node, 2));
                ulong second = WordOf(ref words, Field(ref nodes, node, 3));
                nint at = PlaceOf(second, first, ref extent);
                if (Unsafe.Add(ref places, at) == 0) goto New;
                ulong own = OwnMask(ref Unsafe.Add(ref words, id));
                // Nothing is claimed, or the term is closed.
                if ((long)own < (long)Support) goto Named;
                first = Bmi2.X64.ParallelBitExtract(first, own);
                second = Bmi2.X64.ParallelBitExtract(second, BodyMask(own));
                // Kind and binder annotation, and the name.
                ulong rest = ((ulong)(ushort)Field(ref nodes, node, 0) << 32) | Field(ref nodes, node, 4);
                nint term = TermAt(ref places, at);
                int left = MostSteps;
                while (!IsBinder(term, first, second, rest, ref nodes, ref words))
                {
                    at = PlaceAfter(at, ref extent);
                    if (--left == 0) goto Named;
                    term = (nint)Unsafe.Add(ref places, at);
                    if (term == 0) goto New;
                }
                Repeat(term, ref words);
                Put(ref words, id, term);
                goto next;

                New:
                Unsafe.Add(ref places, at) = (uint)id;
                Named:
                Put(ref words, id, id);
                if (++id != extent.Count) continue;
                return;
            }
            Put(ref words, id, (nint)OtherPlace(ref Unsafe.As<uint, Node>(ref Unsafe.Add(ref nodes, node)), (uint)id, ref words, ref places, ref extent));

            next:
            if (++id == extent.Count) return;
        }
    }

    // As Other, for a table of places.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static uint OtherPlace(ref Node node, uint id, ref ulong words, ref uint places, ref Extent extent)
    {
        if (node.Tag == ExprKind.BVar) return node.A < 31 ? Name : id;
        if (node.Tag != ExprKind.Proj) return id;
        ulong part = WordOf(ref words, node.C);
        if ((long)part < (long)Support) return id;
        ulong first = Bmi2.X64.ParallelBitExtract(part, OwnMask(ref WordOf(ref words, node.C)));
        ref uint nodes = ref extent.Nodes;
        nint at = PlaceOf(part, node.A + node.B, ref extent);
        for (int step = 0; step < MostSteps; step++, at = PlaceAfter(at, ref extent))
        {
            uint term = Unsafe.Add(ref places, at);
            if (term == 0)
            {
                Unsafe.Add(ref places, at) = id;
                break;
            }
            ref Node known = ref Unsafe.As<uint, Node>(ref Unsafe.Add(ref nodes, (nint)term * 5));
            if (known.Tag != ExprKind.Proj || known.Binder != node.Binder || known.A != node.A || known.B != node.B) continue;
            if (Bmi2.X64.ParallelBitExtract(WordOf(ref words, known.C), OwnMask(ref WordOf(ref words, term))) != first) continue;
            Repeat((nint)term, ref words);
            return term;
        }
        return id;
    }

    // The name of any term but an application, a function or a function type. The parents of a
    // let name it by its own id.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static uint Other(ref Node node, uint id, ref ulong words, ref Slot table, ref Extent extent)
    {
        if (node.Tag == ExprKind.BVar) return node.A < 31 ? Name : id;
        if (node.Tag != ExprKind.Proj) return id;
        // The variables of a projection are those of its structure.
        ulong part = WordOf(ref words, node.C);
        return (long)part < (long)Support ? id : Projection(ref node, id, part, ref words, ref table, ref extent);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static uint Projection(ref Node node, uint id, ulong part, ref ulong words, ref Slot table, ref Extent extent)
    {
        ulong first = Bmi2.X64.ParallelBitExtract(part, OwnMask(ref WordOf(ref words, node.C)));
        ulong second = node.A | ((ulong)node.B << 32);
        ulong rest = (ulong)Unsafe.As<Node, ushort>(ref node) << 32;
        uint hash = (uint)HashOf(first, second, rest);
        nint at = SlotOf(hash, ref extent);
        ref uint nodes = ref extent.Nodes;
        for (int step = 0; step < MostSteps; step++, at++)
        {
            ref Slot slot = ref SlotAt(ref table, at);
            uint term = slot.Term;
            if (term == 0)
            {
                slot.Term = id;
                slot.Hash = hash;
                break;
            }
            nint known = (nint)term * 5;
            if (slot.Hash != hash || (ushort)Field(ref nodes, known, 0) != (ushort)(rest >> 32)
                || (Field(ref nodes, known, 2) | ((ulong)Field(ref nodes, known, 3) << 32)) != second)
                continue;
            if (Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, known, 4)), OwnMask(ref WordOf(ref words, term))) == first)
            {
                Repeat((nint)term, ref words);
                return term;
            }
        }
        return id;
    }
}
#endif
