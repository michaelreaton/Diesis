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
/// that claims nothing, so the arena needs no other copy of the masks once the words are there.
/// </para>
/// <para>
/// Two parts of a term are described by their representatives and by the ranks of their
/// variables among those of the whole term. One bit extract makes both at once, because the
/// extraction mask keeps the representative as it is and leaves out the bit above it. Terms get
/// one representative only where all of this, and every other field, is equal. By induction such
/// terms are equal up to a renaming that keeps the order, so with the same captured values, taken
/// in order, they are the same term. A slot of the table holds a hash and a term, and what the
/// hash suggests is compared with the terms themselves.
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

    /// <summary>One word for each term. Needs <see cref="IsSupported"/>.</summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static ulong[] Number(ReadOnlySpan<Node> terms, int slotCount = 0)
    {
        ulong[] numbers = LargePages.AllocateUninitialized<ulong>(terms.Length);
        int size = slotCount != 0 ? slotCount : SlotsFor(terms.Length);
        Slot[] entries = Table(size);
        Fill(terms, 0, numbers, entries, size);
        LargePages.Discard(entries);
        return numbers;
    }

    // A search goes on past the slot its hash chooses without turning back at the end.
    private static Slot[] Table(int size) => LargePages.Allocate<Slot>(size + MostSteps);

    // The words of all terms from the one given on. Those before it have theirs.
    private static void Fill(ReadOnlySpan<Node> terms, int from, ulong[] numbers, Slot[] entries, int size)
    {
        ArgumentOutOfRangeException.ThrowIfGreaterThan(terms.Length, numbers.Length);
        if (from >= terms.Length) return;
        var extent = new Extent { Count = terms.Length, Slots = ((uint)size - 1) * sizeof(ulong) };
        Fill(ref MemoryMarshal.GetReference(terms), from, ref MemoryMarshal.GetArrayDataReference(numbers),
            ref Unsafe.As<Slot, byte>(ref MemoryMarshal.GetArrayDataReference(entries)), in extent);
    }

    // What the loop over the terms needs once a term. Behind one reference they take one
    // register, and there are not enough for each to have its own.
    private struct Extent
    {
        internal nint Count;
        // The bits of a hash that choose a slot, in bytes from the first.
        internal uint Slots;
    }

    /// <summary>
    /// Numbers the terms of a file on a thread of its own while the file is still being read.
    /// </summary>
    /// <remarks>
    /// One thread goes through the terms in their order, whichever thread that is at the time,
    /// so the words are those that <see cref="Number"/> gives with as many slots. The reader
    /// says how many terms are complete, a block at a time. It never writes to those again and
    /// nothing else reads the words before <see cref="Stop"/> has returned.
    /// </remarks>
    internal sealed class Follower
    {
        // How many terms are numbered between two looks at whether to stop.
        private const int Step = 1 << 15;

        private readonly Node[] _terms;
        private readonly ulong[] _numbers;
        private readonly Slot[] _entries;
        private readonly object _news = new();
        private readonly Thread _thread;
        private int _complete;
        private int _numbered;
        private volatile bool _stop;

        /// <summary>How many slots the table has.</summary>
        internal int Slots { get; }

        /// <summary>Starts with the storage that the reader is about to fill.</summary>
        internal Follower(Node[] terms)
        {
            Slots = SlotsFor(terms.Length);
            _terms = terms;
            _numbers = LargePages.AllocateUninitialized<ulong>(terms.Length);
            _entries = Table(Slots);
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
                    Fill(_terms.AsSpan(0, to), _numbered, _numbers, _entries, Slots);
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
        /// <remarks>The array may go on past the last term, with words that claim nothing.</remarks>
        internal ulong[] Finish(ReadOnlySpan<Node> terms)
        {
            ulong[] numbers = _numbers;
            if (terms.Length <= numbers.Length && numbers.Length - terms.Length <= terms.Length / 8)
            {
                numbers.AsSpan(terms.Length).Fill(Unknown);
            }
            else
            {
                numbers = LargePages.AllocateUninitialized<ulong>(terms.Length);
                LargePages.Move(_numbers, numbers, 0, Math.Min(_numbered, terms.Length));
            }
            Fill(terms, _numbered, numbers, _entries, Slots);
            LargePages.Discard(_entries);
            return numbers;
        }
    }

    // The mask that keeps a name and the ranks of the variables that the word has.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong OwnMask(ref ulong word)
        => ((ulong)Unsafe.Add(ref Unsafe.As<ulong, uint>(ref word), 1) << 32) | Name;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void Fill(ref Node nodes, nint id, ref ulong words, ref byte table, in Extent extent)
    {
        do
        {
            ref Node node = ref Unsafe.Add(ref nodes, id);
            ulong word;
            if (node.Tag == ExprKind.App)
            {
                ulong function = Unsafe.Add(ref words, (nint)node.A);
                ulong argument = Unsafe.Add(ref words, (nint)node.B);
                ulong mask = function | argument;
                if ((long)mask < 0)
                {
                    word = (mask & ~(ulong)uint.MaxValue) | (uint)id;
                }
                else
                {
                    mask = (mask | Name) & ~(ulong)Repeated;
                    function = Bmi2.X64.ParallelBitExtract(function, mask);
                    argument = Bmi2.X64.ParallelBitExtract(argument, mask);
                    uint hash = (uint)Sse42.X64.Crc32(Sse42.X64.Crc32(0, function), argument);
                    ref Slot slot = ref Unsafe.As<byte, Slot>(ref Unsafe.AddByteOffset(ref table, (nint)(hash & extent.Slots)));
                    nint term;
                    while (true)
                    {
                        if (slot.Hash == hash)
                        {
                            term = (nint)slot.Term;
                            // The parts of the earlier term, by rank among its own variables.
                            ref Node known = ref Unsafe.Add(ref nodes, term);
                            ulong own = OwnMask(ref Unsafe.Add(ref words, term));
                            if (known.Tag == ExprKind.App
                                && Bmi2.X64.ParallelBitExtract(Unsafe.Add(ref words, (nint)known.A), own) == function
                                && Bmi2.X64.ParallelBitExtract(Unsafe.Add(ref words, (nint)known.B), own) == argument)
                            {
                                Unsafe.As<ulong, uint>(ref Unsafe.Add(ref words, term)) |= Repeated;
                                break;
                            }
                        }
                        if (slot.Term == 0)
                        {
                            slot.Term = (uint)id;
                            slot.Hash = hash;
                            term = id;
                            break;
                        }
                        slot = ref Unsafe.Add(ref slot, 1);
                        if (Unsafe.AreSame(ref Unsafe.As<Slot, byte>(ref slot), ref Unsafe.AddByteOffset(ref table, (nint)(hash & extent.Slots) + MostSteps * sizeof(ulong))))
                        {
                            term = id;
                            break;
                        }
                    }
                    // The low bits of the mask are those of the name, all ones.
                    word = mask + (ulong)term - Name;
                }
            }
            else
            {
                word = Other((uint)id, ref nodes, ref words, ref table, extent.Slots);
            }
            Unsafe.Add(ref words, id) = word;
            id++;
        }
        while (id != extent.Count);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static ulong Other(uint id, ref Node nodes, ref ulong words, ref byte table, uint slots)
    {
        ref Node node = ref Unsafe.Add(ref nodes, (nint)id);
        ulong parts, body = 0;
        if (node.Tag is ExprKind.Lam or ExprKind.ForallE)
        {
            parts = Unsafe.Add(ref words, (nint)node.A);
            body = Unsafe.Add(ref words, (nint)node.B);
        }
        else if (node.Tag == ExprKind.Proj)
        {
            parts = Unsafe.Add(ref words, (nint)node.C);
        }
        else if (node.Tag == ExprKind.LetE)
        {
            parts = Unsafe.Add(ref words, (nint)node.A) | Unsafe.Add(ref words, (nint)node.B);
            body = Unsafe.Add(ref words, (nint)node.C);
        }
        else
        {
            if (node.Tag != ExprKind.BVar) return id;
            return node.A < 31 ? (Support << (int)node.A) | Name : Unknown | id;
        }
        if ((long)(parts | body) < 0)
        {
            uint wide = (uint)(parts >> 32) | ExprArena.ShiftSupportUnder((uint)(body >> 32));
            return ((ulong)wide << 32) | id;
        }
        uint support = (uint)(parts >> 32) | (uint)(body >> 33);
        // The parents of a let name it by its own id.
        if (support == 0 || node.Tag == ExprKind.LetE) return ((ulong)support << 32) | id;
        return Bound(id, ref nodes, ref words, ref table, slots, support);
    }

    // A binder or projection with loose variables.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static ulong Bound(uint id, ref Node nodes, ref ulong words, ref byte table, uint slots, uint support)
    {
        Describe(ref Unsafe.Add(ref nodes, (nint)id), ref words, support, out ulong first, out ulong second, out ulong rest);
        uint hash = (uint)Sse42.X64.Crc32(Sse42.X64.Crc32(Sse42.X64.Crc32(0, first), second), rest);
        ref Slot slot = ref Unsafe.As<byte, Slot>(ref Unsafe.AddByteOffset(ref table, (nint)(hash & slots)));
        while (slot.Term != 0)
        {
            uint term = slot.Term;
            if (slot.Hash == hash && Unsafe.Add(ref nodes, (nint)term).Tag != ExprKind.App)
            {
                ref ulong word = ref Unsafe.Add(ref words, (nint)term);
                // The kind is a part of the rest. A copy has as many variables, but not the same ones.
                Describe(ref Unsafe.Add(ref nodes, (nint)term), ref words, (uint)(word >> 32), out ulong first2, out ulong second2, out ulong rest2);
                if (first2 == first && second2 == second && rest2 == rest)
                {
                    Unsafe.As<ulong, uint>(ref word) |= Repeated;
                    return ((ulong)support << 32) | term;
                }
            }
            slot = ref Unsafe.Add(ref slot, 1);
            if (Unsafe.AreSame(ref Unsafe.As<Slot, byte>(ref slot), ref Unsafe.AddByteOffset(ref table, (nint)(hash & slots) + MostSteps * sizeof(ulong)))) return ((ulong)support << 32) | id;
        }
        slot.Term = id;
        slot.Hash = hash;
        return ((ulong)support << 32) | id;
    }

    // What a binder or projection consists of, by its own support.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void Describe(ref Node node, ref ulong words, uint support, out ulong first, out ulong second, out ulong rest)
    {
        ulong own = ((ulong)support << 32) | Name;
        // Kind and binder annotation.
        rest = (ulong)Unsafe.As<Node, ushort>(ref node) << 32;
        if (node.Tag == ExprKind.Proj)
        {
            first = Unsafe.Add(ref words, (nint)node.C);
            second = node.A | ((ulong)node.B << 32);
        }
        else
        {
            first = Unsafe.Add(ref words, (nint)node.A);
            // The bound variable of the body gets the lowest rank.
            second = Bmi2.X64.ParallelBitExtract(Unsafe.Add(ref words, (nint)node.B), ((ulong)support << 33) | Support | Name);
            rest |= node.C;
        }
        first = Bmi2.X64.ParallelBitExtract(first, own);
    }
}
#endif
