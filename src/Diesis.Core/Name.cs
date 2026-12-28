// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
#if DIESIS_V5
using System.Buffers;
using System.Buffers.Binary;
using System.Diagnostics.CodeAnalysis;
using System.Globalization;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Text;
using System.Text.Unicode;
#else
using System.Globalization;
using System.Numerics;
using System.Text;
#endif

namespace Diesis;

/// <summary>
/// Index into a <see cref="NameTable"/>. Never a string: names live in a side table so that
/// term nodes stay free of managed references, which is what keeps the term arena invisible
/// to the GC.
/// </summary>
public readonly record struct NameId(int Value)
{
    /// <summary>The root of every hierarchical name. Always index 0 of any table.</summary>
    public static readonly NameId Anonymous = new(0);

    public bool IsAnonymous => Value == 0;

    /// <summary>
    /// The name of no constant: what a slot for a built-in holds until the built-in is admitted.
    /// The anonymous name cannot serve for that, because a declaration may have it.
    /// </summary>
    internal static readonly NameId None = new(-1);

    internal bool IsNone => Value < 0;
}

/// <summary>
/// Interned hierarchical names, as in Lean: a name is a chain of string or numeric
/// components hanging off <see cref="NameId.Anonymous"/> (<c>Nat.succ</c>, <c>foo.1.bar</c>).
/// </summary>
/// <remarks>
/// Interning gives name comparison as an integer compare, which matters because names are
/// compared constantly during constant lookup and delta unfolding.
///
/// Not thread-safe for writes. The intended lifecycle is single-threaded construction during
/// loading, after which the table is only read — reads are safe once writing has stopped.
/// </remarks>
public sealed class NameTable
{
    internal readonly struct Entry
    {
        public readonly NameId Prefix;
#if DIESIS_V5
        public readonly uint Hash;
        // >= 0: UTF-8 byte length in _slabs (Data is global slab offset).
        // -1: numeric component (Data is Num).
        // -2: valid UTF-8 component longer than SlabSize, stored in _extraStrings[(int)Data].
        // -3: invalid UTF-16 string (unpaired surrogate), stored in _extraStrings[(int)Data].
        // -4: numeric component of 2^63 or more, its digits stored in _extraStrings[(int)Data].
        public readonly int StrLen;
        public readonly long Data;

        public Entry(NameId prefix, uint hash, int strLen, long data)
        {
            Prefix = prefix;
            Hash = hash;
            StrLen = strLen;
            Data = data;
        }
#else
        public readonly string? Str;   // null iff this is a numeric component below 2^63
        public readonly long Num;      // 1 with a string: Str is the digits of a number of 2^63 or more

        public Entry(NameId prefix, string? str, long num)
        {
            Prefix = prefix;
            Str = str;
            Num = num;
        }
#endif
    }

#if DIESIS_V5
    private const int SlabShift = 18;
    private const int SlabSize = 1 << SlabShift;
    private const int SlabMask = SlabSize - 1;

    private Entry[] _entries = new Entry[128];
    private int _entryCount;
    // A slot holds only a name id. Zero is the anonymous root, which is
    // never inserted, so even a maximum-sized table has an empty slot.
    private int[] _slots = new int[256];
    private uint _slotMask = 255u;
    private byte[][] _slabs = [];
    private byte[]? _curSlab;
    private int _slabIndex = -1;
    private int _slabPos;
    private List<string>? _extraStrings;
#else
    private readonly List<Entry> _entries = new();
    private readonly record struct Key(int Prefix, string? Str, long Num);
    private readonly Dictionary<Key, NameId> _intern = new();
#endif

    public NameTable()
    {
        // Index 0 is the anonymous root; it has no component of its own.
#if DIESIS_V5
        _entries[0] = new Entry(default, 0, -1, 0);
        _entryCount = 1;
#else
        _entries.Add(new Entry(default, null, 0));
#endif
    }

    // In a branch, the table it lies over and how many names that one has. The entries of a
    // branch are its own names alone: the one at place i has the number _from + i - 1, and what
    // it extends is given by such a number too, of either table.
    private readonly NameTable? _below;
    private readonly int _from;
    private bool _hasBranches;

    private NameTable(NameTable below) : this()
    {
        _below = below;
        _from = below.Count;
    }

    /// <summary>
    /// A table that begins with the names of this one, under the same numbers, and goes on by
    /// itself. From now on this one takes no new name, so any number of threads may read it, each
    /// through a branch of its own.
    /// </summary>
    public NameTable Branch()
    {
        if (_below is not null)
            throw new InvalidOperationException("A branch of a name table cannot be branched again.");
        _hasBranches = true;
        return new NameTable(this);
    }

    /// <summary>The number of the name that is entered at this place of the table itself.</summary>
    private NameId Numbered(NameId place) => _below is null ? place : new NameId(_from + place.Value - 1);

    private static NameId Known(NameId found)
        => found.IsNone ? throw new InvalidOperationException("The table of names has branches and takes no new name.") : found;

#if DIESIS_V5
    public int Count => _below is null ? _entryCount : _from + _entryCount - 1;

    // How many entries there can be, the anonymous name among them. Only tests give a smaller number.
    private readonly int _most = Array.MaxLength;

    internal NameTable(int most) : this() => _most = most;

    /// <summary>Pre-sizes internal arrays before bulk-loading an export of known size.</summary>
    internal void ExpectNames(int expected)
    {
        if (expected <= _entries.Length) return;
        int entryCap = 128;
        while (entryCap < expected && entryCap < (1 << 24)) entryCap <<= 1;
        if (entryCap > _entries.Length) Array.Resize(ref _entries, entryCap);

        int slotCap = entryCap << 1;
        if (slotCap > _slots.Length)
        {
            if (_entryCount <= 1)
            {
                _slots = LargePages.NewArray<int>(slotCap);
                _slotMask = (uint)(slotCap - 1);
            }
            else
            {
                GrowIndexTo(slotCap);
            }
        }
        if (_slabIndex < 0)
        {
            _slabs = new byte[4][];
            _curSlab = new byte[SlabSize];
            _slabs[0] = _curSlab;
            _slabIndex = 0;
            _slabPos = 0;
        }
    }
#else
    public int Count => _below is null ? _entries.Count : _from + _entries.Count - 1;
#endif

    /// <summary>Appends a string component: <c>prefix.s</c>.</summary>
    public NameId Str(NameId prefix, string s)
    {
        ArgumentNullException.ThrowIfNull(s);
        CheckId(prefix);
        if (_hasBranches) return Known(Find(prefix, s));
        if (_below is not null && prefix.Value < _from && _below.Find(prefix, s) is { IsNone: false } there) return there;
#if DIESIS_V5
        return Numbered(InternString(prefix, s));
#else
        return Numbered(Intern(new Key(prefix.Value, s, 0), new Entry(prefix, s, 0)));
#endif
    }

#if DIESIS_V5
    /// <summary>
    /// Appends a string component from validated UTF-8 bytes without allocating a managed string.
    /// Equivalent to <see cref="Str(NameId, string)"/> on the decoded text.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal NameId StrUtf8(NameId prefix, ReadOnlySpan<byte> utf8)
    {
        CheckId(prefix);
        if (_below is not null || _hasBranches) return Str(prefix, Encoding.UTF8.GetString(utf8));
        return InternUtf8(prefix, utf8);
    }

    /// <summary>
    /// For a reader that enters a few names itself, by the rules of <see cref="StrUtf8Unchecked"/> and
    /// <see cref="InternPlainNum"/>: how many there is room for in every table, each with 32 bytes
    /// of text. It writes the entries from <paramref name="next"/> on, and says with
    /// <see cref="EnteredNames"/> how far it came before anything else is asked of the table.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int RoomForNames(out Entry[] entries, out int[] slots, out uint mask, out byte[] slab, out int slabPos, out int next)
    {
        entries = _entries;
        slots = _slots;
        mask = _slotMask;
        slab = _curSlab ?? [];
        slabPos = _slabPos;
        next = _entryCount;
        // A zero mask is a table that is not a power of two, and leaves no room.
        return Math.Min(Math.Min(entries.Length, (int)(mask >> 1)) - next, (slab.Length - slabPos) >> 5);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void EnteredNames(int next, int slabPos)
    {
        _entryCount = next;
        _slabPos = slabPos;
    }

    /// <summary>What an entry keeps for the place of a text in the slab being filled.</summary>
    internal long SlabOrigin => (long)_slabIndex << SlabShift;

    /// <summary><see cref="NumUnchecked"/>, with the rare cases left to it.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal NameId InternPlainNum(NameId prefix, long num)
    {
        uint hash = BitOperations.Crc32C(unchecked((uint)prefix.Value * 0x9E3779B1u), unchecked((ulong)num));
        return TryFreeSlot(hash, out int fresh, out nint bucket)
            ? Enter(new Entry(prefix, hash, -1, num), fresh, bucket)
            : InternNumCold(prefix, num);
    }

    // The free slot where a name with this hash goes, when nothing has to grow and no entry on
    // the way has the hash.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryFreeSlot(uint hash, out int fresh, out nint bucket)
    {
        uint mask = _slotMask;
        fresh = _entryCount;
        bucket = (nint)(hash & mask);
        Entry[] entries = _entries;
        // A zero mask is a table that is not a power of two.
        if (mask == 0u || (uint)fresh >= (uint)entries.Length || (uint)fresh >= (mask >> 1)) return false;
        ref int slots = ref MemoryMarshal.GetArrayDataReference(_slots);
        int id;
        while ((id = Unsafe.Add(ref slots, bucket)) != 0)
        {
            if (Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(entries), (nint)(uint)id).Hash == hash) return false;
            bucket = (nint)(((uint)bucket + 1u) & mask);
        }
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private NameId Enter(Entry entry, int fresh, nint bucket)
    {
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_entries), (nint)(uint)fresh) = entry;
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_slots), bucket) = fresh;
        _entryCount = fresh + 1;
        return new NameId(fresh);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private NameId InternNumCold(NameId prefix, long num) => InternNum(prefix, num);

    /// <summary>
    /// Fast path for callers (e.g. ExportReader) whose <paramref name="prefix"/> was already
    /// produced by this <see cref="NameTable"/> and therefore guaranteed in <c>0.._entryCount-1</c>.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal NameId StrUtf8Unchecked(NameId prefix, ReadOnlySpan<byte> utf8) => InternUtf8(prefix, utf8);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal NameId NumUnchecked(NameId prefix, long n) => InternNum(prefix, n);
#endif

    /// <summary>Appends a numeric component of any size: a component is a natural number in Lean.</summary>
    public NameId Num(NameId prefix, BigInteger n)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        if (n <= long.MaxValue) return Num(prefix, (long)n);
        CheckId(prefix);
        string digits = n.ToString(CultureInfo.InvariantCulture);
        if (_hasBranches) return Known(FindLargeNumber(prefix, digits));
        if (_below is not null && prefix.Value < _from && _below.FindLargeNumber(prefix, digits) is { IsNone: false } there) return there;
#if DIESIS_V5
        return Numbered(InternExtraString(prefix, digits, -4));
#else
        return Numbered(Intern(new Key(prefix.Value, digits, 1), new Entry(prefix, digits, 1)));
#endif
    }

    // The name prefix.n for a number of 2^63 or more, given by its digits, as Find.
    private NameId FindLargeNumber(NameId prefix, string digits)
    {
#if DIESIS_V5
        return Find(prefix, CharHash(Seed(prefix), digits), -4, default, digits, 0);
#else
        return _intern.TryGetValue(new Key(prefix.Value, digits, 1), out NameId id) ? id : NameId.None;
#endif
    }

    /// <summary>
    /// The digits of the last component of a name if it is a number of 2^63 or more.
    /// <see cref="TryDecompose"/> has no room for one and gives -1, so whoever reads numbers there
    /// asks here too.
    /// </summary>
    public bool TryGetLargeNumber(NameId id, out string digits)
    {
        CheckId(id);
        if (_below is not null && id.Value < _from) return _below.TryGetLargeNumber(id, out digits);
        Entry e = _entries[_below is null ? id.Value : id.Value - _from + 1];
#if DIESIS_V5
        bool large = e.StrLen == -4;
        digits = large ? _extraStrings![(int)e.Data] : "";
#else
        bool large = e.Str is not null && e.Num == 1;
        digits = large ? e.Str! : "";
#endif
        return large;
    }

    /// <summary>Appends a numeric component: <c>prefix.n</c>.</summary>
    public NameId Num(NameId prefix, long n)
    {
        CheckId(prefix);
        if (_hasBranches) return Known(Find(prefix, n));
        if (_below is not null && prefix.Value < _from && _below.Find(prefix, n) is { IsNone: false } there) return there;
#if DIESIS_V5
        return Numbered(InternNum(prefix, n));
#else
        return Numbered(Intern(new Key(prefix.Value, null, n), new Entry(prefix, null, n)));
#endif
    }

    /// <summary>The name <c>prefix.s</c>, or <see cref="NameId.None"/> when it is not in this table. Enters nothing.</summary>
    /// <remarks>Of a table that is no branch.</remarks>
    internal NameId Find(NameId prefix, string s)
    {
#if DIESIS_V5
        byte[] utf8;
        try
        {
            utf8 = Strict.GetBytes(s);
        }
        catch (EncoderFallbackException)
        {
            return Find(prefix, CharHash(Seed(prefix), s), -3, default, s, 0);
        }
        return utf8.Length > SlabSize
            ? Find(prefix, ByteHash(Seed(prefix), utf8), -2, default, s, 0)
            : Find(prefix, ByteHash(Seed(prefix), utf8), utf8.Length, utf8, null, 0);
#else
        return _intern.TryGetValue(new Key(prefix.Value, s, 0), out NameId id) ? id : NameId.None;
#endif
    }

    /// <summary>The name <c>prefix.n</c>, or <see cref="NameId.None"/> when it is not in this table. Enters nothing.</summary>
    /// <remarks>Of a table that is no branch.</remarks>
    internal NameId Find(NameId prefix, long n)
    {
#if DIESIS_V5
        return Find(prefix, BitOperations.Crc32C(Seed(prefix), unchecked((ulong)n)), -1, default, null, n);
#else
        return _intern.TryGetValue(new Key(prefix.Value, null, n), out NameId id) ? id : NameId.None;
#endif
    }

#if DIESIS_V5
    // A string that is no valid UTF-16 has no UTF-8 text, and is kept as it is.
    private static readonly UTF8Encoding Strict = new(false, throwOnInvalidBytes: true);

    private static uint Seed(NameId prefix) => unchecked((uint)prefix.Value * 0x9E3779B1u);

    // The hash and the kind (Entry.StrLen) as the function that enters such a name has them.
    private NameId Find(NameId prefix, uint hash, int kind, ReadOnlySpan<byte> utf8, string? text, long number)
    {
        for (int bucket = Bucket(hash, _slotMask, _slots.Length); _slots[bucket] is > 0 and var id;)
        {
            ref readonly Entry e = ref _entries[id];
            if (e.Hash == hash && e.StrLen == kind && e.Prefix == prefix
                && (kind == -1 ? e.Data == number
                    : kind < 0 ? string.Equals(_extraStrings![(int)e.Data], text, StringComparison.Ordinal)
                    : SlabSpan(e.Data, kind).SequenceEqual(utf8)))
                return new NameId(id);
            if (++bucket == _slots.Length) bucket = 0;
        }
        return NameId.None;
    }
#endif

    /// <summary>Builds a dotted name from string components, rooted at anonymous.</summary>
    public NameId FromParts(params string[] parts)
    {
        ArgumentNullException.ThrowIfNull(parts);
        NameId id = NameId.Anonymous;
        for (int i = 0; i < parts.Length; i++)
            id = Str(id, parts[i]);
        return id;
    }

#if DIESIS_V5
    // Scale into the actual array length when the table grows to Array.MaxLength (non-power-of-two).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int Bucket(uint hash, uint mask, int length)
        => mask != 0u ? (int)(hash & mask) : (int)(((ulong)hash * (uint)length) >> 32);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ReadOnlySpan<byte> SlabSpan(long offset, int length)
        => _slabs[(int)(offset >> SlabShift)].AsSpan((int)(offset & SlabMask), length);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private long AppendSlab(ReadOnlySpan<byte> utf8)
    {
        int len = utf8.Length;
        byte[]? cur = _curSlab;
        int pos = _slabPos;
        if (cur is not null && (uint)pos <= (uint)cur.Length && (uint)len <= (uint)(cur.Length - pos))
        {
            if (len <= 16)
            {
                ref byte src = ref MemoryMarshal.GetReference(utf8);
                ref byte dst = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cur), (nint)pos);
                if (len >= 8)
                {
                    Unsafe.WriteUnaligned(ref dst, Unsafe.ReadUnaligned<ulong>(ref src));
                    Unsafe.WriteUnaligned(ref Unsafe.Add(ref dst, len - 8), Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref src, len - 8)));
                }
                else if (len >= 4)
                {
                    Unsafe.WriteUnaligned(ref dst, Unsafe.ReadUnaligned<uint>(ref src));
                    Unsafe.WriteUnaligned(ref Unsafe.Add(ref dst, len - 4), Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref src, len - 4)));
                }
                else if (len >= 2)
                {
                    Unsafe.WriteUnaligned(ref dst, Unsafe.ReadUnaligned<ushort>(ref src));
                    Unsafe.WriteUnaligned(ref Unsafe.Add(ref dst, len - 2), Unsafe.ReadUnaligned<ushort>(ref Unsafe.Add(ref src, len - 2)));
                }
                else if (len == 1)
                {
                    dst = src;
                }
            }
            else
            {
                utf8.CopyTo(cur.AsSpan(pos, len));
            }
            _slabPos = pos + len;
            return ((long)_slabIndex << SlabShift) | (uint)pos;
        }
        return AppendSlabSlow(utf8);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private long AppendSlabSlow(ReadOnlySpan<byte> utf8)
    {
        int len = utf8.Length;
        if (_slabIndex < 0)
        {
            int initial = 2048;
            while (initial < len && initial < SlabSize) initial <<= 1;
            _slabs = new byte[4][];
            _curSlab = new byte[initial];
            _slabs[0] = _curSlab;
            _slabIndex = 0;
            _slabPos = 0;
        }
        else if (_slabPos + len > _slabs[_slabIndex].Length)
        {
            if (_slabIndex == 0 && _slabs[0].Length < SlabSize)
            {
                int next = _slabs[0].Length;
                while (next < _slabPos + len && next < SlabSize) next <<= 1;
                if (_slabPos + len <= next)
                {
                    Array.Resize(ref _slabs[0], next);
                    _curSlab = _slabs[0];
                }
                else
                {
                    AllocateNextSlab();
                }
            }
            else
            {
                AllocateNextSlab();
            }
        }

        int pos = _slabPos;
        utf8.CopyTo(_curSlab!.AsSpan(pos, len));
        _slabPos = pos + len;
        return ((long)_slabIndex << SlabShift) | (uint)pos;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void AllocateNextSlab()
    {
        int nextIdx = _slabIndex + 1;
        if (nextIdx == _slabs.Length)
            Array.Resize(ref _slabs, _slabs.Length * 2);
        byte[] next = new byte[SlabSize];
        _slabs[nextIdx] = next;
        _curSlab = next;
        _slabIndex = nextIdx;
        _slabPos = 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private NameId InternNum(NameId prefix, long num)
    {
        uint seed = unchecked((uint)prefix.Value * 0x9E3779B1u);
        uint hash = BitOperations.Crc32C(seed, unchecked((ulong)num));
        int[] slots = _slots;
        uint mask = _slotMask;
        Entry[] entries = _entries;
        ref int slotsBase = ref MemoryMarshal.GetArrayDataReference(slots);
        ref Entry entriesBase = ref MemoryMarshal.GetArrayDataReference(entries);
        int bucket;
        if (mask != 0u)
        {
            bucket = (int)(hash & mask);
            while (true)
            {
                int id = Unsafe.Add(ref slotsBase, (nint)(uint)bucket);
                if (id == 0) break;
                ref readonly Entry e = ref Unsafe.Add(ref entriesBase, (nint)(uint)id);
                if (e.Hash == hash && e.StrLen == -1 && e.Prefix == prefix && e.Data == num)
                    return new NameId(id);
                bucket = (int)(((uint)bucket + 1u) & mask);
            }
        }
        else
        {
            bucket = Bucket(hash, mask, slots.Length);
            while (true)
            {
                int id = slots[bucket];
                if (id == 0) break;
                ref readonly Entry e = ref entries[id];
                if (e.Hash == hash && e.StrLen == -1 && e.Prefix == prefix && e.Data == num)
                    return new NameId(id);
                if (++bucket == slots.Length) bucket = 0;
            }
        }

        int fresh = _entryCount;
        if (fresh == entries.Length) entries = GrowEntries();
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(entries), (nint)(uint)fresh) = new Entry(prefix, hash, -1, num);
        _entryCount = fresh + 1;
        Unsafe.Add(ref slotsBase, (nint)(uint)bucket) = fresh;
        if (fresh >= (slots.Length >> 1) && slots.Length < Array.MaxLength)
            GrowIndex();
        return new NameId(fresh);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private NameId InternUtf8(NameId prefix, ReadOnlySpan<byte> utf8)
    {
        int len = utf8.Length;
        if (len > SlabSize)
            return InternLongUtf8(prefix, utf8);

        uint seed = unchecked((uint)prefix.Value * 0x9E3779B1u);
        uint hash = ByteHash(seed, utf8);
        int[] slots = _slots;
        uint mask = _slotMask;
        Entry[] entries = _entries;
        ref int slotsBase = ref MemoryMarshal.GetArrayDataReference(slots);
        ref Entry entriesBase = ref MemoryMarshal.GetArrayDataReference(entries);
        int bucket;
        if (mask != 0u)
        {
            bucket = (int)(hash & mask);
            while (true)
            {
                int id = Unsafe.Add(ref slotsBase, (nint)(uint)bucket);
                if (id == 0) break;
                ref readonly Entry e = ref Unsafe.Add(ref entriesBase, (nint)(uint)id);
                if (e.Hash == hash && e.StrLen == len && e.Prefix == prefix
                    && SlabSpan(e.Data, len).SequenceEqual(utf8))
                    return new NameId(id);
                bucket = (int)(((uint)bucket + 1u) & mask);
            }
        }
        else
        {
            bucket = Bucket(hash, mask, slots.Length);
            while (true)
            {
                int id = slots[bucket];
                if (id == 0) break;
                ref readonly Entry e = ref entries[id];
                if (e.Hash == hash && e.StrLen == len && e.Prefix == prefix
                    && SlabSpan(e.Data, len).SequenceEqual(utf8))
                    return new NameId(id);
                if (++bucket == slots.Length) bucket = 0;
            }
        }

        long offset = AppendSlab(utf8);
        int fresh = _entryCount;
        if (fresh == entries.Length) entries = GrowEntries();
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(entries), (nint)(uint)fresh) = new Entry(prefix, hash, len, offset);
        _entryCount = fresh + 1;
        Unsafe.Add(ref slotsBase, (nint)(uint)bucket) = fresh;
        if (fresh >= (slots.Length >> 1) && slots.Length < Array.MaxLength)
            GrowIndex();
        return new NameId(fresh);
    }

    private NameId InternString(NameId prefix, string str)
    {
        if (str.Length <= 160)
        {
            Span<byte> buf = stackalloc byte[480];
            OperationStatus status = Utf8.FromUtf16(str, buf, out _, out int written, replaceInvalidSequences: false);
            if (status == OperationStatus.Done)
                return InternUtf8(prefix, buf[..written]);
            return InternInvalidUtf16(prefix, str);
        }

        int maxBytes = Encoding.UTF8.GetMaxByteCount(str.Length);
        byte[] rented = ArrayPool<byte>.Shared.Rent(maxBytes);
        try
        {
            OperationStatus status = Utf8.FromUtf16(str, rented, out _, out int written, replaceInvalidSequences: false);
            if (status == OperationStatus.Done)
                return InternUtf8(prefix, rented.AsSpan(0, written));
            return InternInvalidUtf16(prefix, str);
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(rented);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private NameId InternLongUtf8(NameId prefix, ReadOnlySpan<byte> utf8)
    {
        string text = Encoding.UTF8.GetString(utf8);
        uint seed = unchecked((uint)prefix.Value * 0x9E3779B1u);
        uint hash = ByteHash(seed, utf8);
        int[] slots = _slots;
        uint mask = _slotMask;
        Entry[] entries = _entries;
        int bucket = Bucket(hash, mask, slots.Length);
        while (true)
        {
            int id = slots[bucket];
            if (id == 0) break;
            ref readonly Entry e = ref entries[id];
            if (e.Hash == hash && e.StrLen == -2 && e.Prefix == prefix
                && string.Equals(_extraStrings![(int)e.Data], text, StringComparison.Ordinal))
                return new NameId(id);
            if (++bucket == slots.Length) bucket = 0;
        }

        _extraStrings ??= [];
        int extraIdx = _extraStrings.Count;
        _extraStrings.Add(text);
        int fresh = _entryCount;
        if (fresh == entries.Length) entries = GrowEntries();
        entries[fresh] = new Entry(prefix, hash, -2, extraIdx);
        _entryCount = fresh + 1;
        slots[bucket] = fresh;
        if (fresh >= (slots.Length >> 1) && slots.Length < Array.MaxLength)
            GrowIndex();
        return new NameId(fresh);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private NameId InternInvalidUtf16(NameId prefix, string str) => InternExtraString(prefix, str, -3);

    private NameId InternExtraString(NameId prefix, string str, int kind)
    {
        uint seed = unchecked((uint)prefix.Value * 0x9E3779B1u);
        uint hash = CharHash(seed, str);
        int[] slots = _slots;
        uint mask = _slotMask;
        Entry[] entries = _entries;
        int bucket = Bucket(hash, mask, slots.Length);
        while (true)
        {
            int id = slots[bucket];
            if (id == 0) break;
            ref readonly Entry e = ref entries[id];
            if (e.Hash == hash && e.StrLen == kind && e.Prefix == prefix
                && string.Equals(_extraStrings![(int)e.Data], str, StringComparison.Ordinal))
                return new NameId(id);
            if (++bucket == slots.Length) bucket = 0;
        }

        _extraStrings ??= [];
        int extraIdx = _extraStrings.Count;
        _extraStrings.Add(str);
        int fresh = _entryCount;
        if (fresh == entries.Length) entries = GrowEntries();
        entries[fresh] = new Entry(prefix, hash, kind, extraIdx);
        _entryCount = fresh + 1;
        slots[bucket] = fresh;
        if (fresh >= (slots.Length >> 1) && slots.Length < Array.MaxLength)
            GrowIndex();
        return new NameId(fresh);
    }

    // Whole words from the start, then the last eight bytes, which may overlap the word before.
    // Fewer than eight bytes are one word, zero above them. Equal hashes only lead to a full compare.
    // ExportReader.ConsumeNameRun computes the same value from text it may read past.
    private static uint ByteHash(uint seed, ReadOnlySpan<byte> bytes)
    {
        int len = bytes.Length;
        uint hash = unchecked(seed + (uint)len);
        if (len < 8)
        {
            ulong word = 0;
            for (int k = len - 1; k >= 0; k--) word = (word << 8) | bytes[k];
            return BitOperations.Crc32C(hash, word);
        }
        for (int i = 0; i + 8 < len; i += 8)
            hash = BitOperations.Crc32C(hash, BinaryPrimitives.ReadUInt64LittleEndian(bytes[i..]));
        return BitOperations.Crc32C(hash, BinaryPrimitives.ReadUInt64LittleEndian(bytes[(len - 8)..]));
    }

    private static uint CharHash(uint seed, string str)
    {
        ReadOnlySpan<char> chars = str;
        ReadOnlySpan<ulong> words = System.Runtime.InteropServices.MemoryMarshal.Cast<char, ulong>(chars);
        uint hash = seed;
        for (int i = 0; i < words.Length; i++)
            hash = BitOperations.Crc32C(hash, words[i]);
        ulong tail = 0;
        for (int i = words.Length * 4; i < chars.Length; i++)
            tail = (tail << 16) | chars[i];
        return BitOperations.Crc32C(hash, tail | ((ulong)chars.Length << 48));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private Entry[] GrowEntries()
    {
        int used = _entries.Length;
        int length = (int)Math.Min(_most, 2L * used);
        // Whoever asked writes behind the last entry without looking again.
        if (length <= used)
            throw new ArenaCapacityException($"The table of names is full: it cannot hold more than {_most:N0} names.",
                (long)used * Unsafe.SizeOf<Entry>(), (long)_most * Unsafe.SizeOf<Entry>());
        Array.Resize(ref _entries, length);
        // Zero either way, and unused until the names grow into it.
        LargePages.DiscardRange(_entries, used, _entries.Length - used);
        return _entries;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowIndex()
        => GrowIndexTo((int)Math.Min(Array.MaxLength, 2L * _slots.Length));

    private void GrowIndexTo(int length)
    {
        var next = new int[length];
        uint mask = BitOperations.IsPow2(length) ? (uint)(length - 1) : 0u;
        Entry[] entries = _entries;
        int count = _entryCount;
        for (int id = 1; id < count; id++)
        {
            int bucket = Bucket(entries[id].Hash, mask, length);
            while (next[bucket] != 0)
                if (++bucket == length) bucket = 0;
            next[bucket] = id;
        }
        _slots = next;
        _slotMask = mask;
    }
#else
    private NameId Intern(Key key, Entry entry)
    {
        if (_intern.TryGetValue(key, out NameId existing))
            return existing;

        var id = new NameId(_entries.Count);
        _entries.Add(entry);
        _intern.Add(key, id);
        return id;
    }
#endif

    /// <summary>
    /// The last component of a name and the name it extends: a string component in
    /// <paramref name="str"/>, or a numeric one in <paramref name="num"/> with
    /// <paramref name="str"/> null. False for the anonymous root, which has no component.
    /// </summary>
    /// <remarks>
    /// The structure, unlike <see cref="Format"/>, identifies a name: <c>a.b</c> written as two
    /// components and «a.b» written as one format alike.
    /// </remarks>
    public bool TryDecompose(NameId id, out NameId prefix, out string? str, out long num)
    {
        CheckId(id);
        if (_below is not null && id.Value < _from) return _below.TryDecompose(id, out prefix, out str, out num);
        Entry e = _entries[_below is null ? id.Value : id.Value - _from + 1];
        prefix = e.Prefix;
#if DIESIS_V5
        if (e.StrLen >= 0)
        {
            str = Encoding.UTF8.GetString(SlabSpan(e.Data, e.StrLen));
            num = 0;
        }
        else if (e.StrLen == -1)
        {
            str = null;
            num = e.Data;
        }
        else
        {
            str = e.StrLen == -4 ? null : _extraStrings![(int)e.Data];
            num = e.StrLen == -4 ? -1 : 0;
        }
#else
        bool large = e.Str is not null && e.Num == 1;
        str = large ? null : e.Str;
        num = large ? -1 : e.Num;
#endif
        return !id.IsAnonymous;
    }

#if DIESIS_V5
    /// <summary>The name this one extends. It was entered before it. The root's is the root.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public NameId PrefixOf(NameId id)
        => _below is null ? _entries[id.Value].Prefix
            : id.Value < _from ? _below.PrefixOf(id) : _entries[id.Value - _from + 1].Prefix;
#endif

    private string FormatOfBranch(NameId id)
    {
        var parts = new Stack<string>();
        while (TryDecompose(id, out NameId prefix, out string? str, out long num))
        {
            parts.Push(str ?? (TryGetLargeNumber(id, out string digits) ? digits : num.ToString(CultureInfo.InvariantCulture)));
            id = prefix;
        }
        return string.Join('.', parts);
    }

    /// <summary>Renders the dotted form. For diagnostics only — never for identity.</summary>
    public string Format(NameId id)
    {
        CheckId(id);
        if (id.IsAnonymous)
            return "[anonymous]";
        if (_below is not null) return FormatOfBranch(id);

#if DIESIS_V5
        // Measure, then write each component once into a string of exactly that length,
        // last component first.
        int length = -1;
        for (NameId n = id; !n.IsAnonymous;)
        {
            ref readonly Entry e = ref _entries[n.Value];
            int partLen = e.StrLen >= 0
                ? Encoding.UTF8.GetCharCount(SlabSpan(e.Data, e.StrLen))
                : e.StrLen == -1
                    ? NumberLength(e.Data)
                    : _extraStrings![(int)e.Data].Length;
            length = checked(length + 1 + partLen);
            n = e.Prefix;
        }
        return string.Create(length, (Table: this, Id: id), static (span, state) =>
        {
            int end = span.Length;
            for (NameId n = state.Id; !n.IsAnonymous;)
            {
                ref readonly Entry e = ref state.Table._entries[n.Value];
                if (e.StrLen >= 0)
                {
                    ReadOnlySpan<byte> utf8 = state.Table.SlabSpan(e.Data, e.StrLen);
                    int chars = Encoding.UTF8.GetCharCount(utf8);
                    end -= chars;
                    Encoding.UTF8.GetChars(utf8, span.Slice(end, chars));
                }
                else if (e.StrLen == -1)
                {
                    int digits = NumberLength(e.Data);
                    end -= digits;
                    e.Data.TryFormat(span.Slice(end, digits), out _, default, CultureInfo.InvariantCulture);
                }
                else
                {
                    string s = state.Table._extraStrings![(int)e.Data];
                    end -= s.Length;
                    s.CopyTo(span[end..]);
                }
                n = e.Prefix;
                if (!n.IsAnonymous) span[--end] = '.';
            }
        });
    }

    private static int NumberLength(long num)
    {
        Span<char> digits = stackalloc char[20];
        num.TryFormat(digits, out int written, default, CultureInfo.InvariantCulture);
        return written;
    }
#else
        var sb = new StringBuilder();
        Render(id, sb);
        return sb.ToString();
    }

    private void Render(NameId id, StringBuilder sb)
    {
        if (id.IsAnonymous)
            return;

        Entry e = _entries[id.Value];
        if (!e.Prefix.IsAnonymous)
        {
            Render(e.Prefix, sb);
            sb.Append('.');
        }

        if (e.Str is { } s)
            sb.Append(s);
        else
            sb.Append(e.Num);
    }
#endif

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void CheckId(NameId id)
    {
        if ((uint)id.Value >= (uint)_entryCount)
            CheckIdOfBranch(id.Value);
    }

    // The names of a branch have numbers past its own count.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void CheckIdOfBranch(int value)
    {
        if ((uint)value >= (uint)Count) ThrowInvalidNameId(value);
    }

    [DoesNotReturn]
    private static void ThrowInvalidNameId(int value)
        => throw new ArgumentOutOfRangeException(nameof(value), value, "NameId is not in this table.");
#else
    private void CheckId(NameId id)
    {
        if ((uint)id.Value >= (uint)Count)
            throw new ArgumentOutOfRangeException(nameof(id), id.Value, "NameId is not in this table.");
    }
#endif
}
