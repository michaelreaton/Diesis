using System;
using System.Collections.Generic;
#if DIESIS_V5
using System.Globalization;
#else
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
    private readonly struct Entry
    {
        public readonly NameId Prefix;
        public readonly string? Str;   // null iff this is a numeric component
        public readonly long Num;

#if DIESIS_V5
        public readonly uint Hash;

        public Entry(NameId prefix, string? str, long num, uint hash = 0)
#else
        public Entry(NameId prefix, string? str, long num)
#endif
        {
            Prefix = prefix;
            Str = str;
            Num = num;
#if DIESIS_V5
            Hash = hash;
#endif
        }
    }

    private readonly List<Entry> _entries = new();
#if DIESIS_V5
    // A slot holds only a name id. Zero is the anonymous root, which is
    // never inserted, so even a maximum-sized table has an empty slot.
    private int[] _slots = new int[128];
#else
    private readonly record struct Key(int Prefix, string? Str, long Num);
    private readonly Dictionary<Key, NameId> _intern = new();
#endif

    public NameTable()
    {
        // Index 0 is the anonymous root; it has no component of its own.
        _entries.Add(new Entry(default, null, 0));
    }

    public int Count => _entries.Count;

    /// <summary>Appends a string component: <c>prefix.s</c>.</summary>
    public NameId Str(NameId prefix, string s)
    {
        ArgumentNullException.ThrowIfNull(s);
        CheckId(prefix);
#if DIESIS_V5
        return Intern(prefix, s, 0);
#else
        return Intern(new Key(prefix.Value, s, 0), new Entry(prefix, s, 0));
#endif
    }

    /// <summary>Appends a numeric component: <c>prefix.n</c>.</summary>
    public NameId Num(NameId prefix, long n)
    {
        CheckId(prefix);
#if DIESIS_V5
        return Intern(prefix, null, n);
#else
        return Intern(new Key(prefix.Value, null, n), new Entry(prefix, null, n));
#endif
    }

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
    // Scale into the actual array length so the final growth can reach
    // Array.MaxLength even when it is not a power of two.
    private static int Bucket(uint hash, int length) => (int)(((ulong)hash * (uint)length) >> 32);

    private NameId Intern(NameId prefix, string? str, long num)
    {
        uint seed = unchecked((uint)prefix.Value * 0x9E3779B1u);
        uint hash = str is null
            ? System.Numerics.BitOperations.Crc32C(seed, unchecked((ulong)num))
            : System.Numerics.BitOperations.Crc32C(seed, unchecked((uint)str.GetHashCode(StringComparison.Ordinal)));
        int[] slots = _slots;
        int bucket = Bucket(hash, slots.Length);
        while (slots[bucket] != 0)
        {
            int id = slots[bucket];
            Entry e = _entries[id];
            if (e.Hash == hash && e.Prefix == prefix && e.Num == num && e.Str == str)
                return new NameId(id);
            if (++bucket == slots.Length) bucket = 0;
        }

        int fresh = _entries.Count;
        _entries.Add(new Entry(prefix, str, num, hash));
        slots[bucket] = fresh;
        if (fresh >= slots.Length / 2 && slots.Length < Array.MaxLength)
            GrowIndex();
        return new NameId(fresh);
    }

    private void GrowIndex()
    {
        int length = (int)Math.Min(Array.MaxLength, 2L * _slots.Length);
        var next = new int[length];
        for (int id = 1; id < _entries.Count; id++)
        {
            int bucket = Bucket(_entries[id].Hash, length);
            while (next[bucket] != 0)
                if (++bucket == length) bucket = 0;
            next[bucket] = id;
        }
        _slots = next;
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
        Entry e = _entries[id.Value];
        prefix = e.Prefix;
        str = e.Str;
        num = e.Num;
        return !id.IsAnonymous;
    }

    /// <summary>Renders the dotted form. For diagnostics only — never for identity.</summary>
    public string Format(NameId id)
    {
        CheckId(id);
        if (id.IsAnonymous)
            return "[anonymous]";

#if DIESIS_V5
        // Measure, then write each component once into a string of exactly that length,
        // last component first.
        int length = -1;
        for (NameId n = id; !n.IsAnonymous;)
        {
            Entry e = _entries[n.Value];
            length = checked(length + 1 + (e.Str?.Length ?? NumberLength(e.Num)));
            n = e.Prefix;
        }
        return string.Create(length, (Table: this, Id: id), static (span, state) =>
        {
            int end = span.Length;
            for (NameId n = state.Id; !n.IsAnonymous;)
            {
                Entry e = state.Table._entries[n.Value];
                if (e.Str is { } s)
                {
                    end -= s.Length;
                    s.CopyTo(span[end..]);
                }
                else
                {
                    int digits = NumberLength(e.Num);
                    end -= digits;
                    e.Num.TryFormat(span.Slice(end, digits), out _, default, CultureInfo.InvariantCulture);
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

    private void CheckId(NameId id)
    {
        if ((uint)id.Value >= (uint)_entries.Count)
            throw new ArgumentOutOfRangeException(nameof(id), id.Value, "NameId is not in this table.");
    }
}
