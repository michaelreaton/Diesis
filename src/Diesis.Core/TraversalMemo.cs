using System;

namespace Diesis;

/// <summary>
/// The per-traversal memo of substitution: results keyed by (node, binder depth).
/// </summary>
/// <remarks>
/// <para>
/// Open addressing with linear probing, and a stamp per slot instead of an empty marker, so that
/// emptying the table is one increment however large it has grown. The memo is pooled and
/// emptied at the start of every traversal, and the pool slot keeps the capacity the largest
/// traversal gave it. A <c>Dictionary</c> was used before, and its <c>Clear</c> zeroes the whole
/// bucket array whenever it holds anything: on <c>perf/magma-list-deep-n21</c> at commit
/// c46906e that memset was 87% of the run, a few hundred thousand buckets cleared for each of
/// millions of traversals of about a dozen nodes.
/// </para>
/// <para>
/// Lean's <c>replace_rec_fn</c> keeps the same map, keyed by object and offset, for one call.
/// </para>
/// </remarks>
public sealed class TraversalMemo
{
    private ulong[] _keys;
    private uint[] _values;
    private uint[] _stamps;
    private uint _stamp = 1;
    private int _count;
    private int _mask;

    /// <param name="expectedEntries">Entries the table holds before it first grows.</param>
    public TraversalMemo(int expectedEntries = 0)
    {
        int slots = 16;
        while (slots < (long)expectedEntries * 2) slots <<= 1;
        _keys = new ulong[slots];
        _values = new uint[slots];
        _stamps = new uint[slots];
        _mask = slots - 1;
    }

    /// <summary>Slots allocated; the table grows before half of them are used.</summary>
    public int Slots => _keys.Length;

    /// <summary>Bytes held by the three slot arrays.</summary>
    public long Bytes => (long)_keys.Length * (sizeof(ulong) + sizeof(uint) + sizeof(uint));

    public int Count => _count;

    /// <summary>Forgets every entry, in constant time.</summary>
    public void Clear()
    {
        _count = 0;
        if (++_stamp == 0)
        {
            // After 2^32 - 1 clears a stamp would repeat; start the stamps again from scratch.
            Array.Clear(_stamps);
            _stamp = 1;
        }
    }

    public bool TryGetValue(ExprId node, int depth, out ExprId value)
    {
        ulong key = Key(node, depth);
        int i = Slot(key);
        while (_stamps[i] == _stamp)
        {
            if (_keys[i] == key)
            {
                value = new ExprId(_values[i]);
                return true;
            }

            i = (i + 1) & _mask;
        }

        value = default;
        return false;
    }

    /// <summary>Records a result, replacing any earlier one for the same key.</summary>
    public void Set(ExprId node, int depth, ExprId value)
    {
        if ((_count + 1) * 2 > _keys.Length) Grow();

        ulong key = Key(node, depth);
        int i = Slot(key);
        while (_stamps[i] == _stamp)
        {
            if (_keys[i] == key)
            {
                _values[i] = value.Value;
                return;
            }

            i = (i + 1) & _mask;
        }

        _stamps[i] = _stamp;
        _keys[i] = key;
        _values[i] = value.Value;
        _count++;
    }

    private static ulong Key(ExprId node, int depth) => ((ulong)(uint)depth << 32) | node.Value;

    private int Slot(ulong key)
    {
        // A 64-bit multiplicative hash; the high bits are the well-mixed ones.
        ulong h = key * 0x9E3779B97F4A7C15UL;
        return (int)(h >> 32) & _mask;
    }

    private void Grow()
    {
        ulong[] keys = _keys;
        uint[] values = _values;
        uint[] stamps = _stamps;
        uint live = _stamp;

        int slots = keys.Length * 2;
        _keys = new ulong[slots];
        _values = new uint[slots];
        _stamps = new uint[slots];
        _mask = slots - 1;
        _stamp = 1;

        for (int j = 0; j < keys.Length; j++)
        {
            if (stamps[j] != live) continue;
            int i = Slot(keys[j]);
            while (_stamps[i] == _stamp) i = (i + 1) & _mask;
            _stamps[i] = _stamp;
            _keys[i] = keys[j];
            _values[i] = values[j];
        }
    }
}
