#if DIESIS_V5
using System;
using System.Runtime.CompilerServices;

namespace Diesis;

/// <summary>
/// Working storage for one walk over a term: a set of keys seen, a memo of one bit per key and a
/// stack of keys still to visit. It is emptied in constant time and its arrays are kept, so a walk
/// allocates nothing once the arrays have grown to the largest term walked.
/// </summary>
/// <remarks>
/// <para>
/// The walks of the inductive checks looked at every subterm of a constructor type through a fresh
/// <see cref="System.Collections.Generic.HashSet{T}"/>, <see cref="System.Collections.Generic.Stack{T}"/>
/// and, for the memo, a dictionary, for terms that are small and a question that is asked many
/// times. Keys are 64 bits wide so that a walk that tells one term at two binder depths apart,
/// or marks a node as expanded, can fold that into its key.
/// </para>
/// <para>
/// A slot is in use when its stamp equals the current epoch, so that starting a walk makes every
/// slot of the walk before it free at once. An instance serves one walk at a time. Walks that
/// run inside one another take separate instances.
/// </para>
/// </remarks>
internal sealed class TermWalk
{
    /// <summary>The most slots kept after a walk. A larger table is dropped when the walk ends.</summary>
    private const int RetainedSlots = 1 << 16;

    private ulong[] _keys = new ulong[64];
    private uint[] _stamps = new uint[64];
    private byte[] _bits = new byte[64];
    private uint _epoch;
    private int _count;

    private ulong[] _stack = new ulong[64];
    private int _top;
    private byte[] _bitsStack = new byte[64];
    private int _bitsTop;

    /// <summary>The number of keys waiting on the stack.</summary>
    public int Pending => _top;

    /// <summary>Starts a walk: nothing is seen, nothing is remembered, nothing is waiting.</summary>
    public TermWalk Begin()
    {
        if (++_epoch == 0)
        {
            Array.Clear(_stamps);
            _epoch = 1;
        }

        _count = 0;
        _top = 0;
        _bitsTop = 0;
        return this;
    }

    /// <summary>Clears the work and result stacks without clearing the remembered table.</summary>
    public void ClearStacks()
    {
        _top = 0;
        _bitsTop = 0;
    }

    /// <summary>Ends a walk, giving up arrays that a very large one grew.</summary>
    public void End()
    {
        if (_keys.Length > RetainedSlots)
        {
            _keys = new ulong[64];
            _stamps = new uint[64];
            _bits = new byte[64];
            _epoch = 0;
            _count = 0;
        }

        if (_stack.Length > RetainedSlots) _stack = new ulong[64];
        if (_bitsStack.Length > RetainedSlots) _bitsStack = new byte[64];
        _top = 0;
        _bitsTop = 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int Home(ulong key, int mask)
        => (int)(((key * 0x9E3779B97F4A7C15UL) >> 32) & (uint)mask);

    /// <summary>Marks a key seen. False when it already was.</summary>
    public bool Add(ulong key)
    {
        int slot = Find(key);
        if (_stamps[slot] == _epoch) return false;
        Insert(slot, key, 0);
        return true;
    }

    /// <summary>The bit remembered for a key, when one was.</summary>
    public bool TryGet(ulong key, out bool bit)
    {
        int slot = Find(key);
        if (_stamps[slot] == _epoch)
        {
            bit = _bits[slot] != 0;
            return true;
        }

        bit = false;
        return false;
    }

    /// <summary>Remembers a bit for a key, replacing the one it had.</summary>
    public void Set(ulong key, bool bit)
    {
        int slot = Find(key);
        if (_stamps[slot] == _epoch) _bits[slot] = bit ? (byte)1 : (byte)0;
        else Insert(slot, key, bit ? (byte)1 : (byte)0);
    }

    /// <summary>The slot of a key: its own when it is in use, else the first free one that its probe reaches.</summary>
    private int Find(ulong key)
    {
        if (_count * 2 >= _keys.Length) Grow();
        int mask = _keys.Length - 1;
        int slot = Home(key, mask);
        while (_stamps[slot] == _epoch && _keys[slot] != key) slot = (slot + 1) & mask;
        return slot;
    }

    private void Insert(int slot, ulong key, byte bit)
    {
        _stamps[slot] = _epoch;
        _keys[slot] = key;
        _bits[slot] = bit;
        _count++;
    }

    private void Grow()
    {
        ulong[] keys = _keys;
        uint[] stamps = _stamps;
        byte[] bits = _bits;
        int length = keys.Length * 2;
        _keys = new ulong[length];
        _stamps = new uint[length];
        _bits = new byte[length];
        int mask = length - 1;
        for (int i = 0; i < keys.Length; i++)
        {
            if (stamps[i] != _epoch) continue;
            int slot = Home(keys[i], mask);
            while (_stamps[slot] == _epoch) slot = (slot + 1) & mask;
            _stamps[slot] = _epoch;
            _keys[slot] = keys[i];
            _bits[slot] = bits[i];
        }
    }

    /// <summary>Puts a key on the stack.</summary>
    // Growth sits out of line so the push itself is small enough to inline.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void Push(ulong key)
    {
        if (_top == _stack.Length) GrowStack();
        _stack[_top++] = key;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowStack() => Array.Resize(ref _stack, _stack.Length * 2);

    /// <summary>Takes the key last put on the stack.</summary>
    public ulong Pop() => _stack[--_top];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PushBit(bool bit)
    {
        if (_bitsTop == _bitsStack.Length) GrowBitsStack();
        _bitsStack[_bitsTop++] = bit ? (byte)1 : (byte)0;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowBitsStack() => Array.Resize(ref _bitsStack, _bitsStack.Length * 2);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool PopBit() => _bitsStack[--_bitsTop] != 0;
}
#endif
