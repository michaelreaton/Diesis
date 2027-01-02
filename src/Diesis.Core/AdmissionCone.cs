// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using System.Runtime.InteropServices;

namespace Diesis;

/// <summary>
/// Finds, before any check, the declarations of a file that some admission can reach: the ones
/// the terms of an admitted record name, the ones those name in their types and values, and so
/// on. <see cref="TypeChecker.ScheduleCone"/> then has them checked before the next admission,
/// whichever needs them, so that the places of what is checked before the last round ascend.
/// A session of the value checker lasts only as long as they do.
/// </summary>
/// <remarks>
/// <para>
/// <b>A hint.</b> The answer decides when a declaration is checked, never whether. An admission
/// that would read a constant that has not been checked is refused at the lookup
/// (<c>TypeChecker.FindConstant</c>), whatever is said here.
/// </para>
/// <para>
/// <b>One pass.</b> The parts of a term have lower ids than the term, and the terms of a
/// declaration lower ones than a term that names it, in the order files are written in. So one
/// pass over the records from the last to the first meets every term after all that lead to it.
/// The terms a file writes between two records are the later one's own. Those of a record that is
/// reached are read straight through, and of the others only the ones that were marked. A term
/// written there and used by nobody can so add a declaration, which is then only checked earlier.
/// Where a term names a declaration whose terms come later, there is no answer.
/// </para>
/// </remarks>
internal sealed class AdmissionCone
{
    private readonly ExprArena _arena;
    private readonly int[] _recordOf;
    private readonly ulong[] _marked;

    // By record, in file order: where the terms written up to it end, its type and its value.
    private readonly uint[] _end;
    private readonly (ExprId Type, ExprId Value)[] _terms;
    private readonly ulong[] _reached;
    private readonly ulong[] _admitted;
    private int _count;

    /// <param name="arena">The terms of the file, all of them.</param>
    /// <param name="names">How many names the file has.</param>
    /// <param name="records">How many declarations the file has.</param>
    public AdmissionCone(ExprArena arena, int names, int records)
    {
        ArgumentNullException.ThrowIfNull(arena);
        _arena = arena;
        _recordOf = new int[names];
        _marked = new ulong[((long)arena.End + 63) / 64];
        _end = new uint[records];
        _terms = new (ExprId, ExprId)[records];
        _reached = new ulong[((long)records + 63) / 64];
        _admitted = new ulong[_reached.Length];
    }

    /// <summary>The next record is only registered. The first one of a name counts.</summary>
    /// <param name="name">Its name.</param>
    /// <param name="type">Its type.</param>
    /// <param name="value">Its value, or its type once more when it has none.</param>
    public void Registered(NameId name, ExprId type, ExprId value)
    {
        int record = _count++;
        _end[record] = Math.Max(Start(record), Math.Max(type.Value, value.Value) + TermNodes.Step);
        _terms[record] = (type, value);
        if ((uint)name.Value < (uint)_recordOf.Length && _recordOf[name.Value] == 0)
            _recordOf[name.Value] = record + 1;
    }

    /// <summary>The next record is admitted in full. These are its terms.</summary>
    public void Admitted(ReadOnlySpan<ExprId> terms)
    {
        int record = _count++;
        uint end = Start(record);
        foreach (ExprId term in terms)
        {
            Mark(term.Value);
            end = Math.Max(end, term.Value + TermNodes.Step);
        }

        _end[record] = end;
        _admitted[record >> 6] |= 1UL << (record & 63);
    }

    private uint Start(int record) => record == 0 ? 0 : _end[record - 1];

    private void Mark(uint id) => _marked[id >> 6] |= 1UL << (int)(id & 63);

    /// <summary>
    /// The registered declarations an admission can reach, one bit for each by its record, or
    /// null when the file is written in an order that one pass does not cover. Asked once.
    /// </summary>
    public ulong[]? Sweep()
    {
        for (int record = _count - 1; record >= 0; record--)
        {
            uint start = Start(record), end = _end[record];
            if (start == end) continue;
            bool whole = ((_reached[record >> 6] | _admitted[record >> 6]) >> (record & 63) & 1) != 0;
            if (!(whole ? ReadThrough(start, end) : ReadMarked(start, end))) return null;
        }

        return _reached;
    }

    // All terms of a record: what they lead to within it is read anyway.
    private bool ReadThrough(uint start, uint end)
    {
        TermUnit[] loaded = _arena.LoadedNodes;
        if (end > (uint)loaded.Length)
        {
            for (uint id = start; id < end; id += TermNodes.Step)
                if (!Follow(id, in _arena[new ExprId(id)])) return false;
            return true;
        }

        ReadOnlySpan<Node> nodes = MemoryMarshal.Cast<TermUnit, Node>(loaded.AsSpan((int)start, (int)(end - start)));
        for (int i = 0; i < nodes.Length; i++)
        {
            ref readonly Node node = ref nodes[i];
            if (node.Tag is ExprKind.App or ExprKind.Lam or ExprKind.ForallE)
            {
                if (node.A < start) Mark(node.A);
                if (node.B < start) Mark(node.B);
            }
            else if (node.Tag > ExprKind.Sort && !Follow(start + TermNodes.Step * (uint)i, in node))
            {
                return false;
            }
        }

        return true;
    }

    // The marked terms of a record that is not reached itself, from the highest down: a part of
    // a term can lie in the same word, always at a lower bit.
    private bool ReadMarked(uint start, uint end)
    {
        ulong[] marked = _marked;
        int first = (int)(start >> 6), last = (int)((end - 1) >> 6);
        for (int w = last; w >= first; w--)
        {
            ulong mask = ulong.MaxValue;
            if (w == first) mask &= ulong.MaxValue << (int)(start & 63);
            if (w == last) mask &= ulong.MaxValue >> (int)(63 - ((end - 1) & 63));
            while ((marked[w] & mask) is var word && word != 0)
            {
                int bit = BitOperations.Log2(word);
                marked[w] &= ~(1UL << bit);
                uint id = ((uint)w << 6) | (uint)bit;
                if (!Follow(id, in _arena[new ExprId(id)])) return false;
            }
        }

        return true;
    }

    // Marks the parts of a term and what the declaration it names is made of.
    private bool Follow(uint id, in Node node)
    {
        switch (node.Tag)
        {
            case ExprKind.App:
            case ExprKind.Lam:
            case ExprKind.ForallE:
                Mark(node.A);
                Mark(node.B);
                return true;
            case ExprKind.LetE:
                Mark(node.A);
                Mark(node.B);
                Mark(node.C);
                return true;
            case ExprKind.Proj:
                Mark(node.C);
                return Name(id, node.A);
            case ExprKind.Const:
                return Name(id, node.A);
            default:
                return true;
        }
    }

    private bool Name(uint id, uint name)
    {
        if (name >= (uint)_recordOf.Length || _recordOf[name] == 0) return true;
        int record = _recordOf[name] - 1;
        _recordOf[name] = 0;
        _reached[record >> 6] |= 1UL << (record & 63);
        (ExprId type, ExprId value) = _terms[record];
        // Its own terms are then lower too, and the pass has not come to them yet.
        if (type.Value >= id || value.Value >= id) return false;
        Mark(type.Value);
        Mark(value.Value);
        return true;
    }
}
