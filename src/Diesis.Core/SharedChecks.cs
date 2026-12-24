// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Threading;

namespace Diesis;

/// <summary>
/// The declarations that the threads of a check have finished checking, by their type and
/// value, so that a repeat of the same terms on any thread is answered by the check of the
/// earlier one (see <c>TypeChecker.FindCheckedTerms</c>, whose conditions hold here too).
/// </summary>
/// <remarks>
/// <para>
/// <b>Complete.</b> An entry is one 64-bit word: the name of a constant and which list of
/// universe parameters was checked. A thread writes it after its check of that constant has
/// returned, never before, so what another thread has only started is not found here. All else
/// an answer reads is the constant's record, in an environment that is frozen for the round.
/// </para>
/// <para>
/// <b>Visible.</b> The word is written by a compare-and-exchange and read with acquire. The list
/// it refers to was stored before it, in an array that is replaced and never shortened.
/// </para>
/// <para>
/// <b>Valid.</b> A finished check may have read constants of its own round that another thread
/// is still checking, as every check on a fork may. If one of them fails, the round fails and
/// nothing checked in it is accepted, a repeat as little as its original. The first check that
/// throws, whatever it throws, turns the table off for every thread, and the checker that
/// admits empties it before it schedules again. That checker reads confirmed constants only,
/// so it takes an entry only for a constant that has been confirmed.
/// </para>
/// </remarks>
internal sealed class SharedChecks
{
    private const int SlotsAtFirst = 1024, Probes = 16;

    // The name plus one in the low half, the list in the high half. Zero where there is none.
    private long[] _slots = [];
    private NameId[][] _lists = [[]];
    private int _listCount = 1;
    private readonly int[] _listSlots = new int[64];
    private readonly object _gate = new();
    private int _failed;

    // Used by the checker that admits alone, while no fork is in use. No round enters more
    // than it holds, so the forks never need to grow the table.
    private long _entries;
    private uint _top;
    private int _epoch;
    private long _withdrawals;

    /// <summary>
    /// Makes the table ready for a round of these declarations, with no fork in use. Entries
    /// stay from round to round, unless a check failed, a constant was withdrawn, or a rollback
    /// discarded one of their terms, whose id may name another term now.
    /// </summary>
    internal void Prepare(ExprArena arena, Env env, List<ConstantInfo> round)
    {
        if (_entries != 0 && (_failed != 0 || _withdrawals != env.Withdrawals || _top >= (uint)arena.LiveBelow(_epoch)))
        {
            _slots = [];
            _entries = 0;
            _top = 0;
            _lists = [[]];
            _listCount = 1;
            Array.Clear(_listSlots);
        }
        _failed = 0;
        _epoch = arena.Epoch;
        _withdrawals = env.Withdrawals;
        foreach (ConstantInfo c in round)
            if (c.Value is { } value) _top = Math.Max(_top, Math.Max(c.Type.Value, value.Value));

        _entries += round.Count;
        long wanted = Math.Max(SlotsAtFirst, _slots.Length);
        while (wanted < _entries * 2) wanted *= 4;
        if (wanted == _slots.Length || wanted > Array.MaxLength) return;
        long[] old = _slots;
        _slots = LargePages.NewArray<long>((int)wanted);
        foreach (long entry in old)
            if (entry != 0 && env.Find(NameOf(entry)) is { Value: { } value } info)
                for (int at = Home(info.Type, value), n = 0; n < Probes; n++, at = (at + 1) & (_slots.Length - 1))
                    if (_slots[at] == 0)
                    {
                        _slots[at] = entry;
                        break;
                    }
    }

    /// <summary>Turns the table off: a check threw, and nothing found before is carried past it.</summary>
    internal void Fail() => Volatile.Write(ref _failed, 1);

    private static NameId NameOf(long entry) => new((int)entry - 1);

    private int Home(ExprId type, ExprId value)
        => (int)(((((ulong)type.Value << 32) | value.Value) * 0x9E3779B97F4A7C15UL) >> 32) & (_slots.Length - 1);

    /// <summary>
    /// Whether a finished check is also the check of this declaration. Otherwise
    /// <paramref name="place"/> is where it goes once it is checked, over what
    /// <paramref name="seen"/> says was there, or negative when it must not be entered.
    /// </summary>
    internal bool Find(
        Env env, ConstantInfo info, ExprId value, byte[] checkState, byte readableState, out int place, out long seen)
    {
        place = -1;
        seen = 0;
        long[] slots = _slots;
        if (slots.Length == 0 || Volatile.Read(ref _failed) != 0 || _withdrawals != env.Withdrawals) return false;
        for (int at = Home(info.Type, value), n = 0; n < Probes; n++, at = (at + 1) & (slots.Length - 1))
        {
            long entry = Volatile.Read(ref slots[at]);
            if (entry == 0)
            {
                place = at;
                return false;
            }
            if (env.Find(NameOf(entry)) is not { } known || known.Type != info.Type || known.Value != value) continue;

            // A different kind asks other questions, other parameters declare other universes,
            // and an earlier place in the file may not see all that this one saw.
            if (known.Order < info.Order && known.Kind == info.Kind
                && ((uint)known.Order >= (uint)checkState.Length || checkState[known.Order] <= readableState)
                && Volatile.Read(ref _lists)[(int)(entry >> 32)].AsSpan().SequenceEqual(info.LevelParams))
                return true;
            place = at;
            seen = entry;
            return false;
        }
        return false;
    }

    /// <summary>
    /// Enters a declaration whose check has returned, unless another thread has changed the
    /// place since. That can only cost a check.
    /// </summary>
    internal void Enter(int place, long seen, ConstantInfo info, NameId[] checkedParams)
    {
        if ((uint)info.Name.Value >= int.MaxValue) return;
        long entry = ((long)ListOf(checkedParams) << 32) | (uint)(info.Name.Value + 1);
        Interlocked.CompareExchange(ref _slots[place], entry, seen);
    }

    // The table's own copy of this list, which is an earlier one if that is where the last such
    // list went. The array a constant holds is its caller's, who may change it later.
    private int ListOf(NameId[] levelParams)
    {
        if (levelParams.Length == 0) return 0;
        ref int slot = ref _listSlots[(levelParams[0].Value + levelParams.Length) & 63];

        // A list and the array that holds it are stored before the slot that names it, so
        // whoever reads the slot first finds both. Most declarations repeat a list.
        int known = Volatile.Read(ref slot);
        if (known != 0 && Volatile.Read(ref _lists)[known].AsSpan().SequenceEqual(levelParams)) return known;
        lock (_gate)
        {
            if (slot != 0 && _lists[slot].AsSpan().SequenceEqual(levelParams)) return slot;
            if (_listCount == _lists.Length)
            {
                var grown = new NameId[_lists.Length * 2][];
                Array.Copy(_lists, grown, _listCount);
                Volatile.Write(ref _lists, grown);
            }
            _lists[_listCount] = [.. levelParams];
            int entered = _listCount++;
            Volatile.Write(ref slot, entered);
            return entered;
        }
    }
}
#endif
