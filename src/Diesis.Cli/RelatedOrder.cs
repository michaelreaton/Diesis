// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;

namespace Diesis.Cli;

/// <summary>
/// An order for the last round in which declarations with related names are checked together.
/// </summary>
/// <remarks>
/// <para>
/// A checker remembers what it found until its session is full, and then forgets all of it. A
/// file lists the declarations of a namespace in no particular order and in many places, so a
/// session meets the terms of one namespace after another and forgets each before it comes
/// back. Here the declarations are laid out as the tree of their names is, and cut into chunks
/// of about what one session holds.
/// </para>
/// <para>
/// Where a session may go on at any place (<see cref="TypeChecker.NamesOnlyEarlierConstants"/>), that is
/// the order, but for one more step: declarations with the same first instance argument come
/// together. Else, within a chunk they keep the order of the file, because a session goes on only while
/// places in the file ascend then (<c>ValueChecker.PrepareSession</c>). A chunk that begins at an earlier
/// place than the last one ended begins a new session, as any such step does. A session also
/// ends where another built-in becomes trusted, so everything up to the last built-in stays
/// where it was.
/// </para>
/// <para>
/// This is a permutation and nothing else. Which names are related is a guess about cost, and
/// no answer depends on it. What does depend on the order is whether a check against an
/// invalid declaration ends (<see cref="TypeChecker.TryCheckRegistered"/>).
/// </para>
/// </remarks>
internal static class RelatedOrder
{
    internal const int FewestChunks = 8;

    // Declarations with the same first instance often use the same projections and
    // conversions even across namespaces. Keep the name order within each group and
    // visit groups in order of first mention, followed by those without an instance.
    // The low word of the head is only a hint. A collision puts two groups together.
    private static void GroupInstances(int[] holder, int first, ConstantInfo[] file, ExprArena arena)
    {
        var groups = new ushort[ushort.MaxValue + 1];
        var next = new int[groups.Length];
        var groupOf = new ushort[holder.Length];
        int used = 0;
        // A type may have many users and a very long common telescope. Spend at
        // most one visit per term in the file in total on this ordering hint.
        int visits = arena.Count;
        for (int place = first; place < holder.Length; place++)
        {
            ExprId type = file[holder[place] - 1].Type;
            ushort key = 0;
            while (visits > 0)
            {
                visits--;
                ref readonly Node binder = ref arena[type];
                if (binder.Tag != ExprKind.ForallE) break;
                if (binder.Binder == BinderInfo.InstImplicit)
                {
                    ref readonly Node domain = ref arena[new ExprId(binder.A)];
                    key = unchecked((ushort)(domain.Tag == ExprKind.App ? domain.C : binder.A));
                    break;
                }
                type = new ExprId(binder.B);
            }

            // Zero denotes the last group. Each other key gets a distinct number
            // in 1..65535, translated to a zero-based index below.
            if (key != 0 && groups[key] == 0) groups[key] = (ushort)++used;
            ushort group = unchecked((ushort)(groups[key] - 1));
            groupOf[place] = group;
            next[group]++;
        }

        // Every place in the suffix contributed one count. Each goes to the
        // next free place in its own disjoint interval. Leave the prefix alone.
        int start = first;
        for (int i = 0; i < next.Length; i++)
        {
            int size = next[i];
            next[i] = start;
            start += size;
        }
        var ordered = new int[holder.Length];
        for (int i = first; i < holder.Length; i++) ordered[next[groupOf[i]]++] = holder[i];
        ordered.AsSpan(first).CopyTo(holder.AsSpan(first));
    }

    /// <summary>
    /// Puts the round, given in file order, into the new order. Returns the terms up to and
    /// with each declaration in that order, or null when too little of the round comes after
    /// the last built-in, and it stays as it is.
    /// </summary>
    /// <param name="round">The declarations, their places in the file ascending.</param>
    /// <param name="names">The names of the file.</param>
    /// <param name="allBuiltinsFrom">The place in the file from which on every built-in is trusted.</param>
    /// <param name="chunkTerms">About how many terms of the file make a chunk.</param>
    /// <param name="mayGoBack">Asked only when the order changes: whether a session may go on at an earlier place.</param>
    /// <param name="goesBack">What it said.</param>
    /// <param name="arena">When available, group by first instance where declarations can move freely.</param>
    internal static uint[]? Apply(List<ConstantInfo> round, NameTable names, int allBuiltinsFrom, long chunkTerms, Func<bool> mayGoBack, out bool goesBack, ExprArena? arena = null)
    {
        goesBack = false;
        int count = round.Count;
        if (count == 0 || chunkTerms <= 0) return null;

        // A file writes the terms of a declaration right before it.
        var own = new uint[count];
        uint reached = 0;
        int head = 0;
        long tail = 0;
        for (int i = 0; i < count; i++)
        {
            ConstantInfo c = round[i];
            uint to = Math.Max(reached, Math.Max(c.Type.Value, c.Value.GetValueOrDefault().Value));
            own[i] = to - reached;
            reached = to;
            tail += own[i];
            if (c.Order < allBuiltinsFrom) (head, tail) = (i + 1, 0);
        }
        // Each chunk begins a session. Few of them bring too little together to repay that.
        if (tail < FewestChunks * chunkTerms) return null;

        // How many of the declarations lie at or below each name. A name comes after its prefix.
        int table = names.Count;
        var next = new int[table];
        for (int i = head; i < count; i++)
        {
            int name = round[i].Name.Value;
            if ((uint)name >= (uint)table) return null;
            next[name]++;
        }
        for (int name = table - 1; name > 0; name--)
            if (next[name] != 0) next[names.PrefixOf(new NameId(name)).Value] += next[name];

        // From there the first place of each subtree, those of one prefix in the order of the
        // table. next[name] is then the first place below the name that is still free. What
        // extends a name takes its places first, so in the end the one left is its own.
        if (next[0] != count - head) return null;
        next[0] = head;
        for (int name = 1; name < table; name++)
        {
            int size = next[name];
            if (size == 0) continue;
            ref int place = ref next[names.PrefixOf(new NameId(name)).Value];
            next[name] = place;
            place += size;
        }

        // Who has each place, which every declaration must have for itself.
        var holder = new int[count];
        for (int i = head; i < count; i++)
        {
            int place = next[round[i].Name.Value];
            if (place < head || place >= count || holder[place] != 0) return null;
            holder[place] = i + 1;
        }

        goesBack = mayGoBack();
        ConstantInfo[] before = [.. round];
        var upTo = new uint[count];
        uint sum = 0;
        if (goesBack)
        {
            if (arena is not null) GroupInstances(holder, head, before, arena);
            for (int place = 0; place < count; place++)
            {
                int i = place < head ? place : holder[place] - 1;
                round[place] = before[i];
                upTo[place] = sum += own[i];
            }
            return upTo;
        }

        // Chunks of consecutive places. The first is all up to the last built-in.
        var chunkOf = new int[count];
        var free = new List<int> { 0 };
        long terms = chunkTerms;
        for (int place = head; place < count; place++)
        {
            if (terms >= chunkTerms)
            {
                free.Add(place);
                terms = 0;
            }
            int i = holder[place] - 1;
            chunkOf[i] = free.Count - 1;
            terms += own[i];
        }

        // Within a chunk in the order of the file.
        for (int i = 0; i < count; i++)
        {
            int place = free[chunkOf[i]]++;
            round[place] = before[i];
            upTo[place] = own[i];
        }
        for (int place = 0; place < count; place++) upTo[place] = sum += upTo[place];
        return upTo;
    }
}
#endif
