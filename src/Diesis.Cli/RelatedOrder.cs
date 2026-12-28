// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using Diesis.Load;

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
/// Where a session may go on at any place (<see cref="TypeChecker.NamesOnlyEarlierConstants"/>), that
/// is the order, but for one more step: declarations whose first instance argument has the same head
/// come together, and among them those with the same one. Else, within a chunk they keep the order of
/// the file, because a session goes on only while places in the file ascend then
/// (<c>ValueChecker.PrepareSession</c>). A chunk that begins at an earlier place than the last one
/// ended begins a new session, as any such step does. A session also ends where another built-in
/// becomes trusted, so everything up to the last built-in stays where it was.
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

    // The keys of so many declarations are one piece of work.
    internal const int KeysTogether = 1 << 14;

    // Declarations with the same first instance often use the same projections and
    // conversions even across namespaces, and those that say the same of the same type share
    // more. The low bits of the terms are only a hint. A collision puts two groups together.
    // There are few heads and many instances. Zero is for those without an instance.
    // A type may have many users and a very long common telescope. All pieces together spend at
    // most one visit per term in the file on this ordering hint.
    private static void InstanceKeys(ConstantInfo[] file, int from, int to, ExprArena arena, int visits, int[] keys, int[] domains)
    {
        for (int i = from; i < to; i++)
        {
            ExprId type = file[i].Type;
            while (visits > 0)
            {
                visits--;
                ref readonly Node binder = ref arena[type];
                if (binder.Tag != ExprKind.ForallE) break;
                if (binder.Binder == BinderInfo.InstImplicit)
                {
                    ref readonly Node domain = ref arena[new ExprId(binder.A)];
                    domains[i] = (int)(binder.A & (Keys - 1));
                    keys[i] = unchecked((ushort)(domain.Tag == ExprKind.App ? domain.C : binder.A));
                    break;
                }
                type = new ExprId(binder.B);
            }
        }
    }

    // One more than the largest key.
    private const int Keys = 1 << 20;

    // Keep the order within each group and visit groups in order of first mention, with the
    // declarations without a key last.
    private static void GroupInstances(int[] holder, int first, int[] keys)
    {
        var groups = new int[Keys];
        var groupOf = new int[holder.Length];
        var next = new int[Math.Min(Keys, holder.Length - first + 1)];
        int used = 0;
        for (int place = first; place < holder.Length; place++)
        {
            int key = keys[holder[place] - 1];
            if (key == 0) continue;
            // One more than the number of the group, in the order in which they are met.
            ref int group = ref groups[key];
            if (group == 0) group = ++used;
            groupOf[place] = group;
            next[group - 1]++;
        }
        if (used == 0) return;

        // Every place counted once. Each goes to the next free one of its group.
        int start = first;
        for (int i = 0; i < used; i++) (next[i], start) = (start, start + next[i]);
        var ordered = new int[holder.Length];
        for (int place = first; place < holder.Length; place++)
        {
            int group = groupOf[place];
            ordered[group == 0 ? start++ : next[group - 1]++] = holder[place];
        }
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
    /// <param name="mayGoBack">Asked only when there is enough to order: whether a session may go on at an earlier place.</param>
    /// <param name="goesBack">What it said.</param>
    /// <param name="arena">When available, group by first instance where declarations can move freely.</param>
    /// <param name="onThreads">Runs the work on several threads, on this one as 0, and returns when all have ended it.
    /// Each sees what was written before, and this one then sees what they wrote. The order does not depend on it.</param>
    /// <param name="namesAhead">What <see cref="Places(NameTable, IReadOnlyList{ExportedDeclaration}, int)"/> said of all
    /// declarations of the file. Used only if no name was added since it began.</param>
    internal static uint[]? Apply(List<ConstantInfo> round, NameTable names, int allBuiltinsFrom, long chunkTerms, Func<bool> mayGoBack, out bool goesBack, ExprArena? arena = null,
        Action<Action<int>>? onThreads = null, Func<NamePlaces?>? namesAhead = null)
    {
        goesBack = false;
        int count = round.Count;
        if (count == 0 || chunkTerms <= 0) return null;

        // A file writes the terms of a declaration right before it.
        var own = new uint[count];
        var nameOf = new int[count];
        uint reached = 0;
        int head = 0;
        long tail = 0;
        for (int i = 0; i < count; i++)
        {
            ConstantInfo c = round[i];
            uint to = Math.Max(reached, (uint)ExprArena.IndexOf(new ExprId(Math.Max(c.Type.Value, c.Value.GetValueOrDefault().Value))));
            own[i] = to - reached;
            nameOf[i] = c.Name.Value;
            reached = to;
            tail += own[i];
            if (c.Order < allBuiltinsFrom) (head, tail) = (i + 1, 0);
        }
        // Each chunk begins a session. Few of them bring too little together to repay that.
        if (tail < FewestChunks * chunkTerms) return null;

        // Three questions that need nothing of each other. All that they read was written before: the names, the
        // terms and the environment, and nobody adds to those before this returns. Each piece writes only what is its own.
        ConstantInfo[] before = [.. round];
        int[]? holder = null;
        bool back = false;
        int[] keys = arena is null ? [] : new int[count], domains = arena is null ? [] : new int[count];
        int pieces = arena is null ? 0 : (count - head + KeysTogether - 1) / KeysTogether, taken = -2;
        Exception? failure = null;
        (onThreads ?? (static work => work(0)))(worker =>
        {
            try
            {
                if (worker == 0)
                {
                    NamePlaces? places = namesAhead?.Invoke();
                    if (places is null || places.Names != names.Count) places = Places(names, nameOf.AsSpan(head));
                    holder = places is null ? null : Holders(places, nameOf, head);
                }
                for (int piece; (piece = System.Threading.Interlocked.Increment(ref taken)) < pieces;)
                {
                    int from = head + Math.Max(piece, 0) * KeysTogether;
                    if (piece < 0) back = mayGoBack();
                    else InstanceKeys(before, from, Math.Min(from + KeysTogether, count), arena!, arena!.Count / pieces, keys, domains);
                }
            }
            catch (Exception e)
            {
                System.Threading.Interlocked.CompareExchange(ref failure, e, null);
            }
        });
        if (failure is not null) System.Runtime.ExceptionServices.ExceptionDispatchInfo.Throw(failure);
        if (holder is null) return null;
        goesBack = back;
        var upTo = new uint[count];
        uint sum = 0;
        if (goesBack)
        {
            if (arena is not null)
            {
                GroupInstances(holder, head, domains);
                GroupInstances(holder, head, keys);
            }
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

    /// <summary>Places in the tree of names.</summary>
    /// <param name="ByName">By name, the place of a declaration with it. Says nothing for other names.</param>
    /// <param name="Count">How many places there are.</param>
    /// <param name="Names">How many names the table had.</param>
    internal sealed record NamePlaces(int[] ByName, int Count, int Names);

    /// <summary>
    /// The places of all declarations of a file. May run while others read the names and, as names are only ever
    /// added, also while one adds some: then the count tells, and what this says is not used.
    /// </summary>
    /// <param name="names">The names of the file.</param>
    /// <param name="declarations">Its declarations.</param>
    /// <param name="known">How many names there were before this began, read by the thread that adds them.</param>
    internal static NamePlaces? Places(NameTable names, IReadOnlyList<ExportedDeclaration> declarations, int known)
    {
        var declared = new int[declarations.Count];
        // The reader hands over a list, and nobody adds to it any more.
        if (declarations is List<ExportedDeclaration> list)
        {
            ReadOnlySpan<ExportedDeclaration> all = System.Runtime.InteropServices.CollectionsMarshal.AsSpan(list);
            for (int i = 0; i < declared.Length; i++) declared[i] = all[i].Name.Value;
        }
        else
        {
            for (int i = 0; i < declared.Length; i++) declared[i] = declarations[i].Name.Value;
        }
        return Places(names, declared, known);
    }

    private static NamePlaces? Places(NameTable names, ReadOnlySpan<int> declared) => Places(names, declared, names.Count);

    // Null if one of the names is not of the table.
    private static NamePlaces? Places(NameTable names, ReadOnlySpan<int> declared, int table)
    {
        // How many of the declarations lie at or below each name. A name comes after its prefix.
        var next = new int[table];
        foreach (int name in declared)
        {
            if ((uint)name >= (uint)table) return null;
            next[name]++;
        }
        for (int name = table - 1; name > 0; name--)
            if (next[name] is not 0 and int size) next[names.PrefixOf(new NameId(name)).Value] += size;

        // From there the first place of each subtree, those of one prefix in the order of the
        // table. next[name] is then the first place below the name that is still free. What
        // extends a name takes its places first, so in the end the one left is its own.
        next[0] = 0;
        for (int name = 1; name < table; name++)
        {
            int below = next[name];
            if (below == 0) continue;
            ref int place = ref next[names.PrefixOf(new NameId(name)).Value];
            next[name] = place;
            place += below;
        }
        return new NamePlaces(next, declared.Length, table);
    }

    // One more than the declaration at each place of the round from the head on. All come in the order of their
    // places among the names. Null if two would have the same, so that each has one for itself.
    private static int[]? Holders(NamePlaces places, int[] nameOf, int head)
    {
        var at = new int[places.Count];
        for (int i = head; i < nameOf.Length; i++)
        {
            int name = nameOf[i];
            if ((uint)name >= (uint)places.ByName.Length) return null;
            int place = places.ByName[name];
            if ((uint)place >= (uint)at.Length || at[place] != 0) return null;
            at[place] = i + 1;
        }
        var holder = new int[nameOf.Length];
        int to = head;
        foreach (int one in at)
            if (one != 0) holder[to++] = one;
        return holder;
    }
}
#endif
