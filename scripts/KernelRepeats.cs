// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

// Temporary one-worker diagnostic only. No checker reads these observations.
using System;
using System.Collections.Generic;

namespace Diesis;

internal sealed partial class ValueStore
{
    private readonly HashSet<(string, uint, uint, uint)> requests = new();
    private readonly Dictionary<(string, uint, uint, uint), uint> constructions = new();
    private readonly HashSet<uint> results = new();
    private static readonly Dictionary<(string, int), Observation> observations = new();

    private sealed class Observation
    {
        internal long Total, Repeated, SameResult, DifferentResult, OtherKey;
    }

    private static long argumentSlots, erasedSlots, discardedValues, discardedWithAllocations;

    internal static void ObserveArgument(bool needed, uint available, long start)
    {
        argumentSlots++;
        if (needed) return;
        erasedSlots++;
        if (available == DummyVal) return;
        discardedValues++;
        if (Allocations != start) discardedWithAllocations++;
    }

    static ValueStore()
    {
        AppDomain.CurrentDomain.ProcessExit += (_, _) =>
        {
            Console.WriteLine($"ARGUMENTS {argumentSlots} {erasedSlots} {discardedValues} {discardedWithAllocations}");
            foreach (var ((kind, site), v) in observations)
                Console.WriteLine($"REPEAT {kind} {(TraceSite)(site / Width)}>{(TraceSite)(site % Width)} {v.Total} {v.Repeated} {v.SameResult} {v.DifferentResult} {v.OtherKey}");
        };
    }

    private void ForgetRequests()
    {
        requests.Clear();
        constructions.Clear();
        results.Clear();
    }

    internal void ObserveRequest(string kind, uint a, uint b, uint c)
    {
        if (!observations.TryGetValue((kind, current), out var v))
            observations.Add((kind, current), v = new Observation());
        v.Total++;
        if (!requests.Add((kind, a, b, c))) v.Repeated++;
    }

    private uint ObserveApp(string kind, uint head, uint arg0, uint arg1, uint id)
    {
        if (!observations.TryGetValue((kind, current), out var v))
            observations.Add((kind, current), v = new Observation());
        v.Total++;
        var key = (kind, head, arg0, arg1);
        bool seen = !results.Add(id);
        if (constructions.TryGetValue(key, out uint old))
        {
            v.Repeated++;
            if (id == old) v.SameResult++;
            else v.DifferentResult++;
        }
        else if (seen) v.OtherKey++;
        constructions[key] = id;
        return id;
    }
}
