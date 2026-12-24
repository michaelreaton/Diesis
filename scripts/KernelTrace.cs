// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

// Copied only into the temporary V5 build by trace-kernel.py.
// With --jobs 1 the checker has one active owner, including scratch stores.
using System;
using System.Collections.Generic;
using System.Text;

namespace Diesis;

public static class KernelTrace
{
    internal static readonly bool DirectUnfold = Environment.GetEnvironmentVariable("DIESIS_DIRECT_UNFOLD") != "0";
    public static NameTable? Names { get; set; }
}

internal sealed partial class ValueStore
{
    // TraceSite is generated from the instrumented method list.
    private const int Width = (int)TraceSite.Count;
    private static readonly long[,] Values = new long[Width, 1 + (int)ValKind.NeuProj];
    private static readonly Edge[] Edges = new Edge[Width * Width];
    private static int current;
    internal static long Allocations;

    internal struct Edge
    {
        public long Calls, Created, Burns, Traversals;
    }

    internal static ref Edge Active => ref Edges[current];

    internal readonly struct TraceScope : IDisposable
    {
        private readonly int previous;
        internal TraceScope(TraceSite site)
        {
            previous = current;
            current = (current % Width) * Width + (int)site;
            Active.Calls++;
        }

        public void Dispose() => current = previous;
    }

    private sealed class Shape
    {
        public long Total, Open, LocalArgs, SingleChild, Compared;
        public long Pairs, Expanded, Matching, OneDifference, LastOnly;
    }

    private static readonly Dictionary<(int Head, uint Arity), Shape> Shapes = new();
    private Shape?[] byId = [];
    private byte[] roles = [];
    private static readonly long[] Uses = new long[4];

    private void CountValue(uint id)
    {
        if (Allocations == 1) AppDomain.CurrentDomain.ProcessExit += DumpTrace;
        ref readonly ValNode node = ref Nodes[id];
        Active.Created++;
        Values[current % Width, (int)node.Kind]++;
        if (node.Kind != ValKind.NeuApp) return;

        if (id >= roles.Length)
        {
            Array.Resize(ref roles, Nodes.Length);
            Array.Resize(ref byId, Nodes.Length);
        }
        ref readonly ValNode head = ref Nodes[node.A];
        int name = head.Kind == ValKind.NeuConst ? (int)head.A : -(int)head.Kind;
        var key = (name, node.C);
        if (!Shapes.TryGetValue(key, out Shape? group)) Shapes.Add(key, group = new Shape());
        // Session resets recycle ids. Keep the aggregate and restart this id's roles.
        byId[id] = group;
        roles[id] = 0;
        Uses[0]++;
        group.Total++;
        if (node.IsOpen) group.Open++;
        bool locals = true;
        for (int i = 0; i < node.C; i++)
        {
            uint child = SpinePool[node.B + i];
            locals &= Nodes[child].Kind == ValKind.NeuLocal;
            if (Nodes[child].Kind == ValKind.NeuApp) MarkUse(child, 1);
        }
        if (locals) group.LocalArgs++;
    }

    // Bit 0 records an argument slot, bit 1 an equality operand. Bit 2
    // distinguishes one argument slot from multiple, even in one parent.
    private void MarkUse(uint id, byte role)
    {
        int before = roles[id];
        if ((before & role) != 0)
        {
            if (before == 1)
            {
                byId[id]!.SingleChild--;
                roles[id] |= 4;
            }
            return;
        }
        Shape group = byId[id]!;
        if (role == 2) group.Compared++;
        if (before == 1) group.SingleChild--;
        Uses[before & 3]--;
        roles[id] |= role;
        if (roles[id] == 1) group.SingleChild++;
        Uses[roles[id] & 3]++;
    }

    internal void TracePair(uint t, uint s)
    {
        if (Nodes[s].Kind == ValKind.NeuApp) MarkUse(s, 2);
        if (Nodes[t].Kind != ValKind.NeuApp) return;
        MarkUse(t, 2);
        if (t != s) byId[t]!.Pairs++;
    }

    // Count only pairs that got past the identity and conversion cache checks.
    internal void TraceExpanded(uint t, uint s)
    {
        ref readonly ValNode a = ref Nodes[t];
        if (a.Kind != ValKind.NeuApp) return;
        Shape group = byId[t]!;
        group.Expanded++;
        ref readonly ValNode b = ref Nodes[s];
        if (b.Kind != ValKind.NeuApp || a.A != b.A || a.C != b.C) return;
        group.Matching++;
        int pos = -1;
        for (int i = 0; i < a.C; i++)
        {
            if (SpinePool[a.B + i] == SpinePool[b.B + i]) continue;
            if (pos >= 0) return;
            pos = i;
        }
        if (pos < 0) return;
        group.OneDifference++;
        if (pos + 1 == a.C) group.LastOnly++;
    }

    private static void DumpTrace(object? sender, EventArgs args)
    {
        Console.WriteLine($"TRACE total {Allocations} {Uses[0]} {Uses[1]} {Uses[2]} {Uses[3]}");
        for (int i = 0; i < Width; i++)
        {
            for (int k = 0; k < Values.GetLength(1); k++)
                if (Values[i, k] != 0)
                    Console.WriteLine($"TRACE value {(TraceSite)i}/{(ValKind)k} {Values[i, k]}");
            for (int j = 0; j < Width; j++)
            {
                Edge e = Edges[i * Width + j];
                if (e.Calls + e.Created + e.Burns + e.Traversals != 0)
                    Console.WriteLine($"TRACE edge {(TraceSite)i}>{(TraceSite)j} {e.Calls} {e.Created} {e.Burns} {e.Traversals}");
            }
        }
        foreach (var ((head, arity), g) in Shapes)
        {
            string name = head < 0 ? $"<{(ValKind)(-head)}>" : KernelTrace.Names!.Format(new NameId(head));
            string encoded = Convert.ToBase64String(Encoding.UTF8.GetBytes(name));
            Console.WriteLine($"TRACE shape {head}/{arity}/{encoded} {g.Total} {g.Open} {g.LocalArgs} {g.SingleChild} {g.Compared} {g.Pairs} {g.Expanded} {g.Matching} {g.OneDifference} {g.LastOnly}");
        }
    }
}
