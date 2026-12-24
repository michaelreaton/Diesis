// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using System.Threading;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Cli.Changed;

/// <summary>
/// The lines of an export from some declaration on, in tables: the parts that several threads read
/// (<see cref="ExportLines"/>), put together.
/// </summary>
internal sealed class ExportTables
{
    /// <summary>What stands before the first line that was read.</summary>
    public required Place Start { get; init; }
    public required int DeclarationsBefore { get; init; }

    public uint[] NamePrefix = [];
    public ulong[] NameEnd = [];
    public byte[] Text = [];
    public byte[] LevelKind = [];
    public uint[] LevelA = [], LevelB = [];
    public byte[] TermKind = [];
    public uint[] TermA = [], TermB = [];
    public uint[] Further = [];

    /// <summary>Counted from the beginning of the file, as every offset in the tables is.</summary>
    public Place[] Declarations = [];
    public uint[] Skeleton = [];
    public uint[] Numbers = [];

    /// <summary>How much of the file one thread reads at a time.</summary>
    internal const int PartBytes = 64 * LeafDigests.LeafBytes;

    // What one thread read. A line that goes on into the next part is put together from the ends.
    private sealed class Part
    {
        public byte[] Head = [], Tail = [];
        public bool HasNewline;
        public readonly ExportLines Lines = new();
    }

    /// <summary>
    /// Reads the file from <paramref name="start"/>, which is where a line begins, to its end. New
    /// skeletons are added to <paramref name="skeletons"/>. The digests from the leaf of the start on
    /// are computed from the very bytes that were read.
    /// </summary>
    public static ExportTables Read(
        SafeFileHandle file, long length, Place start, int declarationsBefore, Skeletons skeletons, Fingerprint[] digests, int jobs,
        int partBytes = PartBytes)
    {
        if (partBytes <= 0 || partBytes % LeafDigests.LeafBytes != 0)
            throw new ArgumentOutOfRangeException(nameof(partBytes), "A part is a number of whole leaves.");
        long origin = start.Bytes / LeafDigests.LeafBytes * LeafDigests.LeafBytes;
        int count = checked((int)((length - origin + partBytes - 1) / partBytes));
        var parts = new Part[count];
        Workers.Run(Math.Min(jobs, Math.Max(count, 1)), new PartReader(file, length, origin, start.Bytes, partBytes, parts, digests).Run);

        // The lines across two parts, or more when one covers a whole part.
        var lines = new List<ExportLines>(2 * count);
        var open = new List<byte>();
        for (int i = 0; i < count; i++)
        {
            Part part = parts[i];
            open.AddRange(part.Head);
            if (part.HasNewline)
            {
                if (open.Count > 0)
                {
                    var across = new ExportLines();
                    across.Read(CollectionsMarshal.AsSpan(open), origin + (long)i * partBytes + part.Head.Length - open.Count);
                    lines.Add(across);
                    open.Clear();
                }
                lines.Add(part.Lines);
                open.AddRange(part.Tail);
            }
        }
        if (open.Count > 0) throw new NotCoveredException("the last line of the export does not end");
        return Join([.. lines], start, declarationsBefore, skeletons, jobs);
    }

    private sealed class PartReader(
        SafeFileHandle file, long length, long origin, long start, int partBytes, Part[] parts, Fingerprint[] digests)
    {
        private int _next = -1;

        public void Run(int job)
        {
            byte[] buffer = [];
            int i;
            while ((i = Interlocked.Increment(ref _next)) < parts.Length)
            {
                long from = origin + (long)i * partBytes;
                int size = (int)Math.Min(partBytes, length - from);
                if (buffer.Length < size) buffer = GC.AllocateUninitializedArray<byte>(size);
                Span<byte> bytes = buffer.AsSpan(0, size);
                LeafDigests.ReadExactly(file, bytes, from);
                LeafDigests.Hash(bytes, digests.AsSpan((int)(from / LeafDigests.LeafBytes)));

                var part = parts[i] = new Part();
                int begin = i == 0 ? (int)(start - from) : bytes.IndexOf((byte)'\n') + 1;
                int end = bytes.LastIndexOf((byte)'\n') + 1;
                // The first part begins with a line. Any other begins with the rest of one.
                part.HasNewline = i == 0 || end > 0;
                if (!part.HasNewline)
                {
                    part.Head = bytes.ToArray();
                    continue;
                }
                end = Math.Max(begin, end);
                if (i > 0) part.Head = bytes[..begin].ToArray();
                part.Tail = bytes[end..].ToArray();
                part.Lines.Read(bytes[begin..end], from + begin);
            }
        }
    }

    private static ExportTables Join(
        ExportLines[] parts, Place start, int declarationsBefore, Skeletons skeletons, int jobs)
    {
        // Where each part begins in every table.
        var at = new (int Names, int Text, int Levels, int Terms, int Further, int Declarations, int Numbers)[parts.Length + 1];
        var maps = new uint[parts.Length][];
        uint names = start.Names + 1, levels = start.Levels + 1, terms = start.Terms;
        for (int i = 0; i < parts.Length; i++)
        {
            ExportLines part = parts[i];
            Follow(part.Names, ref names);
            Follow(part.Levels, ref levels);
            Follow(part.Terms, ref terms);
            at[i + 1] = checked((at[i].Names + part.NamePrefix.Count, at[i].Text + part.Text.Count, at[i].Levels + part.LevelKind.Count,
                at[i].Terms + part.TermKind.Count, at[i].Further + part.Further.Count,
                at[i].Declarations + part.Declarations.Count, at[i].Numbers + part.Numbers.Count));
            var map = maps[i] = new uint[part.Skeletons.Count];
            for (int k = 0; k < map.Length; k++)
                map[k] = (uint)skeletons.Of(part.Skeletons.Text(k), part.Skeletons.Classes(k));
        }

        var total = at[parts.Length];
        if (BytesAfterDeclarations(parts) != 0)
            throw new NotCoveredException("the export does not end with a declaration");
        if ((ulong)start.Further + (uint)total.Further > uint.MaxValue)
            throw new NotCoveredException("the export has more levels, literals and projections than the tables have places");

        static T[] New<T>(int count) => GC.AllocateUninitializedArray<T>(count);
        var tables = new ExportTables
        {
            Start = start,
            DeclarationsBefore = declarationsBefore,
            NamePrefix = New<uint>(total.Names),
            NameEnd = New<ulong>(total.Names),
            Text = New<byte>(total.Text),
            LevelKind = New<byte>(total.Levels),
            LevelA = New<uint>(total.Levels),
            LevelB = New<uint>(total.Levels),
            TermKind = New<byte>(total.Terms),
            TermA = New<uint>(total.Terms),
            TermB = New<uint>(total.Terms),
            Further = New<uint>(total.Further),
            Declarations = New<Place>(total.Declarations),
            Skeleton = New<uint>(total.Declarations),
            Numbers = New<uint>(total.Numbers),
        };
        Workers.Each(jobs, parts.Length, i =>
        {
            ExportLines part = parts[i];
            parts[i] = null!;
            tables.Place(part, at[i], maps[i]);
        });
        return tables;

        static void Follow(in ExportLines.Indices part, ref uint next)
        {
            if (part.NeededBefore > next)
                throw new NotCoveredException("a line of the export uses an index that is not defined before it");
            if (!part.Known) return;
            if (part.First != next) throw new NotCoveredException("the indices of the export are not consecutive");
            next = part.Next;
        }

        static long BytesAfterDeclarations(ExportLines[] parts)
        {
            long after = 0;
            foreach (ExportLines part in parts)
                after = part.Declarations.Count > 0 ? part.BytesAfterDeclaration : after + part.BytesAfterDeclaration;
            return after;
        }
    }

    private void Place(
        ExportLines part, (int Names, int Text, int Levels, int Terms, int Further, int Declarations, int Numbers) at, uint[] skeletons)
    {
        part.NamePrefix.Span.CopyTo(NamePrefix.AsSpan(at.Names));
        part.Text.Span.CopyTo(Text.AsSpan(at.Text));
        ulong text = Start.Text + (uint)at.Text;
        for (int i = 0; i < part.NameEnd.Count; i++) NameEnd[at.Names + i] = part.NameEnd.Items[i] + text;
        part.LevelKind.Span.CopyTo(LevelKind.AsSpan(at.Levels));
        part.LevelA.Span.CopyTo(LevelA.AsSpan(at.Levels));
        part.LevelB.Span.CopyTo(LevelB.AsSpan(at.Levels));
        part.TermKind.Span.CopyTo(TermKind.AsSpan(at.Terms));
        part.TermA.Span.CopyTo(TermA.AsSpan(at.Terms));
        part.TermB.Span.CopyTo(TermB.AsSpan(at.Terms));
        uint further = Start.Further + (uint)at.Further;
        for (int i = 0; i < part.TermKind.Count; i++)
        {
            var kind = (TermKind)(part.TermKind.Items[i] & TermKinds.Mask);
            if (kind is Changed.TermKind.Const or >= Changed.TermKind.Let) TermB[at.Terms + i] += further;
        }
        part.Further.Span.CopyTo(Further.AsSpan(at.Further));
        part.Numbers.Span.CopyTo(Numbers.AsSpan(at.Numbers));
        for (int i = 0; i < part.Declarations.Count; i++)
        {
            Place p = part.Declarations.Items[i];
            Declarations[at.Declarations + i] = new Place(p.Bytes,
                Start.Names + (uint)at.Names + p.Names, Start.Levels + (uint)at.Levels + p.Levels,
                Start.Terms + (uint)at.Terms + p.Terms, further + p.Further, text + p.Text,
                Start.Numbers + (uint)at.Numbers + p.Numbers);
            Skeleton[at.Declarations + i] = skeletons[part.Skeleton.Items[i]];
        }
    }
}
