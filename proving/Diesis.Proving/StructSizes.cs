// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Numerics;
using System.Reflection;

namespace Diesis.Proving;

/// <summary>How many bytes a struct has of which .NET orders the fields itself, on a computer with 64 bits: one with objects in it, or one that leaves the order to .NET.</summary>
/// <remarks>
/// .NET puts the longest numbers first, before those of 8 bytes the objects, and behind all of them the structs in their order. No document says so. It is read from the code of the runtime, and tests compare the sizes of many types with
/// those that .NET 10 and .NET 11 give.
/// </remarks>
internal static class StructSizes
{
    private const int Pointer = 8;

    /// <summary>What is known of a value in an object or a struct.</summary>
    /// <param name="Bytes">How long it is.</param>
    /// <param name="Multiple">What its place is a multiple of.</param>
    /// <param name="HasObjects">Whether the collector looks at it.</param>
    private readonly record struct Room(int Bytes, int Multiple, bool HasObjects);

    /// <summary>How many bytes a value has. Null when nobody can say it.</summary>
    public static int? Of(MemoryLayout layout) => Find(layout)?.Bytes;

    private static Room? Find(MemoryLayout layout)
    {
        if (layout.IsObject) return new Room(Pointer, Pointer, true);
        if (layout.IsPlace) return new Room(Pointer, Pointer, !layout.Type.Text.EndsWith('*'));
        if (layout.IsBytes) return new Room(layout.Size, layout.Multiple, false);
        if (layout.InNet is var (size, multiple)) return new Room(size, multiple, false);
        if (layout.Times is { } times) return Find(layout.Fields.Values.Single().Layout) is { } one && (long)one.Bytes * times <= int.MaxValue ? one with { Bytes = one.Bytes * times } : null;
        if (layout is not { IsApart: true, HasOffsets: false, IsUnknown: false }) return null;
        (MemoryLayout Layout, Room? Room)[] fields = [.. layout.Fields.Values.OrderBy(static f => f.Cell).Select(static f => (f.Layout, Find(f.Layout)))];
        if (fields.Any(static f => f.Room is null)) return null;
        return layout.Wanted.Kind == TypeAttributes.SequentialLayout && !fields.Any(static f => f.Room!.Value.HasObjects) ? InOrderOfCode(layout, [.. fields.Select(static f => f.Room!.Value)]) : InOrderOfNet([.. fields.Select(static f => (f.Layout.IsStruct, f.Room!.Value))]);
    }

    /// <summary>A struct without objects has its fields in their order, also when one of them leaves its own order to .NET, as <c>DateTime</c> does.</summary>
    private static Room? InOrderOfCode(MemoryLayout layout, Room[] fields)
    {
        long at = 0;
        int multiple = 1;
        foreach (Room room in fields)
        {
            int each = layout.Wanted.Packing == 0 ? room.Multiple : Math.Min(layout.Wanted.Packing, room.Multiple);
            multiple = Math.Max(multiple, each);
            at = Up(at, each) + room.Bytes;
        }
        at = Math.Max(Up(at, multiple), Math.Max(layout.Wanted.Size, 1));
        return at <= int.MaxValue ? new Room((int)at, multiple, false) : null;
    }

    private static Room? InOrderOfNet((bool IsStruct, Room Room)[] fields)
    {
        long at = 0;
        // Of a number alone, .NET takes the whole word.
        int largest = fields.Any(static f => !f.IsStruct) ? Pointer : 1;
        for (int bytes = Pointer; bytes >= 1; bytes /= 2)
        {
            int count = fields.Count(f => !f.IsStruct && f.Room.Bytes == bytes);
            if (count == 0) continue;
            at = Up(at, bytes) + ((long)count * bytes);
        }
        foreach ((_, Room room) in fields.Where(static f => f.IsStruct))
        {
            largest = Math.Max(largest, room.Multiple);
            at = Up(at, room.Multiple) + room.Bytes;
        }
        bool hasObjects = fields.Any(static f => f.Room.HasObjects);
        int multiple = at > Pointer ? hasObjects ? Pointer : largest : (int)BitOperations.RoundUpToPowerOf2((uint)Math.Max(at, 1));
        at = Up(Math.Max(at, 1), multiple);
        return at <= int.MaxValue ? new Room((int)at, multiple, hasObjects) : null;
    }

    private static long Up(long at, int multiple) => (at + multiple - 1) / multiple * multiple;
}
