// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;

namespace Diesis.Proving;

/// <summary>How many bytes a struct has of which .NET orders the fields itself, on a computer with 64 bits: one with objects in it, or one that leaves the order to .NET.</summary>
/// <remarks>
/// .NET puts the longest numbers first, before those of 8 bytes the objects, and behind all of them the structs in their order. No document says so. It is read from the code of the runtime, and tests compare the sizes of many types with
/// those that .NET 10 and .NET 11 give, and where there are no objects also the place of each field.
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
        at = WithSize(at, multiple, layout.Wanted.Size);
        return at <= int.MaxValue ? new Room((int)at, multiple, false) : null;
    }

    /// <summary>How long a struct is whose fields stand in the order of the code.</summary>
    /// <remarks>.NET rounds up what it works out itself, and takes a size that the code gives as it is, unless a field ends behind it.</remarks>
    /// <param name="end">Where its last field ends.</param>
    /// <param name="multiple">What its place is a multiple of.</param>
    /// <param name="wanted">The size that the code gives, or 0.</param>
    public static long WithSize(long end, int multiple, int wanted) => wanted > 0 ? Math.Max(wanted, end) : Math.Max(Up(end, multiple), 1);

    private static Room? InOrderOfNet((bool IsStruct, Room Room)[] fields) => InOrderOfNet(fields, new long[fields.Length]);

    /// <param name="fields">What is known of each field.</param>
    /// <param name="places">Gets where each of them stands. That is so only when there are no objects.</param>
    private static Room? InOrderOfNet((bool IsStruct, Room Room)[] fields, long[] places)
    {
        long at = 0;
        // Of a number alone, .NET takes the whole word.
        int largest = fields.Any(static f => !f.IsStruct) ? Pointer : 1;
        for (int bytes = Pointer; bytes >= 1; bytes /= 2)
        {
            for (int i = 0; i < fields.Length; i++)
                if (!fields[i].IsStruct && fields[i].Room.Bytes == bytes) Put(i, bytes);
        }
        for (int i = 0; i < fields.Length; i++)
        {
            if (!fields[i].IsStruct) continue;
            largest = Math.Max(largest, fields[i].Room.Multiple);
            Put(i, fields[i].Room.Multiple);
        }
        bool hasObjects = fields.Any(static f => f.Room.HasObjects);
        int multiple = at > Pointer ? hasObjects ? Pointer : largest : (int)BitOperations.RoundUpToPowerOf2((uint)Math.Max(at, 1));
        at = Up(Math.Max(at, 1), multiple);
        return at <= int.MaxValue ? new Room((int)at, multiple, hasObjects) : null;

        void Put(int field, int each)
        {
            places[field] = Up(at, each);
            at = places[field] + fields[field].Room.Bytes;
        }
    }

    /// <summary>Where the fields of a struct stand that leaves their order to .NET and has nothing but bytes in it, how long it is, and what its place is a multiple of. Null when it is too long.</summary>
    public static (int[] Places, int Size, int Multiple)? InOrderOfNet(IEnumerable<MemoryLayout> fields)
    {
        (bool, Room)[] all = [.. fields.Select(static f => (f.IsStruct, new Room(f.Size, f.Multiple, false)))];
        var places = new long[all.Length];
        return InOrderOfNet(all, places) is { } room ? ([.. places.Select(static p => (int)p)], room.Bytes, room.Multiple) : null;
    }

    private static long Up(long at, int multiple) => (at + multiple - 1) / multiple * multiple;
}
