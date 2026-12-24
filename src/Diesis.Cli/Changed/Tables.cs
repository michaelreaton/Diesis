// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis.Cli.Changed;

/// <summary>A list that is written in inner loops and read as an array.</summary>
internal struct Grown<T>(int capacity) where T : unmanaged
{
    public T[] Items = GC.AllocateUninitializedArray<T>(capacity);
    public int Count = 0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void Add(T item)
    {
        if (Count == Items.Length) Grow(Count + 1L);
        Items[Count++] = item;
    }

    public void Add(ReadOnlySpan<T> items)
    {
        if (Items.Length - Count < items.Length) Grow((long)Count + items.Length);
        items.CopyTo(Items.AsSpan(Count));
        Count += items.Length;
    }

    public readonly ReadOnlySpan<T> Span => Items.AsSpan(0, Count);

    private void Grow(long needed)
        => Array.Resize(ref Items, (int)Math.Max(needed, Math.Min(2L * Items.Length, Array.MaxLength)));
}

/// <summary>How a term line is kept. The low four bits of its byte; <see cref="TermKinds.InfoShift"/> has the rest.</summary>
internal enum TermKind : byte
{
    /// <summary>A is the index.</summary>
    BVar,

    /// <summary>A is the level.</summary>
    Sort,

    /// <summary>A is the name; at B in the further words stand the number of levels and the levels.</summary>
    Const,

    /// <summary>A is the function, B the argument.</summary>
    App,

    /// <summary>A is the type, B the body.</summary>
    Lam,

    /// <summary>A is the type, B the body.</summary>
    Forall,

    /// <summary>A is the type; at B in the further words stand the value and the body.</summary>
    Let,

    /// <summary>A is the name of the structure; at B in the further words stand the index and the term.</summary>
    Proj,

    /// <summary>At B in the further words stand the number of bytes and the digits.</summary>
    NatLit,

    /// <summary>At B in the further words stand the number of bytes and the text.</summary>
    StrLit,
}

internal static class TermKinds
{
    public const byte Mask = 0x0F;

    /// <summary>Where the brackets of a binder are kept. They are not part of what a term is.</summary>
    public const int InfoShift = 4;
}

/// <summary>What a number in the line of a declaration refers to.</summary>
internal enum NumberClass : byte
{
    /// <summary>Nothing: a count, a height, an index.</summary>
    Plain,

    /// <summary>A name.</summary>
    Name,

    /// <summary>The name of a constant that this declaration introduces.</summary>
    Introduced,

    /// <summary>A term.</summary>
    Term,
}

/// <summary>
/// The lines of declarations with their numbers taken out: every such text once, with what each
/// number refers to.
/// </summary>
internal sealed class Skeletons
{
    private readonly Dictionary<string, int> _index = new(StringComparer.Ordinal);
    private readonly List<string> _texts = [];
    private readonly List<NumberClass[]> _classes = [];

    public int Count => _texts.Count;

    public string Text(int skeleton) => _texts[skeleton];

    public NumberClass[] Classes(int skeleton) => _classes[skeleton];

    public int Of(ReadOnlySpan<char> text, ReadOnlySpan<NumberClass> classes)
    {
        if (_index.GetAlternateLookup<ReadOnlySpan<char>>().TryGetValue(text, out int known)) return known;
        string copy = text.ToString();
        _index.Add(copy, _texts.Count);
        _texts.Add(copy);
        _classes.Add(classes.ToArray());
        return _texts.Count - 1;
    }

    /// <summary>What kind of declaration a skeleton is of, as the export writes it.</summary>
    public string Kind(int skeleton)
    {
        string text = _texts[skeleton];
        return text[2..text.IndexOf('"', 2)];
    }
}

/// <summary>Where the tables stand after the line of a declaration, and where its line ends.</summary>
internal record struct Place(long Bytes, uint Names, uint Levels, uint Terms, uint Further, ulong Text, ulong Numbers);
