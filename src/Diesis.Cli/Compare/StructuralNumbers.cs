// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;

namespace Diesis.Cli.Compare;

/// <summary>
/// Gives equal structures equal numbers, across two exports. A node is a tag and up to three
/// numbers handed out earlier, so two nodes have one number exactly when they are the same tree.
/// </summary>
/// <remarks>
/// The tables hold the structures themselves and compare them in full. Nothing here rests on a
/// digest: a collision of hash codes costs a comparison and never an answer.
/// </remarks>
internal sealed class StructuralNumbers
{
    private readonly record struct Node(int Tag, int A, int B, int C)
    {
        // Seeded per process, so a file cannot be written to make every key collide.
        public override int GetHashCode() => HashCode.Combine(Tag, A, B, C);
    }

    private readonly Dictionary<Node, int> _nodes = [];
    private readonly Dictionary<string, int> _texts = new(StringComparer.Ordinal);
    private readonly Dictionary<BigInteger, int> _integers = [];

    public int Of(int tag, int a = 0, int b = 0, int c = 0)
    {
        var node = new Node(tag, a, b, c);
        if (!_nodes.TryGetValue(node, out int number))
        {
            number = _nodes.Count + 1;
            _nodes.Add(node, number);
        }
        return number;
    }

    public int OfText(string text)
    {
        if (!_texts.TryGetValue(text, out int number))
        {
            number = _texts.Count + 1;
            _texts.Add(text, number);
        }
        return number;
    }

    public int OfInteger(BigInteger value)
    {
        if (!_integers.TryGetValue(value, out int number))
        {
            number = _integers.Count + 1;
            _integers.Add(value, number);
        }
        return number;
    }
}

/// <summary>The tags of <see cref="StructuralNumbers"/> nodes. Every kind of object has its own.</summary>
internal static class Tag
{
    public const int NameText = 1, NameNumber = 2, NameLargeNumber = 3;
    public const int LevelZero = 10, LevelSucc = 11, LevelMax = 12, LevelIMax = 13, LevelParam = 14, LevelPosition = 15;
    public const int BVar = 20, Sort = 21, Const = 22, App = 23, Lam = 24, Forall = 25, Let = 26, NatLit = 27, StrLit = 28, Proj = 29;
    public const int List = 30, Empty = 31;
    public const int Axiom = 40, Definition = 41, Theorem = 42, Opaque = 43, Quot = 44, Inductive = 45;
    public const int Type = 46, Constructor = 47, Recursor = 48, Rule = 49;
}
