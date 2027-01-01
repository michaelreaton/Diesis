// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Text;

namespace Diesis.Largo;

/// <summary>Makes the trees that stand for the data of the checked program.</summary>
/// <param name="machine">The machine that keeps them.</param>
/// <param name="mostCells">A file that needs more cells is declined. The machine itself would throw at some point, and that would look like a fault of the file.</param>
public sealed class Trees(Diesis.Rules.Rules machine, int mostCells = Trees.MostCells)
{
    /// <summary>A little less than the machine has room for.</summary>
    public const int MostCells = (1 << 30) - (1 << 20);

    /// <summary>The check takes no number above 128 MiB. The proof is about callers that hand in at most 2,147,483,584 bits, and this is about half of it.</summary>
    public const int MostBits = 1 << 30;

    private readonly Dictionary<int, int> _characters = [];

    public int Number(BigInteger number)
    {
        RequireRoom();
        if (number.GetBitLength() > MostBits) throw new DeclinedException("A number is too large for the machine.");
        return machine.Number(number);
    }

    /// <summary>What stands for a number below 2^30. It needs no machine.</summary>
    public static int SmallNumber(int number) => ~number;

    public int Tree(int tag, params int[] parts)
    {
        RequireRoom();
        return machine.Tree(tag, parts);
    }

    /// <summary>The same for one part and for two, which most trees have. These need no array.</summary>
    public int Tree(int tag, int part)
    {
        RequireRoom();
        return machine.Tree1(tag, part);
    }

    public int Tree(int tag, int first, int second)
    {
        RequireRoom();
        return machine.Tree2(tag, first, second);
    }

    /// <summary>How many cells the machine has in use. Every tree is the number of one.</summary>
    public int Cells => machine.Cells();

    private void RequireRoom()
    {
        if (machine.Cells() > mostCells) throw new DeclinedException("The file is too large for the machine.");
    }

    public int Truth(bool truth) => Tree(truth ? 1 : 0);

    public int List(IReadOnlyList<int> items)
    {
        int list = Tree(0);
        for (int i = items.Count - 1; i >= 0; i--) list = Tree(1, items[i], list);
        return list;
    }

    /// <summary>A number inside structures of one field each.</summary>
    public int Boxed(int boxes, int number)
    {
        int tree = Number(number);
        for (int i = 0; i < boxes; i++) tree = Tree(0, tree);
        return tree;
    }

    public int Text(string text)
    {
        List<int> characters = [];
        foreach (Rune rune in text.EnumerateRunes())
        {
            if (!_characters.TryGetValue(rune.Value, out int character)) _characters[rune.Value] = character = Boxed(4, rune.Value);
            characters.Add(character);
        }
        return List(characters);
    }

    // Reading a tree again.

    public int Tag(int tree) => machine.Tag(tree);

    /// <summary>Whether the parts of a tree may be given to the machine again. It has to note them for that.</summary>
    public bool GivesParts { get; init; }

    public int Part(int tree, int place) => GivesParts ? machine.Part(tree, place) : machine.Branch(tree, place);

    public string TextOf(int list)
    {
        StringBuilder text = new();
        foreach (int character in Items(list))
        {
            int inner = character;
            while (!machine.IsNumber(inner)) inner = Part(inner, 0);
            text.Append(new Rune((int)machine.GetNumber(inner)));
        }
        return text.ToString();
    }

    public List<int> Parts(int tree)
    {
        List<int> parts = [];
        for (int i = 0; i < machine.Branches(tree); i++) parts.Add(machine.Branch(tree, i));
        return parts;
    }

    public List<int> Items(int list)
    {
        List<int> items = [];
        for (; Tag(list) == 1; list = Part(list, 1)) items.Add(Part(list, 0));
        return items;
    }
}
