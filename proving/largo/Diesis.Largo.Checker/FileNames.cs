// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Largo;

/// <summary>Two things that Lean refuses in a file, and con-leche's check does not notice: a basic constant such as <c>Nat</c> that the file uses and never declares, and a second <c>sorryAx</c>.</summary>
/// <remarks>
/// con-leche puts the basic declarations in front of every file, so its check finds them there, and it stores no <c>sorryAx</c>.
/// Every other name that is used has to be declared before, or the check says no.
/// This is asked when the check has accepted everything, and it can only refuse. Nothing is proved about this class.
/// </remarks>
public sealed class FileNames(Trees trees)
{
    /// <summary>What is wrong with the names of the file, or nothing.</summary>
    /// <param name="file">The declarations of the file.</param>
    /// <param name="accepted">The same ones and the basic declarations that the file does not have.</param>
    public string? Fault(IReadOnlyList<int> file, IReadOnlyList<int> accepted)
    {
        int sorry = Name("sorryAx");
        if (file.Count(d => trees.Tag(d) == 0 && Names(d).Contains(sorry)) > 1) return "sorryAx is declared twice";

        // Mostly the file has them all, and then nothing has to be searched.
        if (accepted.Count == file.Count) return null;
        HashSet<int> missing = [.. accepted.SelectMany(Names)];
        missing.ExceptWith(file.SelectMany(Names));
        int nat = Name("Nat");
        var seen = new BitArray(trees.Cells);
        Stack<int> open = new(file.SelectMany(Terms));
        while (open.TryPop(out int term))
        {
            if (seen[term]) continue;
            seen[term] = true;
            int tag = trees.Tag(term);
            bool isNumber = tag == 8 && trees.Tag(trees.Part(term, 0)) == 0;
            int used = tag is 3 or 9 ? trees.Part(term, 0) : isNumber ? nat : 0;
            if (missing.Contains(used)) return $"the file uses {TextOf(used)} and does not declare it";
            if (tag == 9) open.Push(trees.Part(term, 2));
            if (tag is >= 4 and <= 7) foreach (int part in trees.Parts(term)) open.Push(part);
        }
        return null;
    }

    private int Name(string only) => trees.Tree(1, trees.Tree(0), trees.Text(only));

    /// <summary>The names of the basic declarations have no numbers in them.</summary>
    private string TextOf(int name)
    {
        string last = trees.TextOf(trees.Part(name, 1));
        return trees.Tag(trees.Part(name, 0)) == 0 ? last : $"{TextOf(trees.Part(name, 0))}.{last}";
    }

    /// <summary>The constants that a declaration makes. 4 are inductive types, and 5 is a part of the quotient types.</summary>
    private IEnumerable<int> Constants(int declaration) => trees.Tag(declaration) switch
    {
        4 => trees.Items(trees.Part(declaration, 0)).Select(c => trees.Part(c, 0)),
        5 => [trees.Part(declaration, 1)],
        _ => [trees.Part(declaration, 0)],
    };

    private IEnumerable<int> Names(int declaration) => Constants(declaration).Select(c => trees.Part(c, 0));

    /// <summary>The types of a declaration, its value, and the right sides of its rules.</summary>
    private IEnumerable<int> Terms(int declaration)
    {
        foreach (int constant in Constants(declaration)) yield return trees.Part(constant, 2);
        int tag = trees.Tag(declaration);
        if (tag is 1 or 2 or 3) yield return trees.Part(declaration, 1);
        if (tag != 4) yield break;
        foreach (int constant in trees.Items(trees.Part(declaration, 0)).Where(c => trees.Tag(c) == 5))
        {
            foreach (int rule in trees.Items(trees.Part(constant, 4))) yield return trees.Part(rule, 3);
        }
    }
}
