// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The terms past the thirtieth variable are looked for many at a time. Each has to be found wherever it
/// lies, also among the last ones of a file of any length.
/// </summary>
public sealed class WideTermsInEveryPlaceTests
{
    private static Node Const => PlainNodes.Leaf(ExprKind.Const, 1);
    private static Node Var(uint v) => PlainNodes.Variable(v);
    private static Node App(uint loose, int fn, int arg) => new(ExprKind.App, BinderInfo.Default, default, loose, PlainNodes.Far, (uint)fn, (uint)arg, 0);

    private static WideWords Check(Node[] terms)
    {
        uint[] words = WideWords.Number(terms, out ShapeNumbers.WideNames wide);
        var plain = new WideWords(terms);
        plain.Near(words, wide);
        return plain;
    }

    [Fact]
    public void One_wide_term_is_found_at_every_place_of_every_length()
    {
        // A set takes two words, and all sets no more than there are terms. The first word stands for none.
        for (int length = 3; length <= 100; length++)
        {
            for (int place = 0; place < length; place++)
            {
                var terms = new Node[length];
                Array.Fill(terms, Const);
                terms[place] = Var(70);
                WideWords plain = Check(terms);
                Assert.Equal((1, 0, 0), (plain.Wide, plain.Unnamed, plain.Full));
            }
        }
    }

    // One term and its copy, one variable further, at every pair of places.
    [Fact]
    public void A_copy_is_found_at_every_distance()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int Length = 80;
        for (int first = 3; first < Length; first++)
        {
            for (int second = first + 1; second < Length; second++)
            {
                var terms = new Node[Length];
                Array.Fill(terms, Const);
                (terms[1], terms[2]) = (Var(70), Var(71));
                (terms[first], terms[second]) = (App(71, 0, 1), App(72, 0, 2));
                WideWords plain = Check(terms);
                Assert.Equal((4, 1, 0), (plain.Wide, plain.Copies, plain.Missed));
            }
        }
    }
}
