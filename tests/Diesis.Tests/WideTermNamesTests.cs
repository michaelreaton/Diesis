// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Text;
using System.Threading;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The names and exact variables of terms that read a variable past the 63rd, beside
/// the plain account of <see cref="WideWords"/>, and what the checker does with them.
/// </summary>
public sealed class WideTermNamesTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private const int Block = 1 << 15;

    private sealed class File
    {
        internal readonly List<Node> Terms = [];

        internal uint Add(ExprKind kind, uint a, uint b = 0, uint c = 0, BinderInfo binder = BinderInfo.Default)
        {
            PlainNodes.Add(Terms, kind, a, b, c, binder);
            return (uint)Terms.Count - 1;
        }

        internal uint Spine(uint head, IEnumerable<int> variables)
        {
            foreach (int v in variables) head = Add(ExprKind.App, head, Add(ExprKind.BVar, (uint)v));
            return head;
        }

        internal void Pad(int count)
        {
            while (count-- > 0) Add(ExprKind.Const, 1);
        }

        internal WideWords Check(out uint[] words, out ShapeNumbers.WideNames wide)
        {
            // The sets of the far ones have as much room as there are terms.
            int open = Terms.Count(t => t.LooseBVars != 0);
            Pad(5 * open - Terms.Count);
            Node[] terms = [.. Terms];
            words = WideWords.Number(terms, out wide);
            var plain = new WideWords(terms);
            plain.Near(words, wide);
            Assert.Equal(0, plain.Full);
            return plain;
        }
    }

    private static uint NameOf(uint[] words, ShapeNumbers.WideNames wide, uint id)
        => (words[id] & ShapeNumbers.Named) == 0 ? words[id] & ShapeNumbers.Name : wide.Entries[words[id] & (ShapeNumbers.Named - 1)].Name;

    // So many variables, one after another or with a hole, as an application, a projection, a binder
    // and a body with its own variable, at every distance from the border of a word.
    [Theory]
    [InlineData(29, false)]
    [InlineData(29, true)]
    [InlineData(30, false)]
    [InlineData(30, true)]
    [InlineData(31, false)]
    [InlineData(31, true)]
    [InlineData(32, false)]
    [InlineData(32, true)]
    [InlineData(33, false)]
    [InlineData(33, true)]
    [InlineData(62, false)]
    [InlineData(62, true)]
    [InlineData(63, false)]
    [InlineData(63, true)]
    [InlineData(64, false)]
    [InlineData(64, true)]
    [InlineData(65, false)]
    [InlineData(65, true)]
    [InlineData(127, false)]
    [InlineData(127, true)]
    [InlineData(128, false)]
    [InlineData(128, true)]
    [InlineData(129, false)]
    [InlineData(129, true)]
    public void Copies_at_every_distance_have_one_name(int variables, bool farFirst)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var f = new File();
        uint g = f.Add(ExprKind.Const, 1), h = f.Add(ExprKind.Const, 2);
        var made = new List<uint[]>();
        int[] distances = [0, 1, 2, 29, 30, 31, 32, 33, 61, 62, 63, 64, 65, 66, 100, 126, 127, 128, 129, 200];
        // A term that reads near variables only is not named by a far one. It keeps its own name. So these
        // are all past the 63rd.
        if (farFirst) distances = [.. distances.Where(d => d >= 63).Reverse()];
        // The start of every body, which does read a near one.
        f.Spine(g, [0]);
        foreach (int far in distances)
        {
            IEnumerable<int> all = Enumerable.Range(far, variables), hole = all.Select((v, i) => i > variables / 2 ? v + 3 : v);
            foreach (IEnumerable<int> set in farFirst ? new[] { hole, all } : [all, hole])
            {
                // The parts have half of the variables each.
                uint low = f.Spine(g, set.Take(variables / 2)), high = f.Spine(h, set.Skip(variables / 2));
                uint lowBody = f.Spine(g, set.Take(variables / 2).Select(v => v + 1).Prepend(0));
                // A let is its own first one, and has exact variables, also just the 64 of one word.
                f.Add(ExprKind.App, f.Add(ExprKind.LetE, low, high, lowBody), h);
                uint spine = f.Spine(g, set), other = f.Spine(g, set.Reverse()), body = f.Spine(g, set.Select(v => v + 1).Prepend(0));
                made.Add([spine, f.Add(ExprKind.Proj, 7, 1, spine), f.Add(ExprKind.Lam, h, body), f.Add(ExprKind.ForallE, spine, body, 0, BinderInfo.Implicit),
                    f.Add(ExprKind.App, spine, other), other, f.Add(ExprKind.App, low, high), f.Add(ExprKind.Lam, high, lowBody),
                    f.Add(ExprKind.ForallE, h, f.Add(ExprKind.Proj, 7, 1, body))]);
            }
            // The copies of the next block are found as well.
            if (far == 63) f.Pad(Block);
        }
        WideWords plain = f.Check(out uint[] words, out ShapeNumbers.WideNames wide);
        Assert.Equal(0, plain.Missed);
        for (int kind = 0; kind < made[0].Length; kind++)
        {
            Assert.Single(made.Select(m => plain.First[m[kind]]).Distinct());
            var names = made.Select(m => NameOf(words, wide, m[kind])).Distinct().ToList();
            // The body of the binders has one more.
            if (variables <= (kind is 2 or 3 or 8 ? 62 : 63)) Assert.Equal([made[0][kind]], names);
            // Nothing is claimed about any of them.
            else Assert.Equal([ShapeNumbers.Named], names);
        }
        Assert.Equal(variables > 62, plain.Unnamed > 0);
    }

    // Two terms that differ in one thing each, on both sides of every border.
    [Fact]
    public void Terms_that_differ_in_one_part_have_two_names()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var f = new File();
        uint g = f.Add(ExprKind.Const, 1), h = f.Add(ExprKind.Const, 2);
        var pairs = new List<(uint, uint)>();
        foreach (int at in new[] { 0, 29, 30, 31, 32, 33, 60, 61, 62, 63, 64, 65, 66, 126, 127, 128, 129 })
        {
            uint V(int more) => f.Add(ExprKind.BVar, (uint)(at + more));
            uint one = f.Spine(g, [at, at + 1]), two = f.Spine(g, [at + 1, at]), three = f.Spine(h, [at, at + 1]), gap = f.Spine(g, [at + 1, at + 2]);
            uint own = f.Spine(g, [0, at + 1]), none = f.Spine(g, [at + 1, at + 2]), swapped = f.Spine(g, [at + 1, 0]);
            void Both(Func<uint, uint> make, uint x, uint y) => pairs.Add((make(x), make(y)));
            pairs.AddRange([(one, two), (one, three), (f.Spine(one, [at]), f.Spine(one, [at + 1])), (f.Add(ExprKind.App, one, one), f.Add(ExprKind.App, one, two))]);
            // The same two parts, whose variables meet in another way.
            pairs.Add((f.Add(ExprKind.App, one, one), f.Add(ExprKind.App, one, gap)));
            pairs.Add((f.Add(ExprKind.App, one, gap), f.Add(ExprKind.App, gap, one)));
            pairs.Add((f.Add(ExprKind.App, one, V(2)), f.Add(ExprKind.App, one, V(0))));
            pairs.Add((f.Add(ExprKind.Proj, 7, 1, one), f.Add(ExprKind.Proj, 7, 2, one)));
            pairs.Add((f.Add(ExprKind.Proj, 7, 1, one), f.Add(ExprKind.Proj, 8, 1, one)));
            pairs.Add((f.Add(ExprKind.Proj, 7, 1, one), f.Add(ExprKind.Proj, 7, 1, two)));
            // Fields and structures whose sum is the same are looked for in one place.
            pairs.Add((f.Add(ExprKind.Proj, 7, 2, two), f.Add(ExprKind.Proj, 8, 1, two)));
            pairs.Add((f.Add(ExprKind.Proj, 7, 3, two), f.Add(ExprKind.Proj, 6, 4, two)));
            pairs.Add((f.Add(ExprKind.Lam, one, own), f.Add(ExprKind.ForallE, one, own)));
            pairs.Add((f.Add(ExprKind.Lam, one, own), f.Add(ExprKind.Lam, one, own, 0, BinderInfo.Implicit)));
            Both(d => f.Add(ExprKind.Lam, d, own), one, two);
            Both(d => f.Add(ExprKind.Lam, d, own), one, three);
            Both(b => f.Add(ExprKind.Lam, one, b), own, swapped);
            // The bound variable, and the one behind it in its place.
            if (at != 0) Both(b => f.Add(ExprKind.Lam, one, b), own, none);
            Both(b => f.Add(ExprKind.Lam, h, b), f.Spine(g, [0, at + 1, at + 2]), f.Spine(g, [at + 1, at + 2, at + 3]));
            Both(b => f.Add(ExprKind.ForallE, one, b), f.Spine(g, [at + 1]), f.Spine(g, [at + 2]));
            Both(e => f.Add(ExprKind.LetE, h, one, e), one, one);
        }
        WideWords plain = f.Check(out uint[] words, out ShapeNumbers.WideNames wide);
        Assert.Equal(0, plain.Unnamed);
        foreach (var (a, b) in pairs)
        {
            Assert.NotEqual(plain.First[a], plain.First[b]);
            Assert.NotEqual(NameOf(words, wide, a), NameOf(words, wide, b));
        }
    }

    // Projections of one term that are looked for in one place, because the table ends between their fields.
    [Theory]
    [InlineData(31)]
    [InlineData(63)]
    [InlineData(64)]
    [InlineData(130)]
    public void Projections_in_one_place_are_told_apart(int at)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int Slots = 1 << 12, Round = 2 * Slots / 8;
        var f = new File();
        uint one = f.Spine(f.Add(ExprKind.Const, 1), [at, at + 2]), other = f.Spine(0, [at + 3, at + 40]);
        (uint, uint)[] fields = [(7, 1), (7, 1 + Round), (7 + Round, 1), (7 + Round, 1 + Round), (8, 0), (7 + 2 * Round, 1), (7, 1 + 2 * Round)];
        uint[] first = [.. fields.Select(p => f.Add(ExprKind.Proj, p.Item1, p.Item2, one))];
        uint[] second = [.. fields.Select(p => f.Add(ExprKind.Proj, p.Item1, p.Item2, other))];
        f.Pad(Slots - f.Terms.Count);
        WideWords plain = f.Check(out uint[] words, out ShapeNumbers.WideNames wide);
        Assert.Equal(Slots, words.Length);
        Assert.Equal(0, plain.Missed);
        for (int i = 0; i < fields.Length; i++)
        {
            Assert.Equal(first[i], NameOf(words, wide, first[i]));
            Assert.Equal(first[i], NameOf(words, wide, second[i]));
        }
    }

    // The earlier term is the one that reads a variable at the border: the first of a word, the last
    // one, or one in a word that the later term does not need. All read past the 63rd: a term that does
    // not is not compared with an earlier one that does.
    [Theory]
    [InlineData(64, 101, 81, 101)]
    [InlineData(63, 101, 81, 101)]
    [InlineData(65, 128, 70, 90)]
    [InlineData(100, 129, 90, 120)]
    [InlineData(100, 141, 90, 120)]
    [InlineData(64, 192, 66, 127)]
    [InlineData(70, 90, 63, 65)]
    public void A_copy_of_a_term_at_a_border_is_found(int first, int second, int one, int other)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var f = new File();
        uint g = f.Add(ExprKind.Const, 1), h = f.Add(ExprKind.Const, 2);
        uint[] Make(int a, int b)
        {
            uint body = f.Spine(g, [0, a, b]), free = f.Spine(g, [a, b]);
            return [f.Add(ExprKind.Lam, h, body), f.Add(ExprKind.ForallE, free, body), f.Add(ExprKind.Lam, h, free), f.Add(ExprKind.App, free, free), f.Add(ExprKind.App, h, free)];
        }
        uint[] earlier = Make(first, second), later = Make(one, other);
        WideWords plain = f.Check(out uint[] words, out ShapeNumbers.WideNames wide);
        Assert.Equal(0, plain.Missed);
        Assert.Equal(earlier, later.Select(t => NameOf(words, wide, t)));
        Assert.Equal(earlier, earlier.Select(t => NameOf(words, wide, t)));
    }

    // Two functions whose type reads a near variable, over bodies that read their own variable only but hide
    // so many that they have no name. The functions are not wide. The words of all such bodies are alike, so
    // nothing may be compared with them. Other terms lie in the places around.
    [Fact]
    public void A_function_over_a_body_without_a_name_keeps_its_own()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int Parts = 40;
        var f = new File();
        f.Pad(Parts);
        for (uint type = 0; type < Parts; type++)
            for (uint body = 0; body < 9; body++) f.Add(ExprKind.Lam, type, body);
        // For these the place of a function is the one of its type.
        uint[] types = [.. Enumerable.Range(1, Parts - 1).Select(t => f.Spine((uint)t, [0]))];
        foreach (uint type in types)
            for (uint body = 0; body < 9; body++) f.Add(ExprKind.Lam, type, body);
        uint Body(uint head)
        {
            uint body = f.Spine(head, Enumerable.Range(0, 71));
            for (int i = 0; i < 70; i++) body = f.Add(ExprKind.Lam, 3, body);
            return body;
        }
        uint one = Body(1), two = Body(2);
        // The words of the bodies are made in an earlier block than those of the functions.
        f.Pad(2 * Block);
        var made = new List<uint>();
        foreach (ExprKind kind in new[] { ExprKind.Lam, ExprKind.ForallE })
            foreach (uint type in types)
                foreach (uint body in new[] { one, two }) made.Add(f.Add(kind, type, body));
        WideWords plain = f.Check(out uint[] words, out ShapeNumbers.WideNames wide);
        Assert.Equal((ShapeNumbers.Named, ShapeNumbers.Named), (words[one], words[two]));
        Assert.Equal(ShapeNumbers.Named, NameOf(words, wide, one));
        foreach (uint t in made)
        {
            Assert.Equal((int)t, plain.First[t]);
            Assert.Equal(1U, (uint)f.Terms[(int)t].LooseBVars);
            Assert.Equal(1UL, f.Terms[(int)t].Reads);
            Assert.Equal(t, words[t] & ShapeNumbers.Name);
        }
    }

    // A body reads variables on both sides of a border, and under the binder each is one less.
    [Fact]
    public void No_variable_is_lost_under_a_binder()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var f = new File();
        uint g = f.Add(ExprKind.Const, 1);
        for (int v = 1; v < 200; v++)
            foreach (int more in new[] { 0, 1, 2, 31, 63, 64 })
                foreach (bool own in new[] { false, true })
                {
                    uint body = f.Spine(g, own ? [v, 0, v + more] : [v, v + more]);
                    foreach (ExprKind kind in new[] { ExprKind.Lam, ExprKind.ForallE })
                        f.Add(kind, g, f.Add(kind, f.Add(ExprKind.BVar, (uint)(v / 2)), body));
                    f.Add(ExprKind.App, f.Add(ExprKind.LetE, g, g, body), g);
                }
        WideWords plain = f.Check(out _, out _);
        Assert.Equal(0, plain.Unnamed);
        Assert.True(plain.Copies > 3000, $"{plain.Copies} copies");
        Assert.True(plain.Missed < 50, $"{plain.Missed} missed");
    }

    // Terms of every kind over variables on both sides of the borders, or over all.
    private static File Random(int seed, int count, int width, int near)
    {
        var random = new Random(seed);
        var f = new File();
        f.Add(ExprKind.Const, 1);
        f.Add(ExprKind.Const, 2);
        f.Add(ExprKind.Sort, 1);
        if (width > 0) for (uint i = 0; i < width; i++) f.Add(ExprKind.BVar, i);
        else foreach (uint i in new uint[] { 0, 1, 29, 30, 31, 32, 61, 62, 63, 64, 65, 126, 127, 128, 129, 191, 192 }) f.Add(ExprKind.BVar, i);
        uint few = (uint)f.Terms.Count;
        while (f.Terms.Count < count)
        {
            uint Any() => (uint)(random.Next(2) == 0 ? f.Terms.Count - 1 - random.Next(Math.Min(f.Terms.Count, near)) : random.Next((int)few));
            BinderInfo binder = random.Next(4) == 0 ? BinderInfo.Implicit : BinderInfo.Default;
            _ = random.Next(16) switch
            {
                0 or 1 or 2 => f.Add(ExprKind.Lam, Any(), Any(), 0, binder),
                3 or 4 or 5 => f.Add(ExprKind.ForallE, Any(), Any(), 0, binder),
                6 or 7 => f.Add(ExprKind.Proj, (uint)random.Next(2), (uint)random.Next(2), Any()),
                8 => f.Add(ExprKind.LetE, Any(), Any(), Any()),
                _ => f.Add(ExprKind.App, Any(), Any()),
            };
        }
        return f;
    }

    [Theory]
    [InlineData(1, 0, 4)]
    [InlineData(2, 0, 20)]
    [InlineData(3, 0, 200)]
    [InlineData(4, 69, 10)]
    [InlineData(5, 74, 30)]
    [InlineData(6, 66, 6)]
    [InlineData(7, 80, 100)]
    [InlineData(8, 140, 8)]
    [InlineData(9, 140, 300)]
    [InlineData(10, 300, 40)]
    public void Every_name_is_a_copy_and_every_set_is_exact(int seed, int width, int near)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        File f = Random(seed, 2 * Block + 9_000, width, near);
        WideWords plain = f.Check(out _, out _);
        Assert.True(plain.Wide > 5_000, $"{plain.Wide} wide");
        Assert.True(plain.Copies > 300, $"{plain.Copies} copies");
        Assert.True(plain.Missed * 5 < plain.Copies, $"{plain.Missed} missed of {plain.Copies}");
    }

    // The last term of a block may be an application, and so may all others.
    [Theory]
    [InlineData(Block - 1)]
    [InlineData(Block)]
    [InlineData(Block + 1)]
    [InlineData(2 * Block)]
    [InlineData(3 * Block - 1)]
    public void Each_application_has_its_name_wherever_a_block_ends(int count)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var random = new Random(count);
        var f = new File();
        f.Add(ExprKind.Const, 1);
        for (uint i = 0; i < 12; i++) f.Add(ExprKind.BVar, i);
        while (f.Terms.Count < count)
        {
            int last = f.Terms.Count;
            f.Add(ExprKind.App, (uint)random.Next(Math.Max(0, last - 40), last), (uint)random.Next(13));
        }
        Node[] terms = [.. f.Terms];
        uint[] words = WideWords.Number(terms, out ShapeNumbers.WideNames wide);
        var plain = new WideWords(terms);
        plain.Near(words, wide);
        int copies = 0;
        for (int id = 13; id < count; id++)
        {
            uint expected = terms[id].Reads == 0 ? (uint)id : (uint)plain.First[id];
            if (expected != id) copies++;
            if ((words[id] & ShapeNumbers.Name) != expected) Assert.Fail($"{id} of {count}: named {words[id]:x}, not {expected:x}");
        }
        Assert.True(copies > 1000, $"{copies} copies");
    }

    // Applications that all begin their search at one place use up the steps that a block has. The others
    // of the block that need a second place name themselves, and the next block has steps again.
    [Fact]
    public void Terms_made_to_collide_cost_no_more_than_a_block_has_steps()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int Heads = 24_001, Colliding = 3_000;
        var f = new File();
        uint variable = f.Add(ExprKind.BVar, 0), constants = (uint)f.Terms.Count;
        for (uint i = 0; i < Heads; i++) f.Add(ExprKind.Const, i + 1);
        uint heads = (uint)f.Terms.Count;
        for (uint i = 0; i < Heads; i++) f.Add(ExprKind.App, constants + i, variable);
        f.Pad(2 * Block - f.Terms.Count);
        // The place is chosen by the function and eight times the argument.
        uint Collide(int i) => f.Add(ExprKind.App, heads + (uint)(Heads - 1 - 8 * i), heads + (uint)i);
        uint first = Collide(0);
        for (int i = 1; i < Colliding; i++) Collide(i);
        uint near = Collide(0), far = Collide(100);
        f.Pad(3 * Block - f.Terms.Count);
        uint later = Collide(100);
        f.Pad(4 * Block - f.Terms.Count);
        Node[] terms = [.. f.Terms];
        uint[] words = WideWords.Number(terms, out ShapeNumbers.WideNames wide);
        new WideWords(terms).Near(words, wide);
        Assert.Equal((first, far, first + 100), (words[near] & ShapeNumbers.Name, words[far] & ShapeNumbers.Name, words[later] & ShapeNumbers.Name));
    }

    // A binder that reads near variables only can hide a body past them, and one below the 65th a body past that.
    [Fact]
    public void A_body_past_a_border_is_told_apart_in_a_binder_that_is_not()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var f = new File();
        uint g = f.Add(ExprKind.Const, 1);
        var binders = new List<uint>();
        foreach (int last in new[] { 30, 31, 32, 62, 63, 64, 65, 127, 128, 129 })
            foreach (int count in new[] { 1, 2, 40, 62, 63 })
            {
                if (count > last) continue;
                int[] set = [.. Enumerable.Range(last - count + 1, count)];
                foreach (bool own in new[] { false, true })
                {
                    if (own && count == 63) continue;
                    uint body = f.Spine(g, own ? set.Prepend(0) : set);
                    binders.Add(f.Add(ExprKind.Lam, g, body));
                    binders.Add(f.Add(ExprKind.Lam, f.Add(ExprKind.BVar, (uint)last - 1), body));
                    binders.Add(f.Add(ExprKind.ForallE, f.Add(ExprKind.BVar, 0), body));
                }
            }
        WideWords plain = f.Check(out uint[] words, out ShapeNumbers.WideNames wide);
        Assert.True(plain.Missed < 100, $"{plain.Missed} missed");
        foreach (uint one in binders)
            foreach (uint other in binders)
                if (plain.First[one] != plain.First[other]) Assert.NotEqual(NameOf(words, wide, one), NameOf(words, wide, other));
    }

    // The thread that numbers beside the reader gives the numbers and the names that one call gives,
    // however far it came.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(Block - 1)]
    public void The_names_do_not_depend_on_who_makes_them(int more)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        Node[] terms = [.. Random(11, 9 * Block + more, 80, 40).Terms];
        uint[] all = WideWords.Number(terms, out ShapeNumbers.WideNames wide);
        foreach (int step in new[] { 1000, Block, 3 * Block + 5 })
        {
            TermUnit[] units = Numbered(terms);
            var follower = new ShapeNumbers.Follower(units);
            for (int done = step; done < terms.Length - 100; done += step) follower.Completed(done * TermNodes.Step);
            // One time it comes to the end, and at other times it is stopped on the way.
            FieldInfo reached = typeof(ShapeNumbers.Follower).GetField("_numbered", Hidden)!;
            if (step == Block) Assert.True(SpinWait.SpinUntil(() => (int)reached.GetValue(follower)! >= 8 * Block, 60_000));
            else SpinWait.SpinUntil(() => (int)reached.GetValue(follower)! >= 2 * Block, 1_000);
            follower.Stop();
            uint[] found = PlacedNames(follower.Finish(units, out ShapeNumbers.WideNames other));
            other = PlacedNames(other);
            for (int id = 0; id < all.Length; id++)
                if (all[id] != found[id]) Assert.Fail($"{id}, {terms[id].Tag} by {step}: {all[id]:x} is expected and {found[id]:x} found");
            Assert.Equal((wide.Count, wide.FarCount), (other.Count, other.FarCount));
            for (int i = 1; i < wide.Count; i++)
            {
                Assert.Equal((wide.Entries[i].Support, wide.Entries[i].Name), (other.Entries[i].Support, other.Entries[i].Name));
                if (wide.Entries[i].Support == ulong.MaxValue) Assert.Equal(wide.Entries[i].Far, other.Entries[i].Far);
            }
            // Nothing is written in the first place, which stands for no set.
            Assert.True(wide.Far.AsSpan(1, wide.FarCount - 1).SequenceEqual(other.Far.AsSpan(1, other.FarCount - 1)));
        }
    }

    // A file with a great many sets past the 64th variable gets no names for the last of them.
    [Fact]
    public void Without_room_for_a_set_there_is_no_name()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        Node[] terms = [.. Random(12, 2 * Block, 300, 60).Terms];
        uint[] words = WideWords.Number(terms, out ShapeNumbers.WideNames wide);
        var plain = new WideWords(terms);
        plain.Near(words, wide);
        Assert.True(plain.Full > 100 && plain.Copies > 100, $"{plain.Full} without room, {plain.Copies} copies");
        Assert.True(wide.FarCount <= terms.Length);
    }

    [Fact]
    public void A_file_without_such_terms_has_no_room_for_them()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var f = new File();
        uint g = f.Add(ExprKind.Const, 1);
        for (int i = 0; i < Block; i++) f.Add(ExprKind.App, g, f.Add(ExprKind.BVar, (uint)i % 63));
        f.Check(out _, out ShapeNumbers.WideNames wide);
        Assert.Equal((0L, 1), (wide.Bytes, wide.Count));
        // One is enough, in the last block and in the last place.
        uint last = f.Add(ExprKind.App, g, f.Add(ExprKind.BVar, 63));
        f.Check(out _, out wide);
        Assert.Equal(3, wide.Count);
        // It has a name also with fewer slots than terms.
        Node[] terms = [.. f.Terms];
        uint[] words = Number(terms, 1 << 10, out wide);
        Assert.Equal(3, wide.Count);
        // A constant applied to any one variable is a copy of the first such term.
        Assert.Equal(2, new WideWords(terms).First[last]);
        Assert.Equal(2u, NameOf(words, wide, last));
    }

    // A fork reads the names with the words, and both go when a loaded term is taken back.
    [Fact]
    public void The_names_stay_and_go_with_the_words()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int Terms = 1 << 19;
        var a = new ExprArena(new LevelArena());
        a.BeginBulkLoad();
        for (int i = 0; i < Terms; i++) a.BVar((uint)i % 90);
        a.EndBulkLoad();
        Assert.True(a.CompactLoadedBlocks());
        ArenaRetention before = a.RetainedBytes;
        Assert.Same(ShapeNumbers.WideNames.None, a.LoadedWideShapes);
        Assert.True(a.NumberLoadedTerms());
        ShapeNumbers.WideNames wide = a.LoadedWideShapes;
        Assert.Equal(1 + Enumerable.Range(0, Terms).Count(i => i % 90 >= 63), wide.Count);
        Assert.Equal(before with { LevelSideTableBytes = before.LevelSideTableBytes + 6L * Terms + wide.Bytes }, a.RetainedBytes);
        ExprArena.ArenaMark all = a.Mark();
        a.Freeze();
        ExprArena fork = a.Fork(a.Levels.Fork());
        Assert.Same(wide, fork.LoadedWideShapes);
        a.Thaw();
        a.RollbackTo(all with { Nodes = Terms / 2 + 11 });
        Assert.Empty(a.LoadedShapes);
        Assert.Same(ShapeNumbers.WideNames.None, a.LoadedWideShapes);
    }

    private delegate uint Evaluate(ExprId expr, ReadOnlySpan<uint> registers, uint sub, uint epoch);
    private delegate int Open(ExprId expr, uint env, uint sub, bool create);

    // What a term says with the values of its variables written in.
    private static string Written(ExprArena a, uint id, uint[] captured, int depth)
    {
        Node n = a.PlacedTerm(Nth(id));
        return n.Tag switch
        {
            ExprKind.BVar => n.A < depth ? $"b{n.A}" : $"v{captured[captured.Length - 1 - ((int)n.A - depth)]}",
            ExprKind.App => $"({Written(a, n.A, captured, depth)} {Written(a, n.B, captured, depth)})",
            ExprKind.Lam or ExprKind.ForallE => $"[{n.Tag} {Written(a, n.A, captured, depth)} {Written(a, n.B, captured, depth + 1)}]",
            _ => $"{n.Tag}{n.A}",
        };
    }

    // Two terms get one value, and one entry of the graph that keeps what was found out about a term, only
    // if they say the same with the values written in, whichever comes first: with names for the wide
    // ones, without them, and without any. With names, two copies over the same values share an entry.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void Values_are_shared_by_terms_that_say_the_same(int names)
    {
        if (names != 0 && !ProcessorParts.NamesOfTerms) return;
        const int Width = 140;
        var lines = new List<string> { ProfileFixtures.Header, """{"il":1,"succ":0}""", """{"in":1,"str":{"pre":0,"str":"g"}}""", """{"in":2,"str":{"pre":0,"str":"x"}}""" };
        int next = 0;
        int Line(string body) { lines.Add(body.Replace("@", $"{next}", StringComparison.Ordinal)); return next++; }
        int g = Line("""{"const":{"name":1,"us":[]},"ie":@}""");
        int Var(int i) => Line($$$"""{"bvar":{{{i}}},"ie":@}""");
        int Spine(IEnumerable<int> set) => set.Aggregate(g, (head, v) => Line($$$"""{"app":{"arg":{{{Var(v)}}},"fn":{{{head}}}},"ie":@}"""));
        var terms = new List<int>();
        foreach (int at in new[] { 0, 5, 29, 30, 31, 32, 60, 61, 62, 63, 64, 65, 70, 90 })
            foreach (int count in new[] { 1, 2, 3, 5, 31, 40 })
            {
                int body = Spine(Enumerable.Range(at + 1, count).Prepend(0)), type = Spine([at]);
                terms.Add(Line($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{body}}},"name":2,"type":{{{g}}}}}"""));
                terms.Add(Line($$$"""{"forallE":{"binderInfo":"default","body":{{{body}}},"name":2,"type":{{{type}}}},"ie":@}"""));
                // The two outer ones only, and a body without its own variable.
                int ends = Spine([at + count, at + 1]);
                terms.Add(Line($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{ends}}},"name":2,"type":{{{g}}}}}"""));
            }
        for (int i = 0; i < 1 << 18; i++) Line("""{"bvar":0,"ie":@}""");
        var text = new StringBuilder();
        foreach (string line in lines) text.Append(line).Append('\n');
        ExportFile file = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
        if (names != 0) WideWords.Give(file.Exprs, named: names == 2);
        var store = new ValueStore();
        var checker = new ValueChecker(new TypeChecker(new Env(), file.Exprs), new Env(), file.Exprs, file.Levels, store);
        store = checker; // It has taken over what the store held.
        T Method<T>(string name) where T : Delegate => typeof(ValueChecker).GetMethod(name, Hidden)!.CreateDelegate<T>(checker);
        void Set(string name, object value) => typeof(ValueChecker).GetField(name, Hidden)!.SetValue(checker, value);
        Method<Action>("SyncShapeLoaded")();
        Set("_shapeNumbers", file.Exprs.LoadedShapes);
        Set("_wideNames", file.Exprs.LoadedWideShapes);
        Set("_fuelGranted", long.MaxValue / 2);
        Method<Action>("RefreshBurnLimit")();
        var eval = Method<Evaluate>("EvalRev");
        var epoch = Method<Func<uint>>("NextRevEpoch");
        var open = Method<Open>("OpenClosure");
        var entries = new Dictionary<int, string>();
        var values = new Dictionary<uint, string>();
        var copies = new WideWords(file.Exprs.PlacedTerms());
        var saying = new Dictionary<(int, string), HashSet<int>>();
        int met = 0;
        for (int seed = 0; seed < 4; seed++)
        {
            // Few values, so that far variables have what near ones have.
            uint[] registers = [.. Enumerable.Range(0, Width).Select(i => store.MkConstMono(new NameId(1000 + (seed == 0 ? 0 : i * seed % (3 + seed)))))];
            uint env = store.EnvFrame(registers.AsEnumerable().Reverse().ToArray());
            foreach (int term in seed % 2 == 0 ? terms : terms.AsEnumerable().Reverse())
            {
                uint value = eval(Nth(term), registers, ValueStore.EmptySub, epoch());
                string says = Written(file.Exprs, (uint)term, registers, 0);
                if (values.TryGetValue(value, out string? known)) { Assert.Equal(known, says); met++; }
                else values.Add(value, says);
                int entry = open(Nth(term), env, ValueStore.EmptySub, true);
                Assert.True(entry > 0);
                Assert.Equal(entry, open(Nth(term), env, ValueStore.EmptySub, false));
                if (entries.TryGetValue(entry, out known)) Assert.Equal(known, says);
                else entries.Add(entry, says);
                var key = (copies.First[term], says);
                if (!saying.TryGetValue(key, out HashSet<int>? same)) saying.Add(key, same = []);
                same.Add(entry);
            }
        }
        Assert.True(met > 200, $"{met} shared");
        Assert.True(entries.Count < 4 * terms.Count);
        if (names == 2) Assert.All(saying, s => Assert.Single(s.Value));
    }

    // Once there was no room for the names of a block, its terms have none. A later term must not get
    // one, even if there is room again: the names of its parts would be read where none were written.
    [Fact]
    public void After_a_block_without_room_no_further_terms_get_names()
    {
        MethodInfo grow = typeof(ShapeNumbers).GetMethod("GrowWide", BindingFlags.Static | BindingFlags.NonPublic)!;
        var open = new ShapeNumbers.WideNames();
        Assert.Equal(true, grow.Invoke(null, [open, 2]));
        Assert.NotEmpty(open.Entries);
        var closed = new ShapeNumbers.WideNames { Closed = true };
        Assert.Equal(false, grow.Invoke(null, [closed, 2]));
        Assert.Empty(closed.Entries);
    }
}
#endif
