// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Two loaded terms that differ in the names written at their binders are copies of each other.
/// Nothing else may differ: not a variable, a domain, a body, the kind of binder or its annotation.
/// </summary>
public sealed class BinderNamesInCopiesTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic;

    private sealed class Export
    {
        private readonly List<string> _lines = [ProfileFixtures.Header, """{"il":1,"succ":0}"""];
        private readonly Dictionary<string, int> _ids = [];
        private readonly Dictionary<string, int> _names = [];

        internal int Name(string text)
        {
            if (_names.TryGetValue(text, out int id)) return id;
            _names[text] = id = _names.Count + 1;
            _lines.Add($$$"""{"in":{{{id}}},"str":{"pre":0,"str":"{{{text}}}"}}""");
            return id;
        }

        private int Line(string body)
        {
            if (_ids.TryGetValue(body, out int id)) return id;
            _ids[body] = id = _ids.Count;
            _lines.Add(body.Replace("@", id.ToString(CultureInfo.InvariantCulture), StringComparison.Ordinal));
            return id;
        }

        internal int Sort(int level) => Line($$$"""{"ie":@,"sort":{{{level}}}}""");
        internal int Const(string name) => Line($$$"""{"const":{"name":{{{Name(name)}}},"us":[]},"ie":@}""");
        internal int Var(int index) => Line($$$"""{"bvar":{{{index}}},"ie":@}""");
        internal int Lam(string x, int type, int body, string info = "default")
            => Line($$$"""{"ie":@,"lam":{"binderInfo":"{{{info}}}","body":{{{body}}},"name":{{{Name(x)}}},"type":{{{type}}}}}""");
        internal int Pi(string x, int type, int body, string info = "default")
            => Line($$$"""{"forallE":{"binderInfo":"{{{info}}}","body":{{{body}}},"name":{{{Name(x)}}},"type":{{{type}}}},"ie":@}""");

        internal int App(int fn, params int[] args)
        {
            foreach (int arg in args) fn = Line($$$"""{"app":{"arg":{{{arg}}},"fn":{{{fn}}}},"ie":@}""");
            return fn;
        }

        // Whole blocks are kept as loaded, and from two on the terms are numbered by the reader.
        internal ExportFile Load(int blocks)
        {
            var text = new StringBuilder();
            foreach (string line in _lines) text.Append(line).Append('\n');
            int at = _ids.Count;
            for (int i = 0; i < blocks << 18; i++) text.Append("{\"bvar\":0,\"ie\":").Append(at++).Append("}\n");
            return new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
                .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
        }
    }

    private static uint Representative(uint[] numbers, int term)
    {
        Assert.Equal(0u, numbers[term] & ShapeNumbers.Named);
        return numbers[term] & ShapeNumbers.Name;
    }

    // Slots zero stands for the table that most files get. One slot makes every search meet others, and
    // 64 give the binders just more places than there are of them here.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(64)]
    public void Only_the_name_of_a_binder_may_differ(int slots)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var t = new Export();
        int b = t.Const("B"), c = t.Const("C"), g = t.Const("g");
        int Body(int free) => t.App(g, t.Var(0), t.Var(free + 1));
        int lam = t.Lam("x", b, Body(2)), pi = t.Pi("x", b, Body(2));
        int[] copies = [t.Lam("y", b, Body(2)), t.Lam("a", b, Body(5)), t.Pi("y", b, Body(2)), t.Pi("a", b, Body(5))];
        int[] others =
        [
            t.Lam("x", c, Body(2)), t.Lam("x", t.App(c, t.Var(2)), Body(2)), t.Lam("x", b, t.App(g, t.Var(3), t.Var(0))),
            t.Lam("x", b, t.App(g, t.Var(3), t.Var(3))), t.Lam("x", b, t.App(g, t.Var(0), t.Var(3)), "implicit"), t.Lam("x", b, t.App(g, t.Var(4), t.Var(3))),
            t.Pi("x", c, Body(2)), t.Pi("x", b, t.App(g, t.Var(3), t.Var(0))), t.Pi("x", b, Body(2), "implicit"), t.Pi("x", b, Body(2), "instImplicit"),
        ];
        // The names inside a term do not split the terms around it either.
        int inner = t.App(g, t.Lam("x", b, t.Pi("y", b, t.App(g, t.Var(1), t.Var(0), t.Var(2))))), same = t.App(g, t.Lam("y", b, t.Pi("x", b, t.App(g, t.Var(1), t.Var(0), t.Var(6)))));
        int swapped = t.App(g, t.Lam("y", b, t.Pi("x", b, t.App(g, t.Var(0), t.Var(1), t.Var(6)))));
        ReadOnlySpan<Node> terms = t.Load(1).Exprs.PlacedTerms();
        uint[] numbers = Number(terms, slots != 0 ? slots : ShapeNumbers.SlotsFor(terms.Length), out _);
        // With one slot the table is full after two terms, and those that find no place there keep their own names.
        if (slots != 1)
        {
            Assert.Equal(Representative(numbers, lam), Representative(numbers, copies[0]));
            Assert.Equal(Representative(numbers, lam), Representative(numbers, copies[1]));
            Assert.Equal(Representative(numbers, pi), Representative(numbers, copies[2]));
            Assert.Equal(Representative(numbers, pi), Representative(numbers, copies[3]));
        }
        Assert.NotEqual(Representative(numbers, lam), Representative(numbers, pi));
        foreach (int other in others)
        {
            Assert.NotEqual(Representative(numbers, lam), Representative(numbers, other));
            Assert.NotEqual(Representative(numbers, pi), Representative(numbers, other));
        }
        Assert.Equal(others.Length, others.Select(o => Representative(numbers, o)).Distinct().Count());
        if (slots != 1) Assert.Equal(Representative(numbers, inner), Representative(numbers, same));
        Assert.NotEqual(Representative(numbers, inner), Representative(numbers, swapped));
    }

    // Terms without a number are described on demand: in one word, by ranks, or past the 64th variable
    // with a wide support. Only names may differ in each of them.
    [Theory]
    [InlineData(0)]
    [InlineData(40)]
    [InlineData(70)]
    public void Only_the_name_may_differ_in_a_term_described_on_demand(int shift)
    {
        var t = new Export();
        int b = t.Const("B"), c = t.Const("C"), g = t.Const("g");
        int Body(int free) => t.App(g, t.Var(0), t.Var(free + 1));
        int near = 2 + shift, far = 5 + shift;
        int lam = t.Lam("x", b, Body(near)), pi = t.Pi("x", b, Body(near));
        int[] lams = [t.Lam("y", b, Body(near)), t.Lam("a", b, Body(far))], pis = [t.Pi("y", b, Body(near)), t.Pi("a", b, Body(far))];
        int[] others =
        [
            t.Lam("x", c, Body(near)), t.Lam("x", t.App(c, t.Var(near)), Body(near)), t.Lam("x", b, t.App(g, t.Var(near + 1), t.Var(0))),
            t.Lam("x", b, t.App(g, t.Var(near + 1), t.Var(near + 1))), t.Lam("x", b, t.App(g, t.Var(near + 2), t.Var(near + 1))),
            t.Lam("x", b, Body(near), "implicit"), t.Lam("x", b, Body(near), "instImplicit"),
            t.Pi("x", c, Body(near)), t.Pi("x", b, t.App(g, t.Var(near + 1), t.Var(0))), t.Pi("x", b, Body(near), "implicit"), t.Pi("x", b, Body(near), "instImplicit"),
        ];
        ExportFile file = t.Load(1);
        var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true };
        ValueChecker checker = new(tc, new Env(), file.Exprs, new LevelArena());
        object? Call(string name, params object[] args)
            => (typeof(ValueChecker).GetMethod(name, Hidden) ?? throw new MissingMethodException(name)).Invoke(checker, args);
        Call("SyncShapeLoaded");
        uint Describe(int term) => ((ExprId)Call("ShapeOfFirst", Nth(term), file.Exprs[Nth(term)])!).Value;
        uint first = Describe(lam), second = Describe(pi);
        Assert.NotEqual(first, second);
        Assert.All(lams, copy => Assert.Equal(first, Describe(copy)));
        Assert.All(pis, copy => Assert.Equal(second, Describe(copy)));
        uint[] rest = [.. others.Select(Describe)];
        Assert.DoesNotContain(first, rest);
        Assert.DoesNotContain(second, rest);
        Assert.Equal(rest.Length, rest.Distinct().Count());
    }

    // c t s (r t) has a type exactly if t and s are equal. The second term has other names at its
    // binders, among them those that the first one has at other binders, so a copy that followed the
    // names, or a term wrongly taken for a copy, would make a wrong proof pass. With 31 binders and
    // more, and without numbers, the terms are described on demand.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_term_with_other_names_is_judged_by_its_variables(bool numbered)
    {
        var t = new Export();
        int type = t.Sort(1), b = t.Const("B"), g = t.Const("g"), h = t.Const("h"), k = t.Const("k"), e = t.Const("E"), r = t.Const("r"), c = t.Const("c");
        int Pis(int n, int body) { for (; n > 0; n--) body = t.Pi("p", b, body); return body; }
        int Lams(int n, int body) { for (; n > 0; n--) body = t.Lam("p", b, body); return body; }
        (string Name, int Type)[] axioms =
        [
            ("B", type), ("g", Pis(5, b)), ("h", t.Pi("f", Pis(2, b), b)), ("k", t.Pi("f", t.Pi("u", b, type), b)), ("E", Pis(2, type)),
            ("r", t.Pi("u", b, t.App(e, t.Var(0), t.Var(0)))), ("c", Pis(2, t.Pi("u", t.App(e, t.Var(1), t.Var(0)), b))),
        ];
        int Term(string outer, string inner, bool turned, int x, int y, int lift) => t.App(h, t.Lam(outer, b, t.Lam(inner, b,
            t.App(g, t.Var(turned ? 0 : 1), t.Var(x + lift + 2), t.Var(turned ? 1 : 0), t.Var(y + lift + 2),
                t.App(k, t.Lam(inner, b, t.App(e, t.Var(x + lift + 3), t.Var(turned ? 1 : 0))))))));
        int Equal(int l, int m) => t.App(c, l, m, t.App(r, l));
        (string, string)[] names = [("x", "y"), ("y", "x"), ("x", "x"), ("v", "w")];
        var cases = new List<(int Type, int Value, bool Good, string What)>();
        foreach (int binders in new[] { 3, 29, 30, 31, 33, 66 })
            foreach (var (outer, inner) in names)
                for (int code = 0; code < 8; code++)
                {
                    int top = binders - 1, x = (code & 1) == 0 ? top : 0, y = (code & 2) == 0 ? 0 : top;
                    bool turned = (code & 4) != 0;
                    int warm = t.App(h, t.Lam("x", b, t.Lam("y", b, Term("x", "y", false, top, 0, 2))));
                    int body = t.App(g, warm, Equal(Term("x", "y", false, top, 0, 0), Term(outer, inner, turned, x, y, 0)), t.Var(0), t.Var(0), t.Var(0));
                    cases.Add((Pis(binders, b), Lams(binders, body), code == 0, $"{binders}: {outer} {inner} {code}"));
                }
        ExportFile file = t.Load(numbered ? 2 : 1);
        Assert.Equal(numbered && ShapeNumbers.IsSupported, ((ushort[])typeof(ExprArena).GetField("_shapeNumbers", Hidden)!.GetValue(file.Exprs)!).Length != 0);
        foreach (bool goodFirst in new[] { true, false })
        {
            var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true };
            foreach (var (name, axiom) in axioms)
                tc.AddDeclaration(ConstantKind.Axiom, file.Names.FromParts(name), [], Nth(axiom), null);
            int at = 0;
            foreach (var (goal, value, good, what) in cases.OrderBy(one => one.Good != goodFirst))
            {
                Exception? thrown = Record.Exception(() => tc.AddDeclaration(ConstantKind.Definition,
                    file.Names.FromParts($"d{at++}"), [], Nth(goal), Nth(value)));
                Assert.True(good ? thrown is null : thrown is TypeCheckException, $"{what}, good={good}: {thrown}");
            }
        }
    }
}
#endif
