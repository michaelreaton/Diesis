// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Round 30: a loaded term is keyed by its shape and the values of all its captures.
/// Two copies of a term whose loose variables differ by an order-preserving renaming share
/// one node, with its value and judgment. Every case here sets a term beside a near copy and asks the kernel
/// whether the two are equal, so a wrongly shared node is a wrong acceptance.
/// </summary>
public abstract class Round30CapturedClosureTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    // Terms of one export. The reader keeps whole blocks of 2^18 nodes as the
    // loaded prefix, and only loaded nodes take part in shapes.
    internal sealed class Terms
    {
        private readonly List<string> _lines =
            [ProfileFixtures.Header, """{"il":1,"succ":0}""", """{"il":2,"succ":1}"""];
        private readonly Dictionary<string, int> _ids = [];
        private readonly Dictionary<string, int> _names = [];
        private int _exprs;

        public int Name(string text)
        {
            if (_names.TryGetValue(text, out int id)) return id;
            id = _names.Count + 1;
            _names[text] = id;
            _lines.Add($$$"""{"in":{{{id}}},"str":{"pre":0,"str":"{{{text}}}"}}""");
            return id;
        }

        private int Expr(string body)
        {
            if (_ids.TryGetValue(body, out int id)) return id;
            id = _exprs++;
            _ids[body] = id;
            _lines.Add(body.Replace("@", id.ToString(CultureInfo.InvariantCulture), StringComparison.Ordinal));
            return id;
        }

        public int Sort(int level) => Expr($$$"""{"ie":@,"sort":{{{level}}}}""");
        public int Const(string name, string levels = "") => Expr($$$"""{"const":{"name":{{{Name(name)}}},"us":[{{{levels}}}]},"ie":@}""");
        public int Var(int index) => Expr($$$"""{"bvar":{{{index}}},"ie":@}""");
        public int Pi(string x, int type, int body) => Expr($$$"""{"forallE":{"binderInfo":"default","body":{{{body}}},"name":{{{Name(x)}}},"type":{{{type}}}},"ie":@}""");
        public int Lam(string x, int type, int body) => Expr($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{body}}},"name":{{{Name(x)}}},"type":{{{type}}}}}""");
        public int App(int fn, params int[] args)
        {
            foreach (int arg in args) fn = Expr($$$"""{"app":{"arg":{{{arg}}},"fn":{{{fn}}}},"ie":@}""");
            return fn;
        }

        // Binders over n variables of one type, outermost first.
        public int Pis(int n, int type, int body)
        {
            for (int i = 0; i < n; i++) body = Pi("x", type, body);
            return body;
        }

        public int Lams(int n, int type, int body)
        {
            for (int i = 0; i < n; i++) body = Lam("x", type, body);
            return body;
        }

        public ExportFile Load()
        {
            var text = new StringBuilder();
            foreach (string line in _lines) text.Append(line).Append('\n');
            for (int i = 0; i < 1 << 18; i++) text.Append("{\"bvar\":0,\"ie\":").Append(_exprs++).Append("}\n");
            return new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
                .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
        }
    }

    // B : Type, g : B^5 -> B, m : B^40 -> B, h : (B -> B) -> B, E : B -> B -> Type,
    // k : (a b : B) -> (E a b -> B) -> B, r : (b : B) -> E b b, c : (a b : B) -> E a b -> B, u.{l} : B^3 -> B.
    // c t s (r t) has a type exactly if t and s are equal.
    private sealed class World
    {
        public readonly Terms T = new();
        public readonly int B, G, H, K, M;
        private readonly int _type, _e, _r, _c, _gType, _hType, _kType, _eType, _rType, _cType, _uType, _mType;
        private readonly List<(int Type, int Value, bool Good, string What)> _cases = [];

        public World()
        {
            _type = T.Sort(1);
            B = T.Const("B");
            G = T.Const("g");
            H = T.Const("h");
            K = T.Const("k");
            M = T.Const("m");
            _e = T.Const("E");
            _r = T.Const("r");
            _c = T.Const("c");
            _gType = T.Pis(5, B, B);
            _uType = T.Pis(3, B, B);
            _mType = T.Pis(40, B, B);
            _hType = T.Pi("f", T.Pi("x", B, B), B);
            _eType = T.Pis(2, B, _type);
            _kType = T.Pis(2, B, T.Pi("f", T.Pi("q", Edge(1, 0), B), B));
            _rType = T.Pi("b", B, T.App(_e, T.Var(0), T.Var(0)));
            _cType = T.Pis(2, B, T.Pi("p", T.App(_e, T.Var(1), T.Var(0)), B));
        }

        // The type E a b of two variables.
        public int Edge(int a, int b) => T.App(_e, T.Var(a), T.Var(b));

        public int Same(int t, int s) => T.App(_c, t, s, T.App(_r, t));

        public void Case(int binders, int body, bool good, string what)
            => _cases.Add((T.Pis(binders, B, B), T.Lams(binders, B, body), good, what));

        // One checker sees every case in order. A rejected case must leave
        // nothing behind that changes the verdict of a later one.
        public void Run(bool valueKernel)
        {
            var names = new (string Name, int Type)[]
                { ("B", _type), ("g", _gType), ("m", _mType), ("h", _hType), ("E", _eType), ("k", _kType), ("r", _rType), ("c", _cType) };
            foreach (var (name, _) in names) T.Name(name);
            T.Name("u");
            T.Name("U");
            T.Name("l");
            ExportFile file = T.Load();
            var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = valueKernel };
            var none = Array.Empty<NameId>();
            foreach (var (name, type) in names)
                tc.AddDeclaration(ConstantKind.Axiom, file.Names.FromParts(name), none, Nth(type), null);
            tc.AddDeclaration(ConstantKind.Axiom, file.Names.FromParts("u"), [file.Names.FromParts("l")], Nth(_uType), null);
            for (int round = 0; round < 2; round++)
            {
                int i = 0;
                foreach (var (type, value, good, what) in _cases)
                {
                    NameId name = file.Names.FromParts($"d{round}_{i++}");
                    Exception? thrown = Record.Exception(() =>
                        tc.AddDeclaration(ConstantKind.Definition, name, none, Nth(type), Nth(value)));
                    Assert.True(good ? thrown is null : thrown is TypeCheckException, $"{what}, good={good}: {thrown}");
                }
            }
        }
    }

    // g a b c a b with the three names permuted or merged in every way.
    [Fact]
    public void Only_the_same_assignment_of_three_captures_is_shared()
    {
        var w = new World();
        int Term(int a, int b, int c) => w.T.App(w.G, w.T.Var(a), w.T.Var(b), w.T.Var(c), w.T.Var(a), w.T.Var(b));
        int first = Term(2, 1, 0);
        for (int code = 0; code < 27; code++)
        {
            int a = code / 9, b = code / 3 % 3, c = code % 3;
            w.Case(3, w.Same(first, Term(a, b, c)), (a, b, c) == (2, 1, 0), $"g {a} {b} {c}");
        }
        w.Run(UseValueChecker);
    }

    // The copy lies under two more binders, between or behind the captures,
    // so its variables are renamed with gaps instead of by one shift.
    [Fact]
    public void Renamed_captures_are_equal_only_in_their_order()
    {
        var w = new World();
        Terms t = w.T;
        int Term(int a, int b, int c) => t.App(w.H, t.Lam("q", w.B, t.App(w.G, t.Var(a + 1), t.Var(0), t.Var(b + 1), t.Var(c + 1), t.Var(0))));
        // x y z are 4 2 0 beside unused binders, and 5 3 1 under one more.
        int spread = Term(4, 2, 0);
        int[] pool = [1, 2, 3, 4, 5];
        foreach (int a in pool)
            foreach (int b in pool)
                foreach (int c in pool)
                    if (a != b && b != c && a != c)
                        w.Case(5, t.App(w.G, spread, spread, spread, spread,
                            t.App(w.H, t.Lam("k", w.B, w.Same(Term(5, 3, 1), Term(a, b, c))))),
                            (a, b, c) == (5, 3, 1), $"h {a} {b} {c}");
        w.Run(UseValueChecker);
    }

    // The function of the redex is applied to renamed values: the shapes of
    // both sides agree and only the captured values decide.
    [Fact]
    public void Equal_shapes_with_other_values_stay_apart()
    {
        var w = new World();
        Terms t = w.T;
        int inner = t.App(w.G, t.Var(2), t.Var(1), t.Var(0), t.Var(2), t.Var(1));
        int fn = t.Lams(3, w.B, t.App(w.G, inner, inner, inner, inner, inner));
        for (int code = 0; code < 27; code++)
        {
            int a = code / 9, b = code / 3 % 3, c = code % 3;
            w.Case(3, w.Same(t.App(fn, t.Var(2), t.Var(1), t.Var(0)), t.App(fn, t.Var(a), t.Var(b), t.Var(c))),
                (a, b, c) == (2, 1, 0), $"redex {a} {b} {c}");
        }
        w.Run(UseValueChecker);
    }

    // The bound variable of a nested binder has its own bit in the relation.
    // Exchange it with a captured one at every place.
    [Fact]
    public void A_bound_variable_is_not_a_capture()
    {
        var w = new World();
        Terms t = w.T;
        int Term(int[] v) => t.App(w.H, t.Lam("q", w.B, t.App(w.G, t.Var(v[0]), t.Var(v[1]), t.Var(v[2]), t.Var(v[3]), t.Var(3))));
        int[] own = [0, 1, 2, 0];
        int first = Term(own);
        for (int code = 0; code < 256; code++)
        {
            int[] v = [code & 3, code >> 2 & 3, code >> 4 & 3, code >> 6];
            bool good = v.AsSpan().SequenceEqual(own);
            if (good || code % 5 == 0) w.Case(3, w.Same(first, Term(v)), good, string.Join(' ', v));
        }
        w.Run(UseValueChecker);
    }

    // A nested binder over a body that reads its bound variable or not, with
    // the same captures otherwise, and domains that hold the captures.
    [Fact]
    public void Nested_binders_keep_domain_and_body_apart()
    {
        var w = new World();
        Terms t = w.T;
        int Two(int a, int b, int c, int d) => t.App(w.H, t.Lam("p", w.B, t.App(w.H, t.Lam("q", w.B,
            t.App(w.G, t.Var(a), t.Var(b), t.Var(c), t.Var(d), t.Var(4))))));
        int first = Two(0, 1, 2, 3);
        w.Case(3, w.Same(first, Two(0, 1, 2, 3)), true, "same");
        w.Case(3, w.Same(first, Two(1, 0, 2, 3)), false, "bound variables exchanged");
        w.Case(3, w.Same(first, Two(0, 1, 3, 2)), false, "captures exchanged");
        w.Case(3, w.Same(first, Two(0, 2, 1, 3)), false, "bound and captured exchanged");
        w.Case(3, w.Same(first, Two(0, 0, 2, 3)), false, "one bound variable twice");
        w.Case(3, w.Same(Two(0, 0, 2, 3), Two(1, 1, 2, 3)), false, "the other bound variable");
        w.Run(UseValueChecker);
    }

    // Captures past index 10 leave the inline mask, past 30 the short mask,
    // and past 63 every exact mask.
    [Theory]
    [InlineData(12)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(63)]
    [InlineData(64)]
    [InlineData(65)]
    [InlineData(70)]
    public void Wide_captures_are_told_apart(int binders)
    {
        var w = new World();
        Terms t = w.T;
        int top = binders - 1;
        int Term(int a, int b, int c, int lift) => t.App(w.H, t.Lam("q", w.B,
            t.App(w.G, t.Var(a + lift + 1), t.Var(b + lift + 1), t.Var(c + lift + 1), t.Var(0), t.Var(a + lift + 1))));
        int Under(int body) => t.App(w.H, t.Lam("k", w.B, body));
        w.Case(binders, Under(w.Same(Term(top, 1, 0, 1), Term(top, 1, 0, 1))), true, "same");
        w.Case(binders, w.Same(Term(top, 1, 0, 0), Term(top - 1, 1, 0, 0)), false, "outermost");
        w.Case(binders, w.Same(Term(top, 1, 0, 0), Term(top, 2, 0, 0)), false, "middle");
        w.Case(binders, w.Same(Term(top, 1, 0, 0), Term(1, top, 0, 0)), false, "exchanged");
        int all = t.Var(0), other = t.Var(0);
        for (int i = 1; i < binders; i++)
        {
            all = t.App(w.G, all, t.Var(i), t.Var(i), t.Var(i), t.Var(i));
            int j = i == 1 ? 2 : i == 2 ? 1 : i;
            other = t.App(w.G, other, t.Var(j), t.Var(j), t.Var(j), t.Var(j));
        }
        w.Case(binders, w.Same(all, all), true, "all");
        w.Case(binders, w.Same(all, other), false, "all, two exchanged");
        w.Run(UseValueChecker);
    }

    // The domain and the body of a binder read overlapping captures. All four
    // captures, the domain and the class of the body agree on both sides, and
    // only the place of the overlap differs.
    [Fact]
    public void A_domain_and_a_body_share_captures_in_one_place()
    {
        var w = new World();
        Terms t = w.T;
        int Term(int a, int b, int x, int y, int z) => t.App(w.K, t.Var(a), t.Var(b),
            t.Lam("q", w.Edge(a, b), t.App(w.G, t.Var(x + 1), t.Var(y + 1), t.Var(z + 1), t.Var(x + 1), t.Var(y + 1))));
        int first = Term(0, 1, 1, 2, 3);
        w.Case(4, w.Same(first, Term(0, 1, 1, 2, 3)), true, "same");
        w.Case(4, w.Same(first, Term(0, 1, 0, 2, 3)), false, "the other end");
        w.Case(4, w.Same(Term(0, 1, 0, 2, 3), first), false, "the other end first");
        w.Case(4, w.Same(first, Term(0, 1, 2, 1, 3)), false, "body exchanged");
        w.Case(4, w.Same(first, Term(0, 1, 0, 1, 3)), false, "fewer captures");
        w.Case(4, w.Same(first, Term(0, 1, 1, 2, 2)), false, "one capture twice");
        w.Run(UseValueChecker);
    }

    // As above, but the body reaches past the exact masks and is the very same
    // subterm on both sides. Only the domain moves against it, and the two
    // functions receive the same four values for their four captures.
    [Theory]
    [InlineData(60)]
    [InlineData(64)]
    [InlineData(65)]
    public void A_domain_that_moves_against_a_wide_body_is_told_apart(int binders)
    {
        var w = new World();
        Terms t = w.T;
        int top = binders - 1;
        int body = t.App(w.G, t.Var(2), t.Var(4), t.Var(top + 1), t.Var(2), t.Var(4));
        // The captures are a b 3 top. The body reads 1 3 top.
        int Fn(int a, int b) => t.Lams(binders, w.B, t.App(w.K, t.Var(a), t.Var(b), t.Lam("q", w.Edge(a, b), body)));
        int Apply(int fn, int[] at, int[] values)
        {
            var args = new int[binders];
            Array.Fill(args, t.Var(4));
            for (int i = 0; i < at.Length; i++) args[binders - 1 - at[i]] = t.Var(values[i]);
            return t.App(fn, args);
        }
        int low = Apply(Fn(0, 1), [0, 1, 3, top], [0, 1, 2, 3]);
        int high = Apply(Fn(1, 2), [1, 2, 3, top], [0, 1, 2, 3]);
        // Moved by one value, the function on the other pair has the same body.
        int moved = Apply(Fn(1, 2), [1, 2, 3, top], [1, 1, 2, 3]);
        int merged = Apply(Fn(0, 1), [0, 1, 3, top], [1, 1, 2, 3]);
        w.Case(5, w.Same(low, low), true, "same");
        w.Case(5, w.Same(low, high), false, "domain below the body");
        w.Case(5, w.Same(high, low), false, "domain below the body, other side first");
        w.Case(5, w.Same(moved, merged), true, "one value for both ends");
        w.Run(UseValueChecker);
    }

    // A function copied to other indices is one value with the first copy. Apply
    // each copy, so its body reads every capture through the shared value.
    [Theory]
    [InlineData(6, 1)]
    [InlineData(20, 1)]
    [InlineData(36, 1)]
    [InlineData(20, 9)]
    public void A_copied_function_reads_its_own_captures_when_applied(int binders, int step)
    {
        var w = new World();
        Terms t = w.T;
        int arrow = t.Pi("x", w.B, w.B);
        int At(int i) => i == 5 ? binders - 1 : i * step % binders;
        int Fn(int a, int b, int c) => t.Lam("q", w.B,
            t.App(w.G, t.Var(a + 1), t.Var(0), t.Var(b + 1), t.Var(c + 1), t.Var(0)));
        int Apply(int fn, int y) => t.App(t.Lam("f", arrow, t.App(t.Var(0), t.Var(y + 1))), fn);
        for (int code = 0; code < 216; code++)
        {
            int a = At(code / 36), b = At(code / 6 % 6), c = At(code % 6), y = At(code % 5), other = At((code + 1) % 6);
            int applied = Apply(Fn(a, b, c), y);
            w.Case(binders, w.Same(applied, t.App(w.G, t.Var(a), t.Var(y), t.Var(b), t.Var(c), t.Var(y))), true, $"{a} {b} {c} at {y}");
            w.Case(binders, w.Same(applied, t.App(w.G, t.Var(a), t.Var(y), t.Var(b), t.Var(other), t.Var(y))), false, $"{a} {b} not {other} at {y}");
            if (a != b) w.Case(binders, w.Same(applied, t.App(w.G, t.Var(b), t.Var(y), t.Var(a), t.Var(c), t.Var(y))), false, $"{b} {a} {c} at {y}");
        }
        w.Run(UseValueChecker);
    }

    // The union of a domain and a body whose own support is too wide to know.
    [Theory]
    [InlineData(64)]
    [InlineData(65)]
    public void A_body_past_the_exact_masks_is_told_apart(int binders)
    {
        var w = new World();
        Terms t = w.T;
        int top = binders;
        // The bound variable is unused and the domain reads other captures.
        int Term(int domain, int b) => t.App(w.H, t.App(t.Lam("p", w.B, t.Lam("q", w.B,
            t.App(w.G, t.Var(top + 1), t.Var(b + 2), t.Var(0), t.Var(1), t.Var(b + 2)))), t.Var(domain)));
        w.Case(binders, w.Same(Term(2, 1), Term(2, 1)), true, "same");
        w.Case(binders, w.Same(Term(2, 1), Term(1, 1)), false, "argument");
        w.Case(binders, w.Same(Term(2, 1), Term(2, 3)), false, "body");
        w.Case(binders, w.Same(Term(3, 2), Term(1, 2)), false, "either side of the body");
        w.Run(UseValueChecker);
    }

    // The function prefix, the captures and the last argument's class all agree.
    // Only the relation of one child to its parent differs, first that of the
    // argument, then that of the function, then that of a nested domain or body.
    [Fact]
    public void One_relation_alone_tells_two_terms_apart()
    {
        var w = new World();
        Terms t = w.T;
        int V(int i) => t.Var(i);
        int abc = t.App(w.G, V(2), V(1), V(0));
        w.Case(3, w.Same(t.App(abc, V(2), V(0)), t.App(abc, V(1), V(0))), false, "argument");
        w.Case(3, w.Same(t.App(abc, V(2), V(0)), t.App(abc, V(2), V(1))), false, "last argument");
        int Pair(int a, int b) => t.App(w.G, V(a), V(b));
        int all = t.App(w.G, V(2), V(1), V(0), V(2), V(1));
        int Fn(int a, int b) => t.App(Pair(a, b), all, all, all);
        w.Case(3, w.Same(Fn(2, 1), Fn(2, 0)), false, "function");
        w.Case(3, w.Same(Fn(2, 1), Fn(1, 0)), false, "function, both");
        int Body(int a, int bound) => t.App(w.G, t.App(w.H, t.Lam("q", w.B, t.App(w.G, V(a), V(bound), V(a), V(bound), V(a)))), V(2), V(1), V(0), V(0));
        w.Case(3, w.Same(Body(3, 0), Body(2, 0)), false, "body capture");
        w.Case(3, w.Same(Body(3, 0), Body(0, 3)), false, "body, bound and capture");
        w.Case(3, w.Same(Body(3, 0), Body(3, 1)), false, "body, bound or capture");
        w.Case(3, w.Same(Body(3, 0), Body(3, 0)), true, "same");
        w.Run(UseValueChecker);
    }

    // Both sides hold the very same open subterm, but one lies a binder deeper,
    // so the subterm reads another variable there. Its id alone proves nothing.
    [Fact]
    public void One_shared_open_subterm_reads_other_captures_at_another_depth()
    {
        var w = new World();
        Terms t = w.T;
        int Leaf(int i) => t.App(w.G, t.Var(i), t.Var(i), t.Var(i), t.Var(i), t.Var(i));
        int Term(int leaf, int lift) => t.App(w.G, Leaf(leaf), t.Var(lift), t.Var(1 + lift), t.Var(2 + lift), t.Var(3 + lift));
        int Beside(int first, int second) => t.App(w.G, first, first, first, first, t.App(w.H, t.Lam("k", w.B, second)));
        for (int leaf = 1; leaf < 5; leaf++)
            w.Case(4, Beside(Term(1, 0), w.Same(Term(2, 1), Term(leaf, 1))), leaf == 2, $"leaf {leaf}");
        w.Run(UseValueChecker);
    }

    // A spine is described in runs of sixteen arguments. Exchange two of them
    // at every place, so the difference falls into each run and its border.
    [Fact]
    public void Long_spines_are_told_apart_at_every_argument()
    {
        var w = new World();
        Terms t = w.T;
        int Term(int swap)
        {
            var args = new int[40];
            for (int i = 0; i < args.Length; i++) args[i] = t.Var(i % 4);
            if (swap >= 0) (args[swap], args[swap + 1]) = (args[swap + 1], args[swap]);
            return t.App(w.M, args);
        }
        w.Case(4, w.Same(Term(-1), Term(-1)), true, "same");
        for (int i = 0; i < 39; i++) w.Case(4, w.Same(Term(-1), Term(i)), false, $"argument {i}");
        w.Run(UseValueChecker);
    }

    // A nested binder lifts index 63 past the mask, where a shift by 64 would
    // wrap around to the bound variable.
    [Theory]
    [InlineData(62)]
    [InlineData(63)]
    [InlineData(64)]
    public void The_outermost_index_does_not_wrap_under_a_binder(int binders)
    {
        var w = new World();
        Terms t = w.T;
        int Term(int v) => t.App(w.G, t.App(w.H, t.Lam("q", w.B, t.App(w.G, t.Var(v), t.Var(1), t.Var(0), t.Var(2), t.Var(1)))),
            t.Var(binders - 1), t.Var(0), t.Var(1), t.Var(binders - 1));
        w.Case(binders, w.Same(Term(binders), Term(binders)), true, "same");
        w.Case(binders, w.Same(Term(binders), Term(0)), false, "bound");
        w.Case(binders, w.Same(Term(0), Term(binders)), false, "outermost");
        w.Case(binders, w.Same(Term(binders), Term(1)), false, "innermost");
        w.Run(UseValueChecker);
    }

    // The substitution is part of the key: one body at two level arguments.
    [Fact]
    public void Level_substitutions_stay_apart()
    {
        var w = new World();
        Terms t = w.T;
        int one = t.Const("u", "1"), two = t.Const("u", "2");
        int Term(int u, int a, int b, int c) => t.App(w.G, t.App(u, t.Var(a), t.Var(b), t.Var(c)), t.Var(a), t.Var(b), t.Var(c), t.Var(a));
        w.Case(3, w.Same(Term(one, 2, 1, 0), Term(one, 2, 1, 0)), true, "same level");
        w.Case(3, w.Same(Term(one, 2, 1, 0), Term(two, 2, 1, 0)), false, "other level");
        w.Case(3, w.Same(Term(one, 2, 1, 0), Term(one, 1, 2, 0)), false, "other order");
        w.Run(UseValueChecker);
    }
}

public sealed class Round30CapturedClosureTests(ValueKernelClassGuard guard) : Round30CapturedClosureTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class Round30CapturedClosureTests_TermKernel(ValueKernelClassGuard guard) : Round30CapturedClosureTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

public sealed class Round30CapturedClosureStoreTests
{
    // One dense frame beside the store's own environments, rewritten for each
    // request, so that a key can hold any words.
    private const int Frame = 1_000;

    private static int Demand(ValueStore store, uint expr, bool create, params uint[] values)
    {
        int start = store.EnvPool.Length - values.Length;
        values.CopyTo(store.EnvPool, start);
        store.Envs[Frame] = new EnvNode { Meta = EnvNode.FrameBit, A = (uint)start, B = (uint)values.Length };
        return store.FindOrAddCaptured(expr, Frame, (1UL << values.Length) - 1, create);
    }

    private static uint Hash(uint expr, ReadOnlySpan<uint> values)
    {
        uint hash = unchecked(expr * 0x9E3779B1u);
        foreach (uint value in values) hash = System.Numerics.BitOperations.Crc32C(hash, value);
        return hash;
    }

    // One step of the checksum reads state xor word, so the last word can
    // bring any key to the hash of any other.
    private static uint[] Collide(uint expr, uint[] start, uint[] like, uint likeExpr)
        => [.. start, start.Length == like.Length - 1
            ? like[^1] ^ Hash(likeExpr, like.AsSpan(0, like.Length - 1)) ^ Hash(expr, start)
            : throw new ArgumentException("length")];

    [Fact]
    public void A_full_hash_collision_compares_every_part_of_the_key()
    {
        uint[] first = [10, 11, 12];
        (uint Expr, uint[] Values)[] keys =
        [
            (7, first),
            (7, Collide(7, [10, 13], first, 7)),
            (7, Collide(7, [14, 11], first, 7)),
            (7, Collide(7, [11, 10], first, 7)),
            (8, Collide(8, [10, 11], first, 7)),
        ];
        // The first word alone can absorb the difference of the two terms, so
        // the other words of the key are equal.
        uint shifted = first[0] ^ Hash(7, []) ^ Hash(9, []);
        keys = [.. keys, (9, [shifted, 11, 12])];
        var store = new ValueStore();
        var ids = new List<int>();
        foreach (var (expr, values) in keys)
        {
            Assert.Equal(Hash(7, first), Hash(expr, values));
            Assert.Equal(0, Demand(store, expr, false, values));
            int id = Demand(store, expr, true, values);
            Assert.DoesNotContain(id, ids);
            ids.Add(id);
        }
        for (int i = 0; i < keys.Length; i++)
        {
            Assert.Equal(ids[i], Demand(store, keys[i].Expr, false, keys[i].Values));
            Assert.Equal(ids[i], Demand(store, keys[i].Expr, true, keys[i].Values));
        }
    }

    // Equal values under two terms never have one full hash, but the index
    // uses only a part of it. Many terms share each slot here.
    [Fact]
    public void Terms_with_equal_values_stay_apart_in_one_slot()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        const uint N = 60_000;
        for (uint expr = 1; expr <= N; expr++) Assert.Equal((int)expr * Closures.Step, Demand(store, expr, true, 10, 11, 12));
        for (uint expr = 1; expr <= N; expr++) Assert.Equal((int)expr * Closures.Step, Demand(store, expr, false, 10, 11, 12));
        Assert.Equal(0, Demand(store, N + 1, false, 10, 11, 12));
    }

    // Growth moves the pool, the nodes and the index. The other key forms
    // share the index, and a reset forgets all of them.
    [Fact]
    public void Growth_keeps_the_keys_and_a_reset_forgets_them()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        for (int round = 0; round < 3; round++)
        {
            const int N = 40_000;
            int recent = 0;
            var ids = new int[N];
            var plain = new int[N];
            for (int i = 0; i < N; i++)
            {
                uint v = (uint)i;
                Assert.Equal(0, Demand(store, 5, false, v, 1, v + 1));
                ids[i] = Demand(store, 5, true, v, 1, v + 1);
                plain[i] = store.FindOrAddClosure(Nth(5), v + 1, 0, ref recent);
                Assert.Equal((2 * i + 1) * Closures.Step, ids[i]);
                Assert.Equal((2 * i + 2) * Closures.Step, plain[i]);
            }
            for (int i = 0; i < N; i++)
            {
                uint v = (uint)i;
                Assert.Equal(ids[i], Demand(store, 5, true, v, 1, v + 1));
                Assert.Equal(plain[i], store.FindOrAddClosure(Nth(5), v + 1, 0, ref recent));
                Assert.Equal(0, Demand(store, 5, false, v, 2, v + 1));
            }
            // Retain the storage once and release it once.
            store.ResetSession(round == 0 ? int.MaxValue / 8 : 1_024);
        }
    }

    // A staged key that was never admitted leaves no trace.
    [Fact]
    public void A_refused_candidate_does_not_disturb_published_keys()
    {
        var store = new ValueStore();
        int first = Demand(store, 5, true, 10, 11, 12);
        Assert.Equal(0, Demand(store, 5, false, 20, 21, 22));
        Assert.Equal(first, Demand(store, 5, false, 10, 11, 12));
        int second = Demand(store, 5, true, 30, 31, 32);
        Assert.NotEqual(first, second);
        Assert.Equal(first, Demand(store, 5, true, 10, 11, 12));
        Assert.Equal(0, Demand(store, 5, false, 20, 21, 22));
    }

    // Pushes over a dense, a sparse and no frame, against one lookup for each.
    [Fact]
    public void Every_environment_form_reads_the_same_values_as_single_lookups()
    {
        var random = new Random(30);
        var store = new ValueStore();
        int start = store.EnvPool.Length - 200;
        for (int i = 0; i < 200; i++) store.EnvPool[start + i] = (uint)random.Next(1 << 20);
        // Ten dense values, and sparse pairs at 0 3 4 9 28 and 40.
        store.Envs[Frame] = new EnvNode { Meta = EnvNode.FrameBit, A = (uint)start, B = 10 };
        uint[] at = [0, 3, 4, 9, 28, 40];
        for (int i = 0; i < at.Length; i++) store.EnvPool[start + 100 + 2 * i] = at[i];
        store.Envs[Frame + EnvNodes.Step] = new EnvNode
        {
            Meta = EnvNode.FrameBit | EnvNode.SparseBit | (((1u << 0) | (1u << 3) | (1u << 4) | (1u << 9) | (1u << 28)) << EnvNode.SparseShift),
            A = (uint)start + 100, B = (uint)at.Length,
        };
        int next = Frame + 2 * EnvNodes.Step;
        foreach (uint bottom in new uint[] { ValueStore.EmptyEnv, Frame, Frame + EnvNodes.Step })
        {
            uint env = bottom;
            for (int depth = 0; depth < 70; depth++)
            {
                for (int trial = 0; trial < 60; trial++)
                {
                    ulong support = 0;
                    for (int n = random.Next(1, 6); n > 0; n--) support |= 1UL << random.Next(Math.Min(64, depth + 12));
                    if (trial == 0 && bottom == Frame + EnvNodes.Step) support = 1UL << (depth + 40 & 63);
                    var values = new List<uint>();
                    bool complete = true;
                    for (int i = 0; i < 64; i++)
                        if ((support >> i & 1) != 0)
                        {
                            complete &= store.TryEnvLookup(env, (uint)i, out uint value);
                            values.Add(value);
                        }
                    int id = store.FindOrAddCaptured(77, env, support, create: true);
                    Assert.Equal(complete, id > 0);
                    if (complete) Assert.Equal(id, store.FindOrAddCaptured(77, Pushed(store, values), (1UL << values.Count) - 1, create: false));
                }
                store.Envs[next] = new EnvNode { A = env, B = (uint)random.Next(1 << 20) };
                env = (uint)next;
                next += EnvNodes.Step;
            }
        }
    }

    private static uint Pushed(ValueStore store, List<uint> values)
    {
        int start = store.EnvPool.Length - values.Count;
        values.CopyTo(store.EnvPool, start);
        store.Envs[Frame - EnvNodes.Step] = new EnvNode { Meta = EnvNode.FrameBit, A = (uint)start, B = (uint)values.Count };
        return Frame - EnvNodes.Step;
    }

    private const System.Reflection.BindingFlags Hidden = System.Reflection.BindingFlags.Instance
        | System.Reflection.BindingFlags.Static | System.Reflection.BindingFlags.NonPublic;

    private static System.Reflection.FieldInfo Field(string name)
        => typeof(ValueChecker).GetField(name, Hidden) ?? throw new MissingFieldException(name);

    private static object? Call(ValueChecker checker, string name, params object[] args)
        => (typeof(ValueChecker).GetMethod(name, Hidden) ?? throw new MissingMethodException(name)).Invoke(checker, args);

    private static ReadOnlySpan<uint> Raw(ValueChecker checker, string field)
    {
        var array = (Array)Field(field).GetValue(checker)!;
        ref byte first = ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(array);
        return System.Runtime.InteropServices.MemoryMarshal.CreateReadOnlySpan(
            ref System.Runtime.CompilerServices.Unsafe.As<byte, uint>(ref first), array.Length * 4);
    }

    // Functions of one shape are one value only if they capture the same
    // values in the same order. The shared value holds each of them where its
    // own term reads it, in dense, sparse and single-value frames.
    [Fact]
    public void Copied_functions_are_one_value_only_over_the_same_captures()
    {
        const int Depth = 45;
        var random = new Random(30);
        var t = new Round30CapturedClosureTestsBase.Terms();
        int b = t.Const("B"), g = t.Const("g");
        var functions = new List<(int Id, int[] At)>();
        for (int i = 0; i < 400; i++)
        {
            int[] at = new int[random.Next(1, 7)];
            int width = i % 3 == 0 ? 8 : i % 3 == 1 ? 31 : Depth;
            for (int k = 0; k < at.Length; k++) at[k] = random.Next(width);
            Array.Sort(at);
            var args = new List<int>();
            foreach (int k in at) args.Add(t.Var(k + 1));
            functions.Add((t.Lam("q", b, t.App(g, [.. args, t.Var(0)])), at));
        }

        ExportFile file = t.Load();
        var store = new ValueStore();
        var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true };
        ValueChecker checker = new(tc, new Env(), file.Exprs, new LevelArena(), reuseStore: store);
        store = checker; // It has taken over what the store held.
        Call(checker, "SyncShapeLoaded");
        var known = new Dictionary<uint, string>();
        int copies = 0;
        for (int round = 0; round < 40; round++)
            foreach (var (id, at) in functions)
            {
                // Few values, so that the captures of two functions often agree.
                uint env = ValueStore.EmptyEnv;
                var slots = new uint[Depth];
                for (int k = Depth - 1; k >= 0; k--)
                {
                    slots[k] = store.MkMVar((uint)random.Next(1, 4));
                    env = store.EnvPush(env, slots[k]);
                }
                var fn = Nth(id);
                uint value = store.MkLam(fn, (uint)Call(checker, "TrimEnv", env, fn)!, ValueStore.EmptySub, false);

                ValNode node = store.Nodes[value];
                Assert.Equal(ValKind.Lam, node.Kind);
                uint named = Place(node.A);
                int[] own = functions.Find(f => f.Id == (int)named).At;
                Assert.Equal(at.Length, own.Length);
                var key = new StringBuilder();
                for (int k = 0; k < at.Length; k++)
                {
                    Assert.True(store.TryEnvLookup(node.B, (uint)own[k], out uint held));
                    Assert.Equal(slots[at[k]], held);
                    // Equal neighbours name one variable, which is part of the shape.
                    key.Append(k > 0 && at[k] == at[k - 1] ? '=' : ',').Append(held);
                }
                if (named != (uint)id) copies++;
                // Sharing may be missed, but one value never stands for two keys.
                if (known.TryGetValue(value, out string? first)) Assert.Equal(first, key.ToString());
                else known.Add(value, key.ToString());
            }
        Assert.True(copies > 1_000, $"{copies} copies");
    }

    // The words of the last description reach the limit of their pool, so the
    // tables start over inside it and are filled again by the same call. The
    // next loaded array must still find both of them empty.
    [Theory]
    [InlineData(1)]
    [InlineData(6)]
    [InlineData(10)]
    public void A_pool_that_starts_over_inside_a_description_keeps_nothing_for_the_next_file(int room)
    {
        static (ExportFile File, uint Warm, uint Outer) Export(string head)
        {
            var t = new Round30CapturedClosureTestsBase.Terms();
            int g = t.Const(head);
            int warm = t.App(g, t.Var(2), t.Var(2), t.Var(1), t.Var(0));
            int inner = t.App(g, t.Var(2), t.Var(1), t.Var(0));
            int middle = t.App(g, inner, t.Var(3), t.Var(1));
            int outer = t.App(g, middle, t.Var(4), inner);
            return (t.Load(), (uint)warm, (uint)outer);
        }

        var (file, warm, outer) = Export("g");
        var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true };
        ValueChecker checker = new(tc, new Env(), file.Exprs, new LevelArena());
        uint Describe(uint expr) => Place(((ExprId)Call(checker, "ShapeOfFirst", Nth(expr), file.Exprs[Nth(expr)])!).Value);
        Call(checker, "SyncShapeLoaded");
        Assert.Equal(warm, Describe(warm));

        // Leave less room than one row before each of the three shapes in turn.
        int limit = (int)Field("ShapeWords").GetRawConstantValue()!;
        int row = (int)Field("ShapeRow").GetRawConstantValue()!;
        Field("_shapeWords").SetValue(checker, new ulong[limit]);
        Field("_shapeWordCount").SetValue(checker, limit - row + 1 - (10 - room));
        uint epoch = (uint)Field("_shapeEpoch").GetValue(checker)!;
        Assert.Equal(outer, Describe(outer));
        Assert.Equal(epoch + 1, (uint)Field("_shapeEpoch").GetValue(checker)!);
        Assert.InRange((int)Field("_shapeWordCount").GetValue(checker)!, 1, 3 * row);
        Assert.True(Raw(checker, "_shapeMemo").ContainsAnyExcept(0u));

        ExportFile next = Export("k").File;
        checker.RebindForNextRound(tc, next.Exprs, new LevelArena());
        Call(checker, "SyncShapeLoaded");
        Assert.Same(next.Exprs.LoadedNodes, Field("_shapeLoaded").GetValue(checker));
        Assert.False(Raw(checker, "_shapeMemo").ContainsAnyExcept(0u));
        Assert.Equal(0, (int)Field("_shapeWordCount").GetValue(checker)!);
        uint now = (uint)Field("_shapeEpoch").GetValue(checker)!;
        ReadOnlySpan<uint> table = Raw(checker, "_shapeTable");
        for (int i = 1; i < table.Length; i += 4) Assert.NotEqual(now, table[i]);
    }

    [Fact]
    public void Portable_ranks_match_a_direct_count()
    {
        var random = new Random(30);
        for (int i = 0; i < 20_000; i++)
        {
            ulong support = 0;
            for (int n = random.Next(32); n > 0; n--) support |= 1UL << random.Next(64);
            ulong subset = support & (ulong)random.NextInt64(long.MinValue, long.MaxValue);
            uint expected = 0;
            int rank = 0;
            for (int bit = 0; bit < 64; bit++)
            {
                if ((support >> bit & 1) == 0) continue;
                if ((subset >> bit & 1) != 0) expected |= 1u << rank;
                rank++;
            }
            Assert.Equal(expected, ValueChecker.RanksPortable(subset, support));
            if (System.Runtime.Intrinsics.X86.Bmi2.X64.IsSupported)
                Assert.Equal(expected, (uint)System.Runtime.Intrinsics.X86.Bmi2.X64.ParallelBitExtract(subset, support));
        }
    }
}
