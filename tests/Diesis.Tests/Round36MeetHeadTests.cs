// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A call whose definition is written with the constant at the head of the other side is unfolded
/// once before that side is followed through its record, as <c>GE.ge a b</c> against <c>LE.le b a</c>.
/// The order must not change an answer, and an equality only the record shows must still be found.
/// </summary>
public sealed class Round36MeetHeadTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    // L = { le : T -> T -> T }. Every call below reduces to k x p q for some atoms x, p, q.
    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena A { get; }
        internal TypeChecker Tc { get; }
        internal ExprId T { get; }

        internal World()
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = N("u"), UseValueChecker = true };
            ExprId type = A.Sort(Levels.Literal(1));
            Axiom("T", type);
            T = C("T");
            ExprId two = Pi(T, Pi(T, T)), l = C("L");
            for (int i = 0; i < 3; i++) Axiom("a" + i, T);
            Axiom("k", Pi(T, two));
            Tc.AddInductive(new InductiveDecl(N("L"), [], type, 0, 0,
                [new ConstructorDecl(N("mkL"), Pi(two, l))]), N("recL"));
            Axiom("stuck", Pi(T, l));
            Define("le", Pi(l, two), Lam(l, A.Proj(N("L"), 0, V(0))));
            Define("plain", Pi(T, l), Lam(T, App(C("mkL"), Lam(T, Lam(T, App(C("k"), V(2), V(1), V(0)))))));
            Define("swapped", Pi(T, l), Lam(T, App(C("mkL"), Lam(T, Lam(T, App(C("k"), V(2), V(0), V(1)))))));
            ExprId three = Pi(l, two);
            Define("ge", three, Lam(l, Lam(T, Lam(T, App(C("le"), V(2), V(0), V(1))))));
            Define("keep", three, Lam(l, Lam(T, Lam(T, App(C("le"), V(2), V(1), V(0))))));
            Define("short", three, Lam(l, Lam(T, App(C("le"), V(1), V(0)))));
            Define("bare", three, C("le"));
            Define("far", three, Lam(l, Lam(T, Lam(T, App(C("ge"), V(2), V(1), V(0))))));
            // f stands for itself, g is a definition of its own. No record is involved.
            Axiom("f", Pi(T, two));
            Define("g", Pi(T, two), Lam(T, Lam(T, Lam(T, App(C("k"), V(2), V(1), V(0))))));
            foreach (string head in new[] { "f", "g" })
            {
                Define(head + "Turned", Pi(T, two), Lam(T, Lam(T, Lam(T, App(C(head), V(2), V(0), V(1))))));
                Define(head + "Kept", Pi(T, two), Lam(T, Lam(T, App(C(head), V(1), V(0)))));
                Define(head + "Fixed", two, Lam(T, Lam(T, App(C(head), Atom(0), V(1), V(0)))));
            }
            Define("same", three, Lam(l, Lam(T, Lam(T, App(C("le"), V(2), V(1), V(1))))));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        internal ExprId V(uint i) => A.BVar(i);
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId App(ExprId f, params ExprId[] args) => args.Aggregate(f, (g, x) => A.App(g, x));
        internal ExprId Atom(int i) => C("a" + i);
        internal ExprId Call(string f, string record, int x, params int[] args)
            => App(App(C(f), App(C(record), Atom(x))), args.Select(Atom).ToArray());
        internal void Axiom(string name, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
        internal void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        // Whether the search for the end of a chain was started from this record.
        internal bool Followed(string record, int x)
        {
            // A comparison asked for directly has a checker of its own.
            var c = (ValueChecker)typeof(TypeChecker).GetField("_directChecker", Hidden)!.GetValue(Tc)!;
            object? Get(string name) => typeof(ValueChecker).GetField(name, Hidden)!.GetValue(c);
            uint value = (uint)typeof(ValueChecker).GetMethod("Eval", Hidden)!
                .Invoke(c, [App(C(record), Atom(x)), ValueStore.EmptyEnv, ValueStore.EmptySub])!;
            uint generation = (uint)Get("_generation")!;
            foreach (object slot in (Array)Get("_chainEnds")!)
            {
                uint Part(string field) => (uint)slot.GetType().GetField(field, Hidden)!.GetValue(slot)!;
                if (Part("Generation") == generation && Part("Source") == value) return true;
            }
            return false;
        }
    }

    // What the call is by its rules, worked out without the kernel.
    private static (string Head, int X, int P, int Q) Normal(string f, string record, int x, int a, int b)
    {
        (int p, int q) = f switch { "ge" or "far" => (b, a), "same" => (a, a), _ => (a, b) };
        return record == "swapped" ? ("k", x, q, p) : (record == "plain" ? "k" : "stuck", x, p, q);
    }

    private static readonly string[] Functions = ["le", "ge", "keep", "short", "bare", "far", "same"];
    private static readonly string[] Records = ["plain", "swapped", "stuck"];

    [Theory]
    [InlineData("ge")]
    [InlineData("keep")]
    [InlineData("short")]
    [InlineData("bare")]
    [InlineData("far")]
    [InlineData("same")]
    public void Every_pair_is_equal_exactly_when_its_normal_forms_are(string f)
    {
        var w = new World();
        int equal = 0, different = 0;
        foreach (string r in Records)
            foreach (string s in Records)
                for (int code = 0; code < 64; code++)
                {
                    int x = code & 1, y = code >> 1 & 1, a = code >> 2 & 1, b = code >> 3 & 1, c = code >> 4 & 1, d = code >> 5;
                    bool want = Normal(f, r, x, a, b) == Normal("le", s, y, c, d);
                    ExprId call = w.Call(f, r, x, a, b), chain = w.Call("le", s, y, c, d);
                    for (int round = 0; round < 2; round++)
                    {
                        Assert.Equal(want, w.Tc.IsDefEq(call, chain));
                        Assert.Equal(want, w.Tc.IsDefEq(chain, call));
                    }
                    if (want) equal++; else different++;
                }
        Assert.True(equal > 20 && different > 300, $"{equal} {different}");
    }

    // The same pairs in a fresh checker each, so that no remembered answer helps.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_fresh_checker_gives_the_same_answers(bool turned)
    {
        foreach (string f in Functions)
            foreach ((string r, string s, int c, int d) in new[]
                { ("plain", "plain", 2, 1), ("plain", "plain", 1, 2), ("plain", "swapped", 1, 2), ("swapped", "plain", 2, 1), ("stuck", "stuck", 2, 1), ("stuck", "plain", 2, 1) })
            {
                var w = new World();
                ExprId call = w.Call(f, r, 0, 1, 2), chain = w.Call("le", s, 0, c, d);
                Assert.Equal(Normal(f, r, 0, 1, 2) == Normal("le", s, 0, c, d),
                    turned ? w.Tc.IsDefEq(chain, call) : w.Tc.IsDefEq(call, chain));
            }
    }

    // No chain on either side, closed or under a binder, with two arguments and with three.
    [Theory]
    [InlineData("f", false)]
    [InlineData("f", true)]
    [InlineData("g", false)]
    [InlineData("g", true)]
    public void Calls_written_with_an_ordinary_constant_get_the_same_answers(string head, bool bound)
    {
        var w = new World();
        // Index 3 is the variable of a surrounding function.
        ExprId Arg(int i) => i == 3 ? w.V(0) : w.Atom(i);
        ExprId Close(ExprId e) => bound ? w.Lam(w.T, e) : e;
        int top = bound ? 4 : 3, equal = 0;
        foreach (string form in new[] { "Turned", "Kept", "Fixed" })
            for (int code = 0; code < top * top * top; code++)
                for (int other = 0; other < top * top * top; other += 1 + code % 3)
                {
                    int x = code % top, a = code / top % top, b = code / top / top;
                    int y = other % top, c = other / top % top, d = other / top / top;
                    ExprId call = Close(form == "Fixed" ? w.App(w.C(head + form), Arg(a), Arg(b)) : w.App(w.C(head + form), Arg(x), Arg(a), Arg(b)));
                    ExprId target = Close(w.App(w.C(head), Arg(y), Arg(c), Arg(d)));
                    bool want = y == (form == "Fixed" ? 0 : x) && (form == "Turned" ? (c, d) == (b, a) : (c, d) == (a, b));
                    Assert.Equal(want, w.Tc.IsDefEq(call, target));
                    Assert.Equal(want, w.Tc.IsDefEq(target, call));
                    if (want) equal++;
                }
        Assert.True(equal > 20, $"{equal}");
    }

    // The point of the order: with the arguments in place no record is opened.
    [Theory]
    [InlineData("ge", false)]
    [InlineData("ge", true)]
    [InlineData("keep", false)]
    [InlineData("short", true)]
    public void One_step_to_the_same_call_opens_no_record(string f, bool turned)
    {
        var w = new World();
        ExprId call = w.Call(f, "plain", 0, 1, 2), chain = f == "ge" ? w.Call("le", "plain", 0, 2, 1) : w.Call("le", "plain", 0, 1, 2);
        Assert.True(turned ? w.Tc.IsDefEq(chain, call) : w.Tc.IsDefEq(call, chain));
        Assert.False(w.Followed("plain", 0));
        // Two records that agree only in what they hold have to be opened.
        Assert.True(w.Tc.IsDefEq(w.Call("ge", "swapped", 0, 1, 2), w.Call("le", "plain", 0, 1, 2)));
        Assert.True(w.Followed("plain", 0));
    }

    // Two proofs of one proposition are equal by their types. A step to one theorem
    // first would compare arguments that nobody asked about.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Proofs_are_not_unfolded_to_compare_their_arguments(bool turned)
    {
        var w = new World();
        w.Axiom("P", w.A.Sort(LevelArena.Zero));
        w.Axiom("Q", w.A.Sort(LevelArena.Zero));
        // Three arguments, since closed calls with one or two are left to arithmetic.
        ExprId Three(ExprId result) => w.Pi(w.T, w.Pi(w.T, w.Pi(w.T, result)));
        ExprId Take(string f) => w.Lam(w.T, w.Lam(w.T, w.Lam(w.T, w.App(w.C(f), w.V(2), w.V(1), w.V(0)))));
        foreach (string p in new[] { "P", "Q" })
        {
            w.Axiom("by" + p, Three(w.C(p)));
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("thm" + p), [], Three(w.C(p)), Take("by" + p));
        }
        w.Define("proof", Three(w.C("P")), Take("thmP"));
        ExprId costly = w.Call("le", "plain", 0, 1, 2), plain = w.App(w.C("k"), w.Atom(0), w.Atom(1), w.Atom(2));
        ExprId call = w.App(w.C("proof"), w.Atom(0), w.Atom(0), plain), other = w.App(w.C("thmP"), w.Atom(0), w.Atom(0), costly);
        Assert.True(turned ? w.Tc.IsDefEq(other, call) : w.Tc.IsDefEq(call, other));
        Assert.False(w.Followed("plain", 0));
        ExprId wrong = w.App(w.C("thmQ"), w.Atom(0), w.Atom(0), costly);
        Assert.False(turned ? w.Tc.IsDefEq(wrong, call) : w.Tc.IsDefEq(call, wrong));
    }

    [Fact]
    public void Too_few_arguments_leave_functions_that_are_compared_as_such()
    {
        foreach (bool turned in new[] { false, true })
        {
            var w = new World();
            bool Same(ExprId a, ExprId b) => turned ? w.Tc.IsDefEq(b, a) : w.Tc.IsDefEq(a, b);
            Assert.True(Same(w.Call("keep", "plain", 0, 1), w.Call("le", "plain", 0, 1)));
            Assert.True(Same(w.Call("short", "plain", 0, 1), w.Call("le", "plain", 0, 1)));
            Assert.False(Same(w.Call("ge", "plain", 0, 1), w.Call("le", "plain", 0, 1)));
            Assert.True(Same(w.Call("ge", "plain", 0, 1), w.Call("le", "swapped", 0, 1)));
            Assert.True(Same(w.Call("keep", "stuck", 0), w.Call("le", "stuck", 0)));
            Assert.False(Same(w.Call("ge", "stuck", 0), w.Call("le", "stuck", 0)));
        }
    }

    // More binders than a compiled call can hold: the ordinary order decides.
    [Theory]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(40)]
    public void Definitions_with_many_binders_get_the_same_answers(int extra)
    {
        var w = new World();
        // fun z1 .. zn a b => le (plain a0) b a
        ExprId value = w.Lam(w.T, w.Lam(w.T, w.App(w.C("le"), w.App(w.C("plain"), w.Atom(0)), w.V(0), w.V(1))));
        ExprId type = w.Pi(w.T, w.Pi(w.T, w.T));
        for (int i = 0; i < extra; i++) { value = w.Lam(w.T, value); type = w.Pi(w.T, type); }
        w.Define("wide", type, value);
        ExprId call = w.App(w.C("wide"), Enumerable.Repeat(w.Atom(0), extra).Append(w.Atom(1)).Append(w.Atom(2)).ToArray());
        for (int round = 0; round < 2; round++)
        {
            Assert.True(w.Tc.IsDefEq(call, w.Call("le", "plain", 0, 2, 1)));
            Assert.True(w.Tc.IsDefEq(w.Call("le", "plain", 0, 2, 1), call));
            Assert.False(w.Tc.IsDefEq(call, w.Call("le", "plain", 0, 1, 2)));
            Assert.True(w.Tc.IsDefEq(call, w.Call("le", "swapped", 0, 1, 2)));
        }
    }

    [Fact]
    public void Stopped_comparisons_leave_nothing_wrong_behind()
    {
        for (int limit = 1; limit <= 40; limit++)
        {
            var w = new World();
            ExprId call = w.Call("ge", "swapped", 0, 1, 2), good = w.Call("le", "plain", 0, 1, 2), bad = w.Call("le", "plain", 0, 2, 1);
            w.Axiom("Is", w.Pi(w.T, w.A.Sort(LevelArena.Zero)));
            w.Axiom("is", w.Pi(w.T, w.App(w.C("Is"), w.V(0))));
            long whole = w.Tc.FuelPerDeclaration;
            w.Tc.FuelPerDeclaration = limit;
            try { w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("t"), [], w.App(w.C("Is"), call), w.App(w.C("is"), good)); }
            catch (BudgetExceededException) { }
            w.Tc.FuelPerDeclaration = whole;
            w.Tc.ResetFuel();
            Assert.Equal(0, (int)typeof(ValueChecker).GetField("_followDepth", Hidden)!.GetValue(w.Tc.ValueCheckerForTesting!)!);
            for (int round = 0; round < 3; round++)
            {
                Assert.True(w.Tc.IsDefEq(call, good));
                Assert.False(w.Tc.IsDefEq(call, bad));
            }
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("yes"), [], w.App(w.C("Is"), call), w.App(w.C("is"), good));
            Assert.Throws<TypeCheckException>(() => w.Tc.AddDeclaration(
                ConstantKind.Theorem, w.N("no"), [], w.App(w.C("Is"), call), w.App(w.C("is"), bad)));
        }
    }
}
#endif
