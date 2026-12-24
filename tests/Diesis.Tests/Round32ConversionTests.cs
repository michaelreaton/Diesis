// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Conversion follows two chains of projections to the values they read before it compares
/// the structures between. When the ends differ, the ordinary rules still run in full.
/// This may not change an answer, so every acceptance here has a near miss.
/// </summary>
public sealed class Round32ConversionTests
{
    private sealed class Fixture
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        public ExprArena A { get; }
        public TypeChecker Tc { get; }
        public ExprId Prop { get; }
        public ExprId Type0 { get; }
        public ExprId T { get; }
        public ExprId TT { get; }

        public Fixture(bool values = true)
        {
            A = new ExprArena(_levels, blockShift: 8);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = N("w"), UseValueChecker = values };
            Prop = A.Sort(LevelArena.Zero);
            Type0 = A.Sort(_levels.Literal(1));
            T = Ax("T", Type0);
            TT = Pi(T, T);
            foreach (string n in new[] { "a", "b", "c" }) Ax(n, T);
            foreach (string n in new[] { "f", "g" }) Ax(n, TT);
        }

        public NameId N(string s) => _names.FromParts(s);
        public LevelArena Levels => _levels;
        public ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        public ExprId V(uint i) => A.BVar(i);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId Proj(string s, uint i, ExprId e) => A.Proj(N(s), i, e);

        public ExprId App(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = A.App(fn, arg);
            return fn;
        }

        public ExprId Ax(string name, ExprId type, params NameId[] levels)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), levels, type, null);
            return C(name, levels.Select(l => _levels.Param(l)).ToArray());
        }

        public ExprId Def(string name, ExprId type, ExprId value, params NameId[] levels)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), levels, type, value);
            return C(name, levels.Select(l => _levels.Param(l)).ToArray());
        }

        public ExprId Structure(string name, uint parameters, ExprId type, ExprId mkType)
        {
            Tc.AddInductive(new InductiveDecl(N(name), [], type, parameters, 0,
                [new ConstructorDecl(N("mk" + name), mkType)]), N("rec" + name));
            return C(name);
        }

        // Twice in both orders, so remembered answers are read back too.
        public void Same(ExprId x, ExprId y) => Expect(true, x, y);
        public void Different(ExprId x, ExprId y) => Expect(false, x, y);

        private void Expect(bool equal, ExprId x, ExprId y)
        {
            for (int round = 0; round < 2; round++)
            {
                Assert.Equal(equal, Tc.IsDefEq(x, y));
                Assert.Equal(equal, Tc.IsDefEq(y, x));
            }
        }

        /// <summary>
        /// Low { v w : T, op : T -> T }. Left and Right each hold a Low and one more value. Top holds a
        /// Left and one more value. <c>topRight</c> rebuilds a Right from a Top, as a second parent
        /// instance does, and <c>topSwapped</c> gets two values of the Low the wrong way round.
        /// </summary>
        public void Diamond()
        {
            Structure("Low", 0, Type0, Pi(T, Pi(T, Pi(TT, C("Low")))));
            foreach (string s in new[] { "Left", "Right" })
            {
                Structure(s, 0, Type0, Pi(C("Low"), Pi(T, C(s))));
                Def("low" + s, Pi(C(s), C("Low")), Lam(C(s), Proj(s, 0, V(0))));
            }
            Structure("Top", 0, Type0, Pi(C("Left"), Pi(T, C("Top"))));
            Def("topLeft", Pi(C("Top"), C("Left")), Lam(C("Top"), Proj("Top", 0, V(0))));
            Def("v", Pi(C("Low"), T), Lam(C("Low"), Proj("Low", 0, V(0))));
            Def("w", Pi(C("Low"), T), Lam(C("Low"), Proj("Low", 1, V(0))));
            Def("op", Pi(C("Low"), TT), Lam(C("Low"), Proj("Low", 2, V(0))));
            ExprId low = App(C("lowLeft"), App(C("topLeft"), V(0)));
            ExprId swapped = App(C("mkLow"), App(C("w"), low), App(C("v"), low), App(C("op"), low));
            Def("topRight", Pi(C("Top"), C("Right")), Lam(C("Top"), App(C("mkRight"), low, Proj("Top", 1, V(0)))));
            Def("topSwapped", Pi(C("Top"), C("Right")), Lam(C("Top"), App(C("mkRight"), swapped, Proj("Top", 1, V(0)))));
        }

        public ExprId ByLeft(ExprId top) => App(C("lowLeft"), App(C("topLeft"), top));
        public ExprId ByRight(ExprId top) => App(C("lowRight"), App(C("topRight"), top));
        public ExprId BySwapped(ExprId top) => App(C("lowRight"), App(C("topSwapped"), top));
    }

    [Fact]
    public void Two_paths_to_one_value_meet_and_neighbouring_values_do_not()
    {
        var f = new Fixture();
        f.Diamond();
        ExprId x = f.Ax("x", f.C("Top")), y = f.Ax("y", f.C("Top"));
        ExprId v = f.C("v"), w = f.C("w");
        f.Same(f.App(v, f.ByLeft(x)), f.App(v, f.ByRight(x)));
        f.Different(f.App(v, f.ByLeft(x)), f.App(w, f.ByRight(x)));
        f.Different(f.App(v, f.ByLeft(x)), f.App(v, f.ByRight(y)));
        f.Same(f.App(v, f.ByLeft(x)), f.App(w, f.BySwapped(x)));
        f.Different(f.App(v, f.ByLeft(x)), f.App(v, f.BySwapped(x)));
        f.Same(f.ByLeft(x), f.ByRight(x));
        f.Different(f.ByLeft(x), f.BySwapped(x));
        f.Different(f.ByLeft(x), f.ByRight(y));
    }

    [Fact]
    public void A_field_that_is_a_function_keeps_its_further_arguments()
    {
        var f = new Fixture();
        f.Diamond();
        ExprId x = f.Ax("x", f.C("Top")), a = f.C("a"), b = f.C("b"), op = f.C("op");
        ExprId a2 = f.Def("a2", f.T, a);
        f.Same(f.App(op, f.ByLeft(x), a), f.App(op, f.ByRight(x), a2));
        f.Different(f.App(op, f.ByLeft(x), a), f.App(op, f.ByRight(x), b));
        ExprId Low(string field) => f.App(f.C("mkLow"), a, b, f.Lam(f.T, f.App(f.C(field), f.App(f.C("f"), f.V(0)))));
        ExprId p = f.Def("p", f.C("Low"), Low("f")), q = f.Def("q", f.C("Low"), Low("g"));
        f.Same(f.App(op, p, a), f.App(f.C("f"), f.App(f.C("f"), a)));
        f.Different(f.App(op, p, a), f.App(op, q, a));
        f.Different(f.App(op, p, a), f.App(f.C("f"), a));
        f.Different(f.App(op, p, a), f.App(op, p, b));
    }

    [Fact]
    public void A_projection_that_is_stuck_meets_only_itself()
    {
        var f = new Fixture();
        f.Diamond();
        ExprId l = f.Ax("l", f.C("Low")), m = f.Ax("m", f.C("Low"));
        ExprId alias = f.Def("alias", f.C("Low"), l);
        f.Same(f.App(f.C("v"), l), f.Proj("Low", 0, alias));
        f.Different(f.App(f.C("v"), l), f.Proj("Low", 1, alias));
        f.Different(f.App(f.C("v"), m), f.Proj("Low", 0, alias));
        f.Different(f.App(f.C("v"), l), f.C("a"));
    }

    /// <summary>
    /// Reading through a recursor on a written proof gives a value, and on an assumed proof
    /// it is stuck. The two calls are equal all the same, by their arguments, and only a
    /// comparison between the ends of the chains can see that.
    /// </summary>
    [Fact]
    public void Chains_with_different_ends_are_still_compared_at_every_step_between()
    {
        var f = new Fixture();
        ExprId q = f.Ax("Q", f.Prop);
        f.Ax("q", q);
        // The second argument is recursive, so an assumed proof has no eta expansion.
        f.Structure("P", 0, f.Prop, f.Pi(q, f.Pi(f.Pi(f.T, f.C("P")), f.C("P"))));
        f.Ax("p", f.C("P"));
        f.Structure("S", 0, f.Type0, f.Pi(f.T, f.Pi(f.T, f.C("S"))));
        f.Structure("H", 0, f.Type0, f.Pi(f.T, f.C("H")));
        ExprId x = f.Def("x", f.Pi(f.C("S"), f.T), f.Lam(f.C("S"), f.Proj("S", 0, f.V(0))));
        ExprId y = f.Def("y", f.Pi(f.C("S"), f.T), f.Lam(f.C("S"), f.Proj("S", 1, f.V(0))));
        ExprId first = f.Def("first", f.Pi(f.C("H"), f.T), f.Lam(f.C("H"), f.Proj("H", 0, f.V(0))));
        ExprId again = f.Def("again", f.Pi(f.C("H"), f.T), f.Lam(f.C("H"), f.Proj("H", 0, f.V(0))));

        int n = 0;
        ExprId By(string l, string r) => f.Def("by" + n++, f.Pi(f.C("P"), f.C("S")), f.Lam(f.C("P"), f.App(
            f.C("recP", f.Levels.Literal(1)), f.Lam(f.C("P"), f.C("S")), f.Lam(q, f.Lam(f.Pi(f.T, f.C("P")), f.Lam(f.Pi(f.T, f.C("S")),
                f.App(f.C("mkS"), f.C(l), f.C(r))))), f.V(0))));
        ExprId ab = By("a", "b"), bb = By("b", "b"), aa = By("a", "a");
        ExprId written = f.App(f.C("mkP"), f.C("q"), f.Lam(f.T, f.C("p")));
        ExprId Held(ExprId read, ExprId record)
            => f.Def("held" + n++, f.C("H"), f.App(f.C("mkH"), f.App(read, record)));

        ExprId known = Held(x, f.App(ab, written));
        ExprId stuck = Held(x, f.App(ab, f.C("p")));
        f.Same(f.App(first, known), f.App(again, stuck));
        f.Same(f.App(first, known), f.App(first, stuck));
        f.Same(f.App(first, known), f.C("a"));
        // The stuck call is not the value, although it equals a call that reduces to it.
        f.Different(f.App(again, stuck), f.C("a"));
        f.Different(f.App(first, known), f.App(again, Held(y, f.App(ab, f.C("p")))));
        f.Different(f.App(first, known), f.App(again, Held(x, f.App(bb, f.C("p")))));
        f.Different(f.App(first, known), f.App(again, Held(x, f.App(aa, f.C("p")))));
    }

    /// <summary>
    /// Reading the record takes over four million steps, but the two calls are equal by their
    /// arguments. The attempt to read has to give up in favour of that comparison.
    /// </summary>
    [Fact]
    public void A_record_too_expensive_to_read_is_compared_without_reading_it()
    {
        var f = new Fixture();
        f.Ax("P", f.Prop);
        foreach (string proof in new[] { "p", "q" }) f.Ax(proof, f.C("P"));
        ExprId s = f.Structure("S", 0, f.Type0, f.Pi(f.T, f.Pi(f.T, f.C("S"))));
        ExprId ss = f.Pi(s, s);
        ExprId x = f.Def("x", f.Pi(s, f.T), f.Lam(s, f.Proj("S", 0, f.V(0))));
        ExprId again = f.Def("again", f.Pi(s, f.T), f.Lam(s, f.Proj("S", 0, f.V(0))));
        // Each step takes its record apart, so none can be put off.
        ExprId step = f.Def("step", ss, f.Lam(s, f.App(f.C("recS", f.Levels.Literal(1)), f.Lam(s, s),
            f.Lam(f.T, f.Lam(f.T, f.App(f.C("mkS"), f.App(f.C("f"), f.V(1)), f.V(0)))), f.V(0))));
        ExprId start = f.Def("start", f.Pi(f.C("P"), f.Pi(f.T, s)),
            f.Lam(f.C("P"), f.Lam(f.T, f.App(f.C("mkS"), f.V(0), f.V(0)))));
        ExprId many = step;
        for (int i = 0; i < 22; i++)
            many = f.Def("many" + i, ss, f.Lam(s, f.App(many, f.App(many, f.V(0)))));

        ExprId Of(string proof, string value) => f.App(many, f.App(start, f.C(proof), f.C(value)));
        long before = f.Tc.FuelBurned;
        f.Same(f.App(x, Of("p", "a")), f.App(again, Of("q", "a")));
        Assert.InRange(f.Tc.FuelBurned - before, 1, 1_000_000);
    }

    /// <summary>
    /// Each definition reads a field of a record that holds the next one. The comparison may
    /// not nest once for each of them.
    /// </summary>
    [Fact]
    public void A_very_long_run_of_chains_does_not_use_the_stack()
    {
        const int Length = 6000;
        var f = new Fixture();
        f.Structure("H", 0, f.Type0, f.Pi(f.T, f.C("H")));
        ExprId first = f.Def("first", f.Pi(f.C("H"), f.T), f.Lam(f.C("H"), f.Proj("H", 0, f.V(0))));
        ExprId again = f.Def("again", f.Pi(f.C("H"), f.T), f.Lam(f.C("H"), f.Proj("H", 0, f.V(0))));

        ExprId Run(string name, string end, ExprId read)
        {
            ExprId next = f.Lam(f.T, f.C(end));
            for (int i = 0; i < Length; i++)
            {
                ExprId held = f.App(f.C("mkH"), f.App(next, f.V(0)));
                next = f.Def(name + i, f.TT, f.Lam(f.T, f.App(read, held)));
            }
            return f.App(next, f.C("c"));
        }

        // No two sides share a head, so the arguments give no other way to nest.
        ExprId left = Run("l", "a", first), right = Run("r", "a", again), other = Run("o", "b", again);
        bool same = false, different = true;
        Exception? thrown = null;
        var small = new System.Threading.Thread(() =>
        {
            try
            {
                same = f.Tc.IsDefEq(left, right);
                different = f.Tc.IsDefEq(left, other);
            }
            catch (Exception e) { thrown = e; }
        }, 512 * 1024);
        small.Start();
        small.Join();
        Assert.Null(thrown);
        Assert.True(same);
        Assert.False(different);
    }

    [Fact]
    public void A_failed_meeting_still_tries_the_arguments_and_the_folded_calls()
    {
        // The two values read differ as written but one more definition joins them.
        var f = new Fixture();
        f.Diamond();
        ExprId fa = f.App(f.C("f"), f.C("a"));
        ExprId named = f.Def("named", f.T, fa), other = f.Def("other", f.T, f.App(f.C("g"), f.C("a")));
        ExprId Low(ExprId value) => f.App(f.C("mkLow"), value, f.C("b"), f.C("f"));
        ExprId p = f.Def("p", f.C("Low"), Low(fa)), q = f.Def("q", f.C("Low"), Low(named)), r = f.Def("r", f.C("Low"), Low(other));
        f.Same(f.App(f.C("v"), p), f.App(f.C("v"), q));
        f.Different(f.App(f.C("v"), p), f.App(f.C("v"), r));
        f.Same(f.App(f.C("w"), p), f.App(f.C("w"), r));
        f.Same(p, q);
        f.Different(p, r);
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void Each_field_of_two_folded_records_is_compared(int field)
    {
        var f = new Fixture();
        f.Diamond();
        // make x y h := { v := x, w := f y, op := fun z => h (f z) }
        ExprId make = f.Def("make", f.Pi(f.T, f.Pi(f.T, f.Pi(f.TT, f.C("Low")))),
            f.Lam(f.T, f.Lam(f.T, f.Lam(f.TT, f.App(f.C("mkLow"), f.V(2), f.App(f.C("f"), f.V(1)),
                f.Lam(f.T, f.App(f.V(1), f.App(f.C("f"), f.V(0)))))))));
        ExprId[] args = [f.C("a"), f.C("b"), f.C("f")];
        ExprId[] equal = [f.Def("a2", f.T, args[0]), f.Def("b2", f.T, args[1]), f.Def("f2", f.TT, args[2])];
        ExprId[] wrong = [f.C("b"), f.C("c"), f.C("g")];
        ExprId one = f.App(make, args);
        ExprId With(ExprId[] from) { var l = (ExprId[])args.Clone(); l[field] = from[field]; return f.App(make, l); }
        f.Same(one, With(equal));
        f.Different(one, With(wrong));
        f.Different(With(equal), With(wrong));
        // Against the record written out.
        ExprId Built(ExprId x, ExprId y, ExprId h) => f.App(f.C("mkLow"), x, f.App(f.C("f"), y), f.Lam(f.T, f.App(h, f.App(f.C("f"), f.V(0)))));
        ExprId[] w = (ExprId[])args.Clone(); w[field] = wrong[field];
        f.Same(With(equal), Built(args[0], args[1], args[2]));
        f.Different(one, Built(w[0], w[1], w[2]));
    }

    [Fact]
    public void An_argument_no_field_reads_does_not_matter_but_one_a_field_reads_does()
    {
        var f = new Fixture();
        f.Diamond();
        ExprId make = f.Def("make", f.Pi(f.T, f.Pi(f.T, f.C("Low"))),
            f.Lam(f.T, f.Lam(f.T, f.App(f.C("mkLow"), f.V(1), f.C("b"), f.C("g")))));
        ExprId a = f.C("a"), b = f.C("b"), c = f.C("c");
        f.Same(f.App(make, a, b), f.App(make, a, c));
        f.Different(f.App(make, a, b), f.App(make, b, b));
        f.Same(f.App(make, a, b), f.App(f.C("mkLow"), a, b, f.C("g")));
        f.Different(f.App(make, a, b), f.App(f.C("mkLow"), a, c, f.C("g")));
    }

    [Fact]
    public void Proof_fields_are_skipped_and_data_fields_and_parameters_are_not()
    {
        var f = new Fixture();
        ExprId p = f.Ax("P", f.Pi(f.T, f.Prop));
        ExprId h1 = f.Ax("h1", f.Pi(f.T, f.App(p, f.V(0)))), h2 = f.Ax("h2", f.Pi(f.T, f.App(p, f.V(0))));
        // Sub (t : T) { val : T, ok : P val, more : T }
        f.Structure("Sub", 1, f.Pi(f.T, f.Type0), f.Pi(f.T, f.Pi(f.T, f.Pi(f.App(p, f.V(0)), f.Pi(f.T, f.App(f.C("Sub"), f.V(3)))))));
        ExprId Make(string name, ExprId proof) => f.Def(name, f.Pi(f.T, f.Pi(f.T, f.Pi(f.T, f.App(f.C("Sub"), f.V(2))))),
            f.Lam(f.T, f.Lam(f.T, f.Lam(f.T, f.App(f.C("mkSub"), f.V(2), f.V(1), f.App(proof, f.V(1)), f.V(0))))));
        ExprId m1 = Make("m1", h1), m2 = Make("m2", h2);
        ExprId a = f.C("a"), b = f.C("b"), c = f.C("c"), a2 = f.Def("a2", f.T, a);
        f.Same(f.App(m1, a, b, c), f.App(m2, a2, b, c));
        f.Different(f.App(m1, a, b, c), f.App(m2, a, c, c));
        f.Different(f.App(m1, a, b, c), f.App(m2, a, b, b));
        f.Different(f.App(m1, a, b, c), f.App(m2, b, b, c));
        f.Different(f.App(m1, a, b, c), f.App(m1, b, b, c));
    }

    [Fact]
    public void Two_universe_lists_of_one_definition_are_told_apart()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u), one = f.Levels.Literal(1), two = f.Levels.Literal(2), three = f.Levels.Literal(3);
        // Box { ty : Type 2 }, box.{u} : Box and its fields mention u only through an axiom.
        f.Structure("Box", 0, f.A.Sort(f.Levels.Literal(1)), f.Pi(f.T, f.Pi(f.T, f.C("Box"))));
        f.Ax("k", f.T, u);
        ExprId box = f.Def("box", f.Pi(f.T, f.C("Box")), f.Lam(f.T, f.App(f.C("mkBox"), f.C("k", lu), f.V(0))), u);
        _ = box;
        ExprId At(LevelId level, string arg) => f.App(f.C("box", level), f.C(arg));
        ExprId a2 = f.Def("a2", f.T, f.C("a"));
        f.Same(At(one, "a"), f.App(f.C("box", one), a2));
        f.Different(At(one, "a"), At(two, "a"));
        f.Same(At(f.Levels.Max(two, three), "a"), At(three, "a"));
        f.Different(At(one, "a"), At(one, "b"));
        f.Same(At(two, "a"), f.App(f.C("mkBox"), f.C("k", two), a2));
        f.Different(At(two, "a"), f.App(f.C("mkBox"), f.C("k", three), a2));
    }

    [Theory]
    [InlineData(29)]
    [InlineData(30)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(40)]
    public void Every_argument_of_a_long_call_is_seen(int count)
    {
        var f = new Fixture();
        f.Structure("Two", 0, f.Type0, f.Pi(f.T, f.Pi(f.T, f.C("Two"))));
        ExprId mix = f.T;
        for (int i = 0; i < count; i++) mix = f.Pi(f.T, mix);
        ExprId all = f.Ax("all", mix), body = f.C("all"), type = f.C("Two");
        _ = all;
        for (int i = count - 1; i >= 0; i--) body = f.App(body, f.V((uint)i));
        // The first field reads every argument, the second only the last one.
        body = f.App(f.C("mkTwo"), body, f.App(f.C("f"), f.V(0)));
        for (int i = 0; i < count; i++) { body = f.Lam(f.T, body); type = f.Pi(f.T, type); }
        ExprId make = f.Def("make", type, body), a2 = f.Def("a2", f.T, f.C("a"));
        ExprId Call(int at, ExprId other) => f.App(make, Enumerable.Range(0, count).Select(i => i == at ? other : f.C("a")).ToArray());
        for (int i = 0; i < count; i++)
        {
            f.Same(Call(-1, a2), Call(i, a2));
            f.Different(Call(i, a2), Call(i, f.C("b")));
        }
    }

    [Fact]
    public void A_record_with_more_arguments_than_fit_the_buffers_is_still_compared()
    {
        var f = new Fixture();
        const int fields = 40;
        ExprId mk = f.C("Wide");
        for (int i = 0; i < fields; i++) mk = f.Pi(f.T, mk);
        f.Structure("Wide", 0, f.Type0, mk);
        ExprId Make(string name, int at)
        {
            ExprId e = f.C("mkWide");
            for (int i = 0; i < fields; i++) e = f.App(e, i == at ? f.App(f.C("g"), f.V(0)) : f.App(f.C("f"), f.V(0)));
            return f.Def(name, f.Pi(f.T, f.C("Wide")), f.Lam(f.T, e));
        }
        ExprId plain = Make("plain", -1), twin = Make("twin", -1), a2 = f.Def("a2", f.T, f.C("a"));
        f.Same(f.App(plain, f.C("a")), f.App(twin, a2));
        f.Different(f.App(plain, f.C("a")), f.App(twin, f.C("b")));
        foreach (int at in new[] { 0, 31, 32, 39 })
            f.Different(f.App(plain, f.C("a")), f.App(Make("odd" + at, at), a2));
    }

    [Fact]
    public void A_record_meets_a_value_that_is_not_one_only_through_eta()
    {
        var f = new Fixture();
        f.Diamond();
        ExprId l = f.Ax("l", f.C("Low")), m = f.Ax("m", f.C("Low"));
        ExprId again = f.Def("again", f.Pi(f.C("Low"), f.C("Low")), f.Lam(f.C("Low"),
            f.App(f.C("mkLow"), f.App(f.C("v"), f.V(0)), f.App(f.C("w"), f.V(0)), f.App(f.C("op"), f.V(0)))));
        f.Same(f.App(again, l), l);
        f.Different(f.App(again, l), m);
        f.Same(f.App(again, f.App(again, l)), f.App(again, l));
        f.Different(f.App(again, l), f.App(again, m));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    [InlineData(6)]
    public void Random_records_and_chains_agree_with_the_term_checker(int seed)
    {
        Fixture values = new(), terms = new(values: false);
        var pairs = new List<(ExprId, ExprId)>[2];
        int n = 0;
        foreach (Fixture f in new[] { values, terms })
        {
            var random = new Random(seed);
            f.Diamond();
            ExprId low = f.C("Low"), topT = f.C("Top");
            f.Def("same", f.TT, f.Lam(f.T, f.V(0)));
            f.Def("drop", f.TT, f.Lam(f.T, f.C("c")));
            f.Def("twist", f.Pi(low, low), f.Lam(low, f.App(f.C("mkLow"), f.App(f.C("w"), f.V(0)), f.App(f.C("v"), f.V(0)), f.C("f"))));
            f.Def("make", f.Pi(f.T, f.Pi(low, low)), f.Lam(f.T, f.Lam(low, f.App(f.C("mkLow"), f.V(1), f.App(f.C("w"), f.V(0)), f.App(f.C("op"), f.V(0))))));
            f.Def("wrap", f.Pi(low, f.Pi(f.T, topT)), f.Lam(low, f.Lam(f.T, f.App(f.C("mkTop"), f.App(f.C("mkLeft"), f.V(1), f.V(0)), f.C("b")))));
            foreach (string x in new[] { "x", "y" }) f.Ax(x, topT);
            ExprId Value(int depth) => random.Next(depth == 0 ? 2 : 7) switch
            {
                0 => f.C(random.Next(2) == 0 ? "a" : "b"),
                1 => f.App(f.C(random.Next(2) == 0 ? "v" : "w"), f.ByLeft(f.C("x"))),
                2 or 3 => f.App(f.C(random.Next(2) == 0 ? "v" : "w"), Low(depth - 1)),
                4 => f.App(f.C("op"), Low(depth - 1), Value(depth - 1)),
                5 => f.App(f.C("same"), Value(depth - 1)),
                _ => f.App(f.C("drop"), Value(depth - 1)),
            };
            ExprId Top(int depth) => depth == 0 || random.Next(3) == 0 ? f.C(random.Next(4) == 0 ? "y" : "x")
                : f.App(f.C("wrap"), Low(depth - 1), Value(depth - 1));
            ExprId Low(int depth) => random.Next(depth == 0 ? 3 : 6) switch
            {
                0 => f.ByLeft(Top(depth)),
                1 => f.ByRight(Top(depth)),
                2 => f.BySwapped(Top(depth)),
                3 => f.App(f.C("twist"), Low(depth - 1)),
                _ => f.App(f.C("make"), Value(depth - 1), Low(depth - 1)),
            };
            var list = pairs[n++] = [];
            for (int i = 0; i < 200; i++)
            {
                int depth = random.Next(4);
                list.Add(random.Next(2) == 0 ? (Value(depth), Value(depth)) : (Low(depth), Low(depth)));
            }
        }
        int equal = 0;
        for (int i = 0; i < pairs[0].Count; i++)
        {
            bool expected = terms.Tc.IsDefEq(pairs[1][i].Item1, pairs[1][i].Item2);
            Assert.Equal(expected, values.Tc.IsDefEq(pairs[0][i].Item1, pairs[0][i].Item2));
            if (expected) equal++;
        }
        Assert.InRange(equal, 10, pairs[0].Count - 10);
    }
}
#endif
