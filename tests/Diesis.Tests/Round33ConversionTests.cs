// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The first tests of a comparison: a chain of projections on one side only, a chain that
/// reads a proof, a power against a numeral, and Pi types that are partly syntax. None of
/// them may change an answer, so every acceptance here has a near miss.
/// </summary>
public sealed class Round33ConversionTests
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
            Ax("f", TT);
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

        private ExprId Add(ConstantKind kind, string name, ExprId type, ExprId? value)
        {
            Tc.AddDeclaration(kind, N(name), [], type, value);
            return C(name);
        }

        public ExprId Ax(string name, ExprId type) => Add(ConstantKind.Axiom, name, type, null);
        public ExprId Def(string name, ExprId type, ExprId value) => Add(ConstantKind.Definition, name, type, value);
        public ExprId Thm(string name, ExprId type, ExprId value) => Add(ConstantKind.Theorem, name, type, value);

        public ExprId Structure(string name, ExprId type, ExprId mkType, uint parameters = 0)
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

        /// <summary>Two { v w : T }, Box { two : Two }, read by definitions and held by named records.</summary>
        public void Records()
        {
            ExprId two = Structure("Two", Type0, Pi(T, Pi(T, C("Two"))));
            ExprId box = Structure("Box", Type0, Pi(two, C("Box")));
            Def("v", Pi(two, T), Lam(two, Proj("Two", 0, V(0))));
            Def("w", Pi(two, T), Lam(two, Proj("Two", 1, V(0))));
            Def("two", Pi(box, two), Lam(box, Proj("Box", 0, V(0))));
            Def("ab", two, App(C("mkTwo"), C("a"), C("b")));
            Def("held", box, App(C("mkBox"), C("ab")));
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_chain_on_one_side_meets_only_the_value_it_reads(bool values)
    {
        var f = new Fixture(values);
        f.Records();
        ExprId read = f.App(f.C("v"), f.App(f.C("two"), f.C("held")));
        ExprId bare = f.Proj("Two", 0, f.Proj("Box", 0, f.C("held")));
        ExprId a2 = f.Def("a2", f.T, f.C("a")), b2 = f.Def("b2", f.T, f.C("b"));
        ExprId same = f.Def("same", f.TT, f.Lam(f.T, f.V(0)));
        foreach (ExprId chain in new[] { read, bare })
        {
            f.Same(chain, f.C("a"));
            f.Same(chain, a2);
            f.Same(chain, f.App(same, a2));
            f.Different(chain, f.C("b"));
            f.Different(chain, b2);
            f.Different(chain, f.App(same, b2));
            f.Different(chain, f.App(f.C("f"), f.C("a")));
        }
        f.Same(read, bare);
        f.Different(read, f.App(f.C("w"), f.App(f.C("two"), f.C("held"))));
    }

    [Fact]
    public void A_chain_on_one_side_that_reads_nothing_still_uses_eta()
    {
        var f = new Fixture();
        f.Records();
        ExprId x = f.Ax("x", f.C("Box")), y = f.Ax("y", f.C("Box"));
        ExprId of = f.App(f.C("two"), x);
        ExprId Built(ExprId first, ExprId second) => f.App(f.C("mkTwo"), f.App(f.C("v"), first), f.App(f.C("w"), second));
        f.Same(of, Built(of, of));
        f.Different(of, Built(of, f.App(f.C("two"), y)));
        f.Different(of, f.C("ab"));
        f.Same(f.App(f.C("mkBox"), of), x);
        f.Different(f.App(f.C("mkBox"), of), y);
    }

    /// <summary>
    /// A definition can also project a proof. Its ends differ, and the types still decide.
    /// </summary>
    [Theory]
    [InlineData(true, false)]
    [InlineData(false, false)]
    [InlineData(true, true)]
    [InlineData(false, true)]
    public void Chains_that_read_proofs_are_equal_by_their_type_alone(bool values, bool theorem)
    {
        var f = new Fixture(values);
        ExprId p = f.Ax("P", f.Prop), q = f.Ax("Q", f.Prop);
        ExprId both = f.Structure("Both", f.Prop, f.Pi(p, f.Pi(q, f.C("Both"))));
        ExprId left = f.Pi(both, p), leftValue = f.Lam(both, f.Proj("Both", 0, f.V(0)));
        ExprId right = f.Pi(both, q), rightValue = f.Lam(both, f.Proj("Both", 1, f.V(0)));
        ExprId l = theorem ? f.Thm("l", left, leftValue) : f.Def("l", left, leftValue);
        ExprId r = theorem ? f.Thm("r", right, rightValue) : f.Def("r", right, rightValue);
        ExprId h = f.Ax("h", both), k = f.Ax("k", both), hp = f.Ax("hp", p), hq = f.Ax("hq", q);
        f.Same(f.App(l, h), f.App(l, k));
        f.Same(f.App(l, h), hp);
        f.Same(f.App(r, h), hq);
        f.Same(f.App(l, f.App(f.C("mkBoth"), hp, hq)), f.App(l, h));
        f.Different(f.App(l, h), f.App(r, h));
        f.Different(f.App(l, h), hq);
        f.Different(f.App(r, k), hp);
    }

    /// <summary>
    /// Taking this proof apart needs over four million steps. Whether the reader is a theorem
    /// or a definition, the comparison has to end with the types long before that.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_proof_too_expensive_to_read_is_compared_by_type(bool theorem)
    {
        var f = new Fixture();
        ExprId p = f.Ax("P", f.Prop), hp = f.Ax("hp", p);
        ExprId s = f.Structure("S", f.Prop, f.Pi(p, f.Pi(p, f.C("S"))));
        ExprId type = f.Pi(s, p), value = f.Lam(s, f.Proj("S", 0, f.V(0)));
        ExprId read = theorem ? f.Thm("read", type, value) : f.Def("read", type, value);
        ExprId many = f.Def("step", f.Pi(s, s), f.Lam(s, f.App(f.C("recS", LevelArena.Zero), f.Lam(s, s),
            f.Lam(p, f.Lam(p, f.App(f.C("mkS"), f.V(0), f.V(1)))), f.V(0))));
        for (int i = 0; i < 22; i++)
            many = f.Def("many" + i, f.Pi(s, s), f.Lam(s, f.App(many, f.App(many, f.V(0)))));
        long before = f.Tc.FuelBurned;
        f.Same(f.App(read, f.App(many, f.App(f.C("mkS"), hp, hp))), hp);
        Assert.InRange(f.Tc.FuelBurned - before, 0, 1_000_000);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Pi_types_meet_whether_they_are_syntax_values_or_lambda_types(bool values)
    {
        var f = new Fixture(values);
        ExprId fam = f.Ax("F", f.Pi(f.T, f.Type0)), mk = f.Ax("mk", f.Pi(f.T, f.App(fam, f.V(0))));
        ExprId alias = f.Def("Alias", f.Type0, f.T);
        // The body only becomes a Pi after unfolding, so one cursor leaves its syntax early.
        ExprId arrow = f.Def("Arrow", f.Pi(f.T, f.Type0), f.Lam(f.T, f.Pi(f.T, f.App(fam, f.V(1)))));
        ExprId long1 = f.Pi(f.T, f.Pi(f.T, f.App(fam, f.V(1))));
        f.Same(long1, f.Pi(alias, f.App(arrow, f.V(0))));
        f.Same(long1, f.Pi(f.T, f.Pi(alias, f.App(fam, f.V(1)))));
        f.Different(long1, f.Pi(f.T, f.Pi(f.T, f.App(fam, f.V(0)))));
        f.Different(long1, f.Pi(f.T, f.App(arrow, f.C("a"))));
        f.Different(long1, f.Pi(f.T, f.App(fam, f.V(0))));
        f.Different(long1, f.Pi(f.T, f.Pi(f.TT, f.App(fam, f.V(1)))));
        // Types found by inference stay lambdas until they are needed.
        ExprId type = f.Tc.Infer(f.Lam(f.T, f.Lam(f.T, f.App(mk, f.V(1)))));
        f.Same(type, long1);
        f.Different(type, f.Pi(f.T, f.Pi(f.T, f.App(fam, f.V(0)))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("ok"), [], f.Pi(alias, f.App(arrow, f.V(0))),
            f.Lam(f.T, f.Lam(f.T, f.App(mk, f.V(1)))));
        Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [],
            f.Pi(alias, f.App(arrow, f.V(0))), f.Lam(f.T, f.Lam(f.T, f.App(mk, f.V(0))))));
    }

    /// <summary>
    /// The decoded form of a projecting definition sits in a table slot picked by the number of
    /// its syntax. Here reading the record decodes a second definition into the same slot. The
    /// first projection stays stuck and still has to name its own field, not that of the second.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_projection_keeps_its_field_when_reading_the_record_takes_its_slot(bool values)
    {
        const uint slots = 16384;
        var f = new Fixture(values);
        // P (t : Type) { l r : t }, so P (P T) holds two records of the same structure.
        f.Structure("P", f.Pi(f.Type0, f.Type0),
            f.Pi(f.Type0, f.Pi(f.V(0), f.Pi(f.V(1), f.App(f.C("P"), f.V(2))))), parameters: 1);
        ExprId one = f.App(f.C("P"), f.T), two = f.App(f.C("P"), one);
        ExprId outer = f.Lam(one, f.Proj("P", 0, f.V(0)));
        // The projection and then the lambda get the next two numbers.
        ExprId last = f.A.NatLit(1_000_000);
        for (int i = 1; (last.Value + 2) % slots != outer.Value % slots; i++) last = f.A.NatLit(1_000_000 + i);
        ExprId inner = f.Lam(two, f.Proj("P", 1, f.V(0)));
        Assert.NotEqual(outer, inner);
        Assert.Equal(outer.Value % slots, inner.Value % slots);

        ExprId first = f.Def("first", f.Pi(one, f.T), outer), second = f.Def("second", f.Pi(two, one), inner);
        ExprId k = f.Ax("k", two), l = f.Ax("l", two);
        ExprId Bare(uint field, uint part, ExprId pair) => f.Proj("P", field, f.Proj("P", part, pair));
        ExprId read = f.App(first, f.App(second, k));
        f.Different(read, Bare(1, 1, k));
        f.Different(read, Bare(0, 0, k));
        f.Different(read, Bare(0, 1, l));
        f.Same(read, Bare(0, 1, k));
        ExprId Made(string x, string y) => f.App(f.C("mkP"), f.T, f.C(x), f.C(y));
        ExprId made = f.App(f.C("mkP"), one, Made("b", "c"), Made("a", "b"));
        f.Same(f.App(first, f.App(second, made)), f.C("a"));
        f.Different(f.App(first, f.App(second, made)), f.C("b"));
    }

    /// <summary>
    /// A power whose exponent is too large to compute differs from every numeral it exceeds,
    /// and the shortcut that sees this may not touch a power that can be computed.
    /// </summary>
    [Fact]
    public void A_power_meets_its_own_numeral_and_no_other_in_either_order()
    {
        LeanCorePrelude lean = LeanCorePrelude.Load();
        ExprArena a = lean.Arena;
        ExprId Constant(string child) => a.Const(lean.N("Nat", child), ReadOnlySpan<LevelId>.Empty);
        ExprId Power(BigInteger radix, BigInteger exponent) => a.App(a.App(Constant("pow"), a.NatLit(radix)), a.NatLit(exponent));
        void Expect(bool equal, ExprId x, ExprId y)
        {
            Assert.Equal(equal, lean.Tc.IsDefEq(x, y));
            Assert.Equal(equal, lean.Tc.IsDefEq(y, x));
        }

        Expect(true, Power(2, 3), a.NatLit(8));
        Expect(false, Power(2, 3), a.NatLit(9));
        Expect(false, Power(2, 3), Constant("zero"));
        Expect(true, Power(0, 3), Constant("zero"));
        Expect(true, Power(1, 0), a.NatLit(1));
        if (!LeanProfile.Renovated) return;
        BigInteger huge = BigInteger.Pow(2, 64);
        Expect(false, Power(2, huge), Constant("zero"));
        Expect(false, Power(2, huge), a.NatLit(huge));
        Expect(false, Power(3, huge), a.NatLit(7));
        Expect(true, Power(2, huge), Power(2, huge));
    }
}
