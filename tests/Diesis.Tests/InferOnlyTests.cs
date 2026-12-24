// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Inference without checking, as Lean's <c>infer_type</c>, inside definitional equality and
/// reduction. The invariant: a type found without checking never stands in for a check.
/// </summary>
public abstract class InferOnlyTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    private Fixture NewFixture(bool inferOnly = true) => new(UseValueChecker, inferOnly);

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker, bool inferOnly = true)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseInferOnly = inferOnly, UseValueChecker = useValueChecker };
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        public void Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        /// <summary>P : Prop, p : P, f : P → P, A : Type, a : A; so <c>f a</c> is ill typed.</summary>
        public ExprId IllTyped()
        {
            Axiom("P", Prop);
            Axiom("p", C("P"));
            Axiom("f", Arrow(C("P"), C("P")));
            Axiom("A", Type0);
            Axiom("a", C("A"));
            return Arena.App(C("f"), C("a"));
        }
    }

    /// <summary>
    /// Proof irrelevance infers the type of <c>f a</c> without checking that <c>a</c> fits
    /// <c>f</c>, and finds the proposition <c>P</c>. If checking then read that answer, a
    /// declaration whose value is <c>f a</c> would be accepted without its argument ever
    /// being compared with the domain.
    /// </summary>
    [Fact]
    public void A_type_found_without_checking_does_not_stand_in_for_the_check()
    {
        var f = NewFixture();
        ExprId illTyped = f.IllTyped();

        // Lean's kernel answers the same: equality presumes well-typed input.
        Assert.True(f.Tc.IsDefEq(illTyped, f.C("p")));

        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(illTyped));
        TypeCheckException ex = Assert.Throws<TypeCheckException>(
            () => f.Def("d", f.C("P"), illTyped));
        Assert.Contains("wrong type", ex.Message);
    }

    [Fact]
    public void Types_found_without_checking_are_dropped_with_the_declarations_scratch()
    {
        var f = new Fixture(useValueChecker: false);
        ExprArena a = f.Arena;
        f.Axiom("P", f.Prop);
        f.Axiom("p", f.C("P"));
        f.Axiom("q", f.C("P"));
        f.Axiom("R", f.Arrow(f.C("P"), f.Type0));
        f.Axiom("r", a.App(f.C("R"), f.C("p")));

        // R p against R q compares p with q, which proof irrelevance decides by their types.
        long misses = f.Tc.InferOnlyCacheMisses + f.Tc.InferOnlyCacheHits;
        f.Def("d", a.App(f.C("R"), f.C("q")), f.C("r"));

        Assert.True(f.Tc.InferOnlyCacheMisses + f.Tc.InferOnlyCacheHits > misses);
        Assert.Equal(0, f.Tc.RetainedBytes.InferOnlyEntries);
        Assert.Equal(0, f.Tc.RetainedBytes.InferEntries);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Verdicts_do_not_depend_on_whether_equality_checks_while_it_infers(bool inferOnly)
    {
        var f = NewFixture(inferOnly);
        ExprArena a = f.Arena;
        f.Axiom("P", f.Prop);
        f.Axiom("Q", f.Prop);
        f.Axiom("p", f.C("P"));
        f.Axiom("p2", f.C("P"));
        f.Axiom("q", f.C("Q"));
        f.Axiom("R", a.Forall(f.N("X"), f.Prop, a.Forall(f.N("x"), a.BVar(0), f.Type0)));
        f.Axiom("r", a.App(a.App(f.C("R"), f.C("P")), f.C("p")));
        f.Axiom("T", f.Type0);
        f.Axiom("g", f.Arrow(f.C("T"), f.C("T")));

        // Proof irrelevance: two proofs of P are equal, a proof of Q is not one of P.
        f.Def("same", a.App(a.App(f.C("R"), f.C("P")), f.C("p2")), f.C("r"));
        Assert.Throws<TypeCheckException>(
            () => f.Def("other", a.App(a.App(f.C("R"), f.C("Q")), f.C("q")), f.C("r")));

        // Eta: fun x => g x is g.
        ExprId expanded = a.Lam(f.N("x"), f.C("T"), a.App(f.C("g"), a.BVar(0)));
        Assert.True(f.Tc.IsDefEq(expanded, f.C("g")));
        Assert.True(f.Tc.IsDefEq(f.C("g"), expanded));
    }
}

public sealed class InferOnlyTests(ValueKernelClassGuard guard) : InferOnlyTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class InferOnlyTests_TermKernel(ValueKernelClassGuard guard) : InferOnlyTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
