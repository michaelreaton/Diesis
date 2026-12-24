// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Ref;
using Xunit;

namespace Diesis.Tests;

public abstract class MutualInductiveTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    private Fixture NewFixture() => new(UseValueChecker);

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = useValueChecker };
        }

        public NameId N(string name) => Names.FromParts(name);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string name) => Arena.Const(N(name), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId name) => Arena.Const(name, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId Apply(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = Arena.App(fn, arg);
            return fn;
        }

        public RecursorMeta[] AddEvenOdd()
        {
            ExprId even = C("Even");
            ExprId odd = C("Odd");
            return Tc.AddInductiveFamily(
            [
                new InductiveDecl(N("Even"), [], Type0, 0, 0,
                [
                    new ConstructorDecl(Sub("Even", "zero"), even),
                    new ConstructorDecl(Sub("Even", "succ"), Arrow(odd, even)),
                ]),
                new InductiveDecl(N("Odd"), [], Type0, 0, 0,
                [new ConstructorDecl(Sub("Odd", "succ"), Arrow(even, odd))]),
            ],
            [Sub("Even", "rec"), Sub("Odd", "rec")]);
        }
    }

    [Fact]
    public void Even_odd_generates_shared_motives_and_global_minors()
    {
        var f = NewFixture();
        RecursorMeta[] recursors = f.AddEvenOdd();

        Assert.Equal(2, recursors.Length);
        Assert.All(recursors, rec =>
        {
            Assert.Equal(2u, rec.NumMotives);
            Assert.Equal(3u, rec.NumMinors);
            Assert.Equal(6, rec.Arity);
        });

        Assert.Equal(f.Sub("Even", "rec"), recursors[0].Name);
        Assert.Equal(f.Sub("Odd", "rec"), recursors[1].Name);
        var cases = recursors[0].MutualCases ?? throw new InvalidOperationException("mutual cases missing");
        Assert.True(cases.ContainsKey(f.Sub("Even", "succ").Value));
        Assert.Equal(1u, cases[f.Sub("Even", "succ").Value].MinorIndex);
        Assert.Equal([f.Sub("Odd", "rec")],
            cases[f.Sub("Even", "succ").Value].TargetRecursors);
    }

    [Fact]
    public void Cross_member_iota_uses_the_target_members_recursor()
    {
        var f = NewFixture();
        f.AddEvenOdd();
        ExprArena a = f.Arena;
        ExprId even = f.C("Even");
        ExprId odd = f.C("Odd");
        ExprId zero = f.C(f.Sub("Even", "zero"));
        ExprId oddSucc = f.Apply(f.C(f.Sub("Odd", "succ")), zero);
        ExprId value = f.Apply(f.C(f.Sub("Even", "succ")), oddSucc);

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("ME"), [], a.Forall(f.N("x"), even, f.Type0), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("MO"), [], a.Forall(f.N("x"), odd, f.Type0), null);
        ExprId me = f.C("ME");
        ExprId mo = f.C("MO");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("ez"), [], a.App(me, zero), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("es"), [],
            a.Forall(f.N("o"), odd, a.Forall(f.N("ih"), a.App(mo, a.BVar(0)),
                a.App(me, f.Apply(f.C(f.Sub("Even", "succ")), a.BVar(1))))), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("os"), [],
            a.Forall(f.N("e"), even, a.Forall(f.N("ih"), a.App(me, a.BVar(0)),
                a.App(mo, f.Apply(f.C(f.Sub("Odd", "succ")), a.BVar(1))))), null);

        ExprId evenRec = a.Const(f.Sub("Even", "rec"), [f.Levels.Literal(1)]);
        ExprId oddRec = a.Const(f.Sub("Odd", "rec"), [f.Levels.Literal(1)]);
        ExprId applied = f.Apply(evenRec, me, mo, f.C("ez"), f.C("es"), f.C("os"), value);
        ExprId expectedIh = f.Apply(oddRec, me, mo, f.C("ez"), f.C("es"), f.C("os"), oddSucc);
        ExprId expected = f.Apply(f.C("es"), oddSucc, expectedIh);

        Assert.Equal(expected, f.Tc.Whnf(applied));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(applied), a.App(me, value)));
    }

    [Fact]
    public void Reference_iota_matches_optimized_cross_member_reduction()
    {
        var f = NewFixture();
        f.AddEvenOdd();
        ExprArena a = f.Arena;
        ExprId even = f.C("Even");
        ExprId odd = f.C("Odd");
        ExprId zero = f.C(f.Sub("Even", "zero"));
        ExprId oddSucc = f.Apply(f.C(f.Sub("Odd", "succ")), zero);
        ExprId value = f.Apply(f.C(f.Sub("Even", "succ")), oddSucc);

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("ME"), [], a.Forall(f.N("x"), even, f.Type0), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("MO"), [], a.Forall(f.N("x"), odd, f.Type0), null);
        ExprId me = f.C("ME");
        ExprId mo = f.C("MO");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("ez"), [], a.App(me, zero), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("es"), [],
            a.Forall(f.N("o"), odd, a.Forall(f.N("ih"), a.App(mo, a.BVar(0)),
                a.App(me, f.Apply(f.C(f.Sub("Even", "succ")), a.BVar(1))))), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("os"), [],
            a.Forall(f.N("e"), even, a.Forall(f.N("ih"), a.App(me, a.BVar(0)),
                a.App(mo, f.Apply(f.C(f.Sub("Odd", "succ")), a.BVar(1))))), null);

        ExprId evenRec = a.Const(f.Sub("Even", "rec"), [f.Levels.Literal(1)]);
        ExprId applied = f.Apply(evenRec, me, mo, f.C("ez"), f.C("es"), f.C("os"), value);
        var reference = new RefChecker(f.Env, a, f.Tc);
        reference.ResetFuel();

        Assert.Equal(f.Tc.Whnf(applied), reference.Whnf(applied));
    }

    [Fact]
    public void Contravariant_mutual_member_is_rejected()
    {
        var f = NewFixture();
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("A", "bad"), f.Arrow(f.Arrow(f.C("B"), f.C("A")), f.C("A")))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0, []),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, ex.Code);
    }

    [Fact]
    public void Constructor_must_conclude_in_its_declared_member()
    {
        var f = NewFixture();
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("A", "wrong"), f.C("B"))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0, []),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]));
        Assert.Equal(InductiveErrorCode.BadConclusion, ex.Code);
    }

    [Fact]
    public void Mutual_members_must_share_parameter_count()
    {
        var f = NewFixture();
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0, []),
            new InductiveDecl(f.N("B"), [], type: f.Arena.Forall(f.N("x"), f.Type0, f.Type0),
                numParams: 1, numIndices: 0, ctors: []),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]));
        Assert.Equal(InductiveErrorCode.ParameterMismatch, ex.Code);
    }

    [Fact]
    public void Mutual_members_must_share_parameter_domains()
    {
        var f = NewFixture();
        ExprId aType = f.Arena.Forall(f.N("x"), f.Type0, f.Type0);
        ExprId bType = f.Arena.Forall(f.N("x"), f.Arena.Sort(f.Levels.Literal(2)), f.Type0);
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], aType, 1, 0, []),
            new InductiveDecl(f.N("B"), [], bType, 1, 0, []),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]));
        Assert.Equal(InductiveErrorCode.ParameterMismatch, ex.Code);
    }

    [Fact]
    public void Mutual_members_must_share_level_parameter_ordering()
    {
        var f = NewFixture();
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [f.N("u")], f.Type0, 0, 0, []),
            new InductiveDecl(f.N("B"), [f.N("v")], f.Type0, 0, 0, []),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]));
        Assert.Equal(InductiveErrorCode.ParameterMismatch, ex.Code);
    }

    [Fact]
    public void Dependent_index_domains_are_rebased_to_the_shared_parameters()
    {
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Bool"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("true"), [], f.C("Bool"), null);

        ExprId familyParameterType = f.Arena.Forall(f.N("b"), f.C("Bool"), f.Type0);
        ExprId memberType = f.Arena.Forall(f.N("F"), familyParameterType,
            f.Arena.Forall(f.N("x"),
                f.Arena.App(f.Arena.BVar(0), f.C("true")),
                f.Type0));

        RecursorMeta[] recursors = f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], memberType, 1, 1, []),
            new InductiveDecl(f.N("B"), [], memberType, 1, 1, []),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]);

        Assert.Equal(2, recursors.Length);
        Assert.All(recursors, rec => Assert.Equal(1u, rec.NumIndices));
    }

    [Fact]
    public void Mutual_members_with_mixed_result_universes_are_rejected()
    {
        var f = NewFixture();
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Arena.Sort(LevelArena.Zero), 0, 0, []),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0, []),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]));
        Assert.Equal(InductiveErrorCode.BadElimination, ex.Code);
    }

    [Fact]
    public void Nested_mutual_occurrence_is_rejected()
    {
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Box"), [],
            f.Arena.Forall(f.N("x"), f.Type0, f.Type0), null);
        ExprId boxedA = f.Arena.App(f.C("Box"), f.C("A"));
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("A", "box"), f.Arrow(boxedA, f.C("A")))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0, []),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, ex.Code);
    }
}

public sealed class MutualInductiveTests(ValueKernelClassGuard guard) : MutualInductiveTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class MutualInductiveTests_TermKernel(ValueKernelClassGuard guard) : MutualInductiveTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
