// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// An application whose value a later binder reads is checked and then evaluated. The check
/// may keep the value it has already built, so the evaluation need not walk the spine again.
/// </summary>
/// <remarks>
/// The kept value must be exactly the one evaluation would give. Each test below fails under
/// one way of getting that wrong: leaving out an argument the type of the application does
/// not mention, keeping the value of another application with the same head or prefix, or
/// keeping a value for a check that failed. The cases cover a closed application, one under a
/// binder, a head whose type must be unfolded first, a local function as the head, and a let.
/// </remarks>
public abstract class DemandedValueTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    protected Fixture NewFixture() => new(UseValueChecker);

    protected sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }

        public ExprId Type { get; }
        public ExprId D { get; }
        public ExprId D1 { get; }
        public ExprId D2 { get; }
        public ExprId E1 { get; }
        public ExprId E2 { get; }

        // use (T : Type) (x : T) : D
        public ExprId Use { get; }

        // tag (n : D) : Type, where the result does not mention n.
        public ExprId Tag { get; }

        // mkTag (n : D) : tag n
        public ExprId MkTag { get; }

        // pair (A B : Type) : Type and mk (A B : Type) (a : A) (b : B) : pair A B
        public ExprId Pair { get; }
        public ExprId Mk { get; }
        public ExprId A1 { get; }
        public ExprId A2 { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");

            Type = Arena.Sort(Levels.Literal(1));
            D = Ax("D", Type);
            D1 = Ax("d1", D);
            D2 = Ax("d2", D);
            E1 = Ax("E1", Type);
            E2 = Ax("E2", Type);
            A1 = Ax("a1", E1);
            A2 = Ax("a2", E2);

            Use = Ax("use", Pi(Type, Pi(V(0), D)));
            Tag = Ax("tag", Pi(D, Type));
            MkTag = Ax("mkTag", Pi(D, App(Tag, V(0))));
            Pair = Ax("pair", Pi(Type, Pi(Type, Type)));
            Mk = Ax("mk", Pi(Type, Pi(Type, Pi(V(1), Pi(V(1), App(Pair, V(3), V(2)))))));
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId Let(ExprId type, ExprId value, ExprId body) => Arena.Let(N("x"), type, value, body);
        public ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        public ExprId Ax(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        public ExprId Def(string name, ExprId type, ExprId value)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
            return C(name);
        }

        public void Accepts(ExprId type, ExprId value) => Def("t" + Names.Count, type, value);

        public void Rejects(ExprId type, ExprId value)
            => Assert.Throws<TypeCheckException>(() => Def("t" + Names.Count, type, value));
    }

    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(5)]
    [InlineData(6)]
    [InlineData(8)]
    [InlineData(9)]
    [InlineData(32)]
    [InlineData(33)]
    public void Local_group_rechecks_each_changed_domain(int length)
    {
        var f = NewFixture();
        ExprId join = f.Ax("join", f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId Signature(int different)
        {
            ExprId t = f.D;
            for (int i = length - 1; i >= 0; --i)
                t = f.Pi(i == different ? f.E1 : f.D, t);
            return t;
        }
        ExprId Apply(ExprId head)
        {
            for (int i = 0; i < length; ++i)
                head = f.App(head, f.V(0));
            return head;
        }
        ExprId left = Apply(f.Ax("left", Signature(-1)));
        ExprId Test(ExprId right) => f.Lam(f.D, f.App(join, left, Apply(right)));
        ExprId claim = f.Pi(f.D, f.D);
        f.Accepts(claim, Test(f.Ax("right", Signature(-1))));
        for (int i = 0; i < length; ++i)
            f.Rejects(claim, Test(f.Ax("wrong" + i, Signature(i))));
    }

    [Fact]
    public void Local_group_preserves_dependent_registers_and_checks_the_suffix()
    {
        var f = NewFixture();
        // Under A B (x : A) (y : B), both functions start with A B.
        ExprId a = f.V(3), b = f.V(2), x = f.V(1), y = f.V(0);
        ExprId take = f.Ax("take", f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.V(1), f.Pi(f.V(1), f.D)))));
        ExprId flip = f.Ax("flip", f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.V(0), f.Pi(f.V(2), f.D)))));
        ExprId join = f.Ax("join", f.Pi(f.D, f.Pi(f.D, f.D)));
        ExprId claim = f.Pi(f.Type, f.Pi(f.Type, f.Pi(f.V(1), f.Pi(f.V(1), f.D))));
        ExprId Bind(ExprId t) => f.Lam(f.Type, f.Lam(f.Type, f.Lam(f.V(1), f.Lam(f.V(1), t))));
        ExprId left = f.App(take, a, b, x, y);
        ExprId Pair(ExprId last) => Bind(f.App(join, left, last));
        f.Accepts(claim, Pair(f.App(flip, a, b, y, x)));
        f.Rejects(claim, Pair(f.App(flip, a, b, x, y)));
        f.Rejects(claim, Pair(f.App(take, a, b, x, x)));
        f.Rejects(claim, Pair(f.App(take, a, b, y, y)));
    }

    [Fact]
    public void Local_group_materializes_arguments_after_an_erased_use()
    {
        var f = NewFixture();
        ExprId op = f.Ax("op", f.Pi(f.D, f.Pi(f.D, f.Pi(f.D, f.D))));
        ExprId tagAfter = f.Ax("after", f.Pi(f.D, f.Pi(f.D, f.App(f.Tag, f.V(0)))));
        ExprId x = f.V(1), y = f.V(0);
        ExprId First(ExprId t) => f.App(op, x, y, t);
        ExprId left = First(x), right = First(y);
        ExprId proof = f.Lam(f.D, f.Lam(f.D, f.App(tagAfter, left, right)));
        ExprId Claim(ExprId t) => f.Pi(f.D, f.Pi(f.D, f.App(f.Tag, t)));
        f.Accepts(Claim(right), proof);
        f.Rejects(Claim(left), proof);
    }

    [Fact]
    public void A_closed_type_argument_keeps_an_argument_its_own_type_ignores()
    {
        var f = NewFixture();
        ExprId tag1 = f.App(f.Tag, f.D1);

        f.Accepts(f.D, f.App(f.Use, tag1, f.App(f.MkTag, f.D1)));
        f.Rejects(f.D, f.App(f.Use, tag1, f.App(f.MkTag, f.D2)));
        f.Rejects(f.D, f.App(f.Use, f.App(f.Tag, f.D2), f.App(f.MkTag, f.D1)));
        f.Accepts(f.D, f.App(f.Use, f.App(f.Tag, f.D2), f.App(f.MkTag, f.D2)));
    }

    [Fact]
    public void A_rejected_closed_argument_is_judged_again()
    {
        var f = NewFixture();

        // use (tag (mkTag d1)) is ill typed: tag expects a D.
        ExprId bad = f.App(f.Tag, f.App(f.MkTag, f.D1));
        f.Rejects(f.D, f.App(f.Use, bad, f.App(f.MkTag, f.D1)));
        f.Rejects(f.D, f.App(f.Use, bad, f.App(f.MkTag, f.D1)));
        f.Accepts(f.D, f.App(f.Use, f.App(f.Tag, f.D1), f.App(f.MkTag, f.D1)));
    }

    [Fact]
    public void Closed_applications_with_a_shared_prefix_keep_their_own_values()
    {
        var f = NewFixture();
        ExprId p12 = f.App(f.Pair, f.E1, f.E2);
        ExprId p11 = f.App(f.Pair, f.E1, f.E1);
        ExprId m12 = f.App(f.Mk, f.E1, f.E2, f.A1, f.A2);
        ExprId m11 = f.App(f.Mk, f.E1, f.E1, f.A1, f.A1);

        f.Accepts(f.D, f.App(f.Use, p12, m12));
        f.Rejects(f.D, f.App(f.Use, p11, m12));
        f.Accepts(f.D, f.App(f.Use, p11, m11));
        f.Rejects(f.D, f.App(f.Use, p12, m11));
    }

    [Fact]
    public void A_value_evaluated_before_its_check_is_reused_correctly()
    {
        var f = NewFixture();
        ExprId tag1 = f.App(f.Tag, f.D1);

        // The declared type evaluates tag d1 before the value checks it as an argument.
        f.Accepts(tag1, f.App(f.MkTag, f.D1));
        f.Accepts(f.D, f.App(f.Use, tag1, f.App(f.MkTag, f.D1)));
        f.Rejects(f.D, f.App(f.Use, tag1, f.App(f.MkTag, f.D2)));
    }

    [Fact]
    public void An_open_type_argument_keeps_an_argument_its_own_type_ignores()
    {
        var f = NewFixture();
        ExprId fnType = f.Pi(f.D, f.D);

        // fun y => use (tag y) (mkTag y), against mkTag d1 or a swapped binder.
        f.Accepts(fnType, f.Lam(f.D, f.App(f.Use, f.App(f.Tag, f.V(0)), f.App(f.MkTag, f.V(0)))));
        f.Rejects(fnType, f.Lam(f.D, f.App(f.Use, f.App(f.Tag, f.V(0)), f.App(f.MkTag, f.D1))));

        ExprId twoType = f.Pi(f.D, f.Pi(f.D, f.D));
        f.Accepts(twoType, f.Lam(f.D, f.Lam(f.D, f.App(f.Use, f.App(f.Tag, f.V(1)), f.App(f.MkTag, f.V(1))))));
        f.Rejects(twoType, f.Lam(f.D, f.Lam(f.D, f.App(f.Use, f.App(f.Tag, f.V(1)), f.App(f.MkTag, f.V(0))))));
    }

    [Fact]
    public void A_head_whose_type_unfolds_keeps_the_right_argument_values()
    {
        var f = NewFixture();

        // Arrow := (T : Type) -> T -> D, and k : Arrow. The telescope of k is not syntactic.
        ExprId arrow = f.Def("Arrow", f.Arena.Sort(f.Levels.Literal(2)), f.Pi(f.Type, f.Pi(f.V(0), f.D)));
        ExprId k = f.Ax("k", arrow);

        f.Accepts(f.D, f.App(k, f.App(f.Tag, f.D1), f.App(f.MkTag, f.D1)));
        f.Rejects(f.D, f.App(k, f.App(f.Tag, f.D1), f.App(f.MkTag, f.D2)));

        ExprId fnType = f.Pi(f.D, f.D);
        f.Accepts(fnType, f.Lam(f.D, f.App(k, f.App(f.Tag, f.V(0)), f.App(f.MkTag, f.V(0)))));
        f.Rejects(fnType, f.Lam(f.D, f.App(k, f.App(f.Tag, f.V(0)), f.App(f.MkTag, f.D2))));
    }

    [Fact]
    public void A_local_function_head_keeps_the_right_argument_values()
    {
        var f = NewFixture();
        ExprId hType = f.Pi(f.Type, f.Pi(f.V(0), f.D));
        ExprId type = f.Pi(hType, f.Pi(f.D, f.D));

        // fun h y => h (tag y) (mkTag y), against mkTag d1.
        f.Accepts(type, f.Lam(hType, f.Lam(f.D, f.App(f.V(1), f.App(f.Tag, f.V(0)), f.App(f.MkTag, f.V(0))))));
        f.Rejects(type, f.Lam(hType, f.Lam(f.D, f.App(f.V(1), f.App(f.Tag, f.V(0)), f.App(f.MkTag, f.D1)))));
        f.Accepts(f.Pi(hType, f.D), f.Lam(hType, f.App(f.V(0), f.App(f.Tag, f.D2), f.App(f.MkTag, f.D2))));
        f.Rejects(f.Pi(hType, f.D), f.Lam(hType, f.App(f.V(0), f.App(f.Tag, f.D2), f.App(f.MkTag, f.D1))));
    }

    [Fact]
    public void A_let_bound_application_keeps_an_argument_its_own_type_ignores()
    {
        var f = NewFixture();

        // let T : Type := tag d1; use T (mkTag d1)
        f.Accepts(f.D, f.Let(f.Type, f.App(f.Tag, f.D1), f.App(f.Use, f.V(0), f.App(f.MkTag, f.D1))));
        f.Rejects(f.D, f.Let(f.Type, f.App(f.Tag, f.D1), f.App(f.Use, f.V(0), f.App(f.MkTag, f.D2))));

        // fun y => let T : Type := tag y; use T (mkTag y)
        ExprId fnType = f.Pi(f.D, f.D);
        f.Accepts(fnType, f.Lam(f.D, f.Let(f.Type, f.App(f.Tag, f.V(0)), f.App(f.Use, f.V(0), f.App(f.MkTag, f.V(1))))));
        f.Rejects(fnType, f.Lam(f.D, f.Let(f.Type, f.App(f.Tag, f.V(0)), f.App(f.Use, f.V(0), f.App(f.MkTag, f.D1)))));

        // A let value of the wrong type is still refused.
        f.Rejects(f.D, f.Let(f.D, f.App(f.Tag, f.D1), f.App(f.Use, f.App(f.Tag, f.D1), f.App(f.MkTag, f.D1))));
    }

    [Fact]
    public void A_dependent_domain_built_from_a_checked_application_is_its_value()
    {
        var f = NewFixture();

        // (T : pair E1 E2) -> D needs the value of pair E1 E2 as a binder domain.
        ExprId p12 = f.App(f.Pair, f.E1, f.E2);
        ExprId m12 = f.App(f.Mk, f.E1, f.E2, f.A1, f.A2);
        ExprId m21 = f.App(f.Mk, f.E2, f.E1, f.A2, f.A1);
        ExprId consumer = f.Ax("consumer", f.Pi(p12, f.D));

        f.Accepts(f.Pi(p12, f.D), f.Lam(p12, f.App(consumer, f.V(0))));
        f.Accepts(f.D, f.App(consumer, m12));
        f.Rejects(f.D, f.App(consumer, m21));
        f.Rejects(f.Pi(f.App(f.Pair, f.E2, f.E1), f.D), f.Lam(f.App(f.Pair, f.E2, f.E1), f.App(consumer, f.V(0))));
    }
}

public sealed class DemandedValueTests(ValueKernelClassGuard guard) : DemandedValueTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}
