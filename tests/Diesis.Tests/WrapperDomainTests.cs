// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A binder domain written as an application of a definition that returns one of its arguments
/// (<c>outParam</c>, <c>optParam</c> and the like) is equal to that argument by unfolding.
/// An argument is accepted when its type is the unwrapped one, and only then.
/// </summary>
/// <remarks>
/// The shortcut may only ever add the answer "equal", and only for a definition that the check
/// is allowed to unfold and that does return the argument at that position. Each test below
/// fails under one way of getting that wrong: unfolding a constant that returns something
/// else, picking another argument than the one returned, unfolding an opaque constant, losing
/// the dependency on earlier arguments, or mishandling the universe instance.
/// </remarks>
public abstract class WrapperDomainTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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
        public ExprId E1 { get; }
        public ExprId E2 { get; }
        public ExprId A1 { get; }
        public ExprId A2 { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");

            Type = Arena.Sort(Levels.Literal(1));
            D = Ax("D", Type);
            E1 = Ax("E1", Type);
            E2 = Ax("E2", Type);
            A1 = Ax("a1", E1);
            A2 = Ax("a2", E2);

            // wrap x := x, first x y := x, second x y := y, const x := E1.
            Def("wrap", Pi(Type, Type), Lam(Type, Arena.BVar(0)));
            Def("first", Pi(Type, Pi(Type, Type)), Lam(Type, Lam(Type, Arena.BVar(1))));
            Def("second", Pi(Type, Pi(Type, Type)), Lam(Type, Lam(Type, Arena.BVar(0))));
            Def("always", Pi(Type, Type), Lam(Type, E1));
            Tc.AddDeclaration(ConstantKind.Opaque, N("sealed"), [], Pi(Type, Type), Lam(Type, Arena.BVar(0)),
                ReducibilityKind.Opaque);

            // The same wrapper over a universe parameter.
            NameId u = N("u");
            ExprId sortU = Arena.Sort(Levels.Param(u));
            Tc.AddDeclaration(ConstantKind.Definition, N("pwrap"), [u], Pi(sortU, sortU), Lam(sortU, Arena.BVar(0)),
                ReducibilityKind.Regular);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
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

        // A consumer whose one explicit parameter has the given type.
        public ExprId Consumer(string name, ExprId domain) => Ax(name, Pi(domain, D));

        public void Accepts(ExprId consumer, params ExprId[] arguments)
            => Def("use" + Names.Count, D, App(consumer, arguments));

        public void Rejects(ExprId consumer, params ExprId[] arguments)
            => Assert.Throws<TypeCheckException>(() => Def("use" + Names.Count, D, App(consumer, arguments)));
    }

    [Fact]
    public void A_wrapped_domain_takes_an_argument_of_the_wrapped_type()
    {
        var f = NewFixture();
        ExprId consumer = f.Consumer("c", f.App(f.C("wrap"), f.E1));

        f.Accepts(consumer, f.A1);
    }

    [Fact]
    public void A_wrapped_domain_refuses_an_argument_of_another_type()
    {
        var f = NewFixture();
        ExprId consumer = f.Consumer("c", f.App(f.C("wrap"), f.E1));

        f.Rejects(consumer, f.A2);
    }

    [Fact]
    public void The_first_of_two_arguments_is_the_one_returned_by_first()
    {
        var f = NewFixture();
        ExprId consumer = f.Consumer("c", f.App(f.C("first"), f.E1, f.E2));

        f.Accepts(consumer, f.A1);
        f.Rejects(consumer, f.A2);
    }

    [Fact]
    public void The_second_of_two_arguments_is_the_one_returned_by_second()
    {
        var f = NewFixture();
        ExprId consumer = f.Consumer("c", f.App(f.C("second"), f.E1, f.E2));

        f.Accepts(consumer, f.A2);
        f.Rejects(consumer, f.A1);
    }

    [Fact]
    public void A_definition_that_returns_something_else_is_not_unwrapped()
    {
        var f = NewFixture();

        // always E2 unfolds to E1, not to its argument.
        ExprId consumer = f.Consumer("c", f.App(f.C("always"), f.E2));

        f.Accepts(consumer, f.A1);
        f.Rejects(consumer, f.A2);
    }

    [Fact]
    public void An_opaque_constant_is_never_unfolded()
    {
        var f = NewFixture();
        ExprId consumer = f.Consumer("c", f.App(f.C("sealed"), f.E1));

        f.Rejects(consumer, f.A1);
    }

    [Fact]
    public void A_wrapped_domain_follows_an_earlier_argument()
    {
        var f = NewFixture();

        // dep (T : Type) : wrap T -> D
        ExprId dep = f.Ax("dep", f.Pi(f.Type, f.Pi(f.App(f.C("wrap"), f.Arena.BVar(0)), f.D)));

        f.Accepts(dep, f.E1, f.A1);
        f.Accepts(dep, f.E2, f.A2);
        f.Rejects(dep, f.E1, f.A2);
        f.Rejects(dep, f.E2, f.A1);
    }

    [Fact]
    public void A_wrapper_over_a_universe_parameter_is_unwrapped_at_its_instance()
    {
        var f = NewFixture();
        ExprId pwrap = f.Arena.Const(f.N("pwrap"), new[] { f.Levels.Literal(2) });

        // Type is a Sort 2, so pwrap.{2} Type is Type, the type of E1.
        ExprId consumer = f.Consumer("c", f.App(pwrap, f.Type));

        f.Accepts(consumer, f.E1);
        f.Rejects(consumer, f.A1);
    }

    [Fact]
    public void The_same_wrapped_domain_is_judged_again_for_each_application()
    {
        var f = NewFixture();
        ExprId consumer = f.Consumer("c", f.App(f.C("wrap"), f.E1));

        // An accepted application leaves nothing behind that admits the next one.
        f.Accepts(consumer, f.A1);
        f.Rejects(consumer, f.A2);
        f.Accepts(consumer, f.A1);
        f.Rejects(consumer, f.A2);
    }
}

public sealed class WrapperDomainTests(ValueKernelClassGuard guard) : WrapperDomainTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class WrapperDomainTests_TermKernel(ValueKernelClassGuard guard) : WrapperDomainTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
