// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A checked constant application keeps its type with its value. Every
/// argument is still checked against its binder, whatever is remembered.
/// </summary>
public abstract class ValueJudgmentReuseTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    protected sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }
        internal ExprId Prop, Type, D, E, D1, D2, E1, F, G, Rel, Mk, Use;

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Prop = Arena.Sort(LevelArena.Zero);
            Type = Arena.Sort(Levels.Literal(1));
            D = Ax("D", Type);
            E = Ax("E", Type);
            D1 = Ax("d1", D);
            D2 = Ax("d2", D);
            E1 = Ax("e1", E);
            F = Ax("f", Pi(D, D));
            G = Ax("g", Pi(D, Pi(D, D)));
            Rel = Ax("Rel", Pi(D, Pi(D, Type)));
            // mk (a b unused : D) : Rel (g (f a) (f b)) (g b a). The plan has
            // five nodes and never reads the last argument.
            Mk = Ax("mk", Pi(D, Pi(D, Pi(D, Result(V(2), V(1))))));
            // use (x y : D) (r : Rel x y) : D
            Use = Ax("use", Pi(D, Pi(D, Pi(App(Rel, V(1), V(0)), D))));
        }

        public ExprId Result(ExprId a, ExprId b) => App(Rel, App(G, App(F, a), App(F, b)), App(G, b, a));
        public ExprId Left(ExprId a, ExprId b) => App(G, App(F, a), App(F, b));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        public ExprId Ax(string name, ExprId type, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), lparams, type, null);
            return Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }

        public ExprId Def(string name, ExprId type, ExprId value)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
            return Arena.Const(N(name), ReadOnlySpan<LevelId>.Empty);
        }

        public void Accepts(ExprId type, ExprId value, params NameId[] lparams)
            => Tc.AddDeclaration(ConstantKind.Definition, N("ok" + Names.Count), lparams, type, value);

        public void Rejects(ExprId type, ExprId value, params NameId[] lparams)
            => Assert.Throws<TypeCheckException>(() =>
                Tc.AddDeclaration(ConstantKind.Definition, N("bad" + Names.Count), lparams, type, value));
    }

    protected Fixture New() => new(UseValueChecker);

    // Enough uses to compile the plan of mk's result and then to find it.
    protected static void Warm(Fixture f)
    {
        for (uint i = 0; i < 4; i++)
            f.Accepts(f.Pi(f.D, f.Pi(f.D, f.D)), f.Lam(f.D, f.Lam(f.D, f.App(f.Use,
                f.Left(f.V(1), f.V(0)), f.App(f.G, f.V(0), f.V(1)),
                f.App(f.Mk, f.V(1), f.V(0), f.V(i & 1))))));
    }

    [Fact]
    public void A_remembered_result_ignores_only_the_registers_it_does_not_read()
    {
        Fixture f = New();
        Warm(f);
        ExprId type = f.Pi(f.D, f.Pi(f.D, f.D));
        ExprId Body(ExprId a, ExprId b, ExprId unused) => f.Lam(f.D, f.Lam(f.D, f.App(f.Use,
            f.Left(f.V(1), f.V(0)), f.App(f.G, f.V(0), f.V(1)), f.App(f.Mk, a, b, unused))));

        f.Accepts(type, Body(f.V(1), f.V(0), f.D1));
        f.Accepts(type, Body(f.V(1), f.V(0), f.D2));
        // Each register that is read separates the results.
        f.Rejects(type, Body(f.V(0), f.V(1), f.D1));
        f.Rejects(type, Body(f.V(1), f.V(1), f.D1));
        f.Rejects(type, Body(f.D1, f.V(0), f.D1));
        f.Accepts(type, Body(f.V(1), f.V(0), f.D1));
    }

    [Fact]
    public void An_unread_argument_is_still_checked_after_the_result_is_remembered()
    {
        Fixture f = New();
        Warm(f);
        ExprId type = f.Pi(f.D, f.Pi(f.D, f.D));
        ExprId Body(ExprId unused) => f.Lam(f.D, f.Lam(f.D, f.App(f.Use,
            f.Left(f.V(1), f.V(0)), f.App(f.G, f.V(0), f.V(1)), f.App(f.Mk, f.V(1), f.V(0), unused))));
        f.Accepts(type, Body(f.App(f.F, f.V(0))));
        f.Rejects(type, Body(f.E1));
        f.Rejects(type, Body(f.App(f.F, f.E1)));
        f.Rejects(type, Body(f.F));
        f.Accepts(type, Body(f.App(f.F, f.V(0))));
    }

    [Fact]
    public void A_value_with_a_known_type_does_not_excuse_another_term_with_that_value()
    {
        Fixture f = New();
        // (fun (x : D) => d1) t evaluates to d1 whether or not t : D.
        ExprId constant = f.Lam(f.D, f.D1);
        ExprId tag = f.Ax("tag", f.Pi(f.D, f.Type));
        ExprId make = f.Ax("make", f.Pi(f.D, f.App(tag, f.V(0))));
        ExprId take = f.Ax("take", f.Pi(f.D, f.Pi(f.App(tag, f.V(0)), f.D)));
        ExprId type = f.Pi(f.D, f.D);
        ExprId Body(ExprId t) => f.Lam(f.D, f.App(take,
            f.App(f.G, f.V(0), f.App(constant, t)), f.App(make, f.App(f.G, f.V(0), f.D1))));
        f.Accepts(type, f.Lam(f.D, f.App(take, f.App(f.G, f.V(0), f.D1), f.App(make, f.App(f.G, f.V(0), f.D1)))));
        f.Accepts(type, Body(f.V(0)));
        f.Accepts(type, Body(f.D2));
        f.Rejects(type, Body(f.E1));
        f.Rejects(type, Body(f.App(f.F, f.E1)));
    }

    [Fact]
    public void Demanded_applications_keep_their_own_types()
    {
        Fixture f = New();
        // fam : D → Type, elt (x : D) : fam (g x x)
        ExprId fam = f.Ax("fam", f.Pi(f.D, f.Type));
        ExprId elt = f.Ax("elt", f.Pi(f.D, f.App(fam, f.App(f.G, f.V(0), f.App(f.F, f.App(f.F, f.V(0)))))));
        ExprId on = f.Ax("on", f.Pi(f.D, f.Pi(f.App(fam, f.V(0)), f.Type)));
        ExprId at = f.Ax("at", f.Pi(f.D, f.Pi(f.App(fam, f.V(0)), f.D)));
        ExprId Index(ExprId x) => f.App(f.G, x, f.App(f.F, f.App(f.F, x)));
        for (int i = 0; i < 4; i++)
        {
            f.Accepts(f.Pi(f.D, f.Type), f.Lam(f.D, f.App(on, Index(f.V(0)), f.App(elt, f.V(0)))));
            f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(at, Index(f.V(0)), f.App(elt, f.V(0)))));
            f.Rejects(f.Pi(f.D, f.Type), f.Lam(f.D, f.App(on, Index(f.V(0)), f.App(elt, f.D1))));
            f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(at, Index(f.D2), f.App(elt, f.V(0)))));
        }
    }

    [Fact]
    public void Remembered_results_separate_universe_arguments()
    {
        Fixture f = New();
        NameId u = f.N("u");
        ExprId sortU = f.Arena.Sort(f.Levels.Param(u));
        // Box.{u} (A : Sort u) : Type, pair.{u} (A : Sort u) : Box (Box A → Box A)
        ExprId boxU = f.Ax("Box", f.Pi(sortU, f.Type), u);
        ExprId Box(LevelId level, ExprId a) => f.App(f.Arena.Const(f.N("Box"), [level]), a);
        LevelId one = f.Levels.Literal(1);
        ExprId Shape(LevelId level, ExprId a) => Box(one, f.Pi(Box(level, a), Box(one, Box(level, a))));
        f.Ax("pair", f.Pi(sortU, Box(one, f.Pi(f.App(boxU, f.V(0)), Box(one, f.App(boxU, f.V(1)))))), u);
        ExprId Pair(LevelId level, ExprId a) => f.App(f.Arena.Const(f.N("pair"), [level]), a);
        ExprId p = f.Ax("p", f.Prop);
        for (int i = 0; i < 4; i++)
        {
            f.Accepts(Shape(one, f.D), Pair(one, f.D));
            f.Accepts(Shape(LevelArena.Zero, p), Pair(LevelArena.Zero, p));
            f.Rejects(Shape(LevelArena.Zero, p), Pair(one, f.D));
            f.Rejects(Shape(one, f.D), Pair(one, p));
        }
        // The level parameter must be declared by the declaration that uses it.
        f.Accepts(f.Pi(sortU, f.Type), f.Lam(sortU, Box(f.Levels.Param(u), f.V(0))), u);
        f.Rejects(f.Pi(f.Type, f.Type), f.Lam(f.Type, Box(f.Levels.Param(u), f.V(0))));
    }

    [Fact]
    public void More_reads_than_a_key_holds_are_not_confused()
    {
        Fixture f = New();
        // Nine arguments, all read: r9 (x1 .. x9) : Rel (g x1 (g x2 ... x8)) x9
        ExprId type = f.V(1);
        for (uint i = 2; i < 9; i++) type = f.App(f.G, f.V(i), type);
        type = f.App(f.Rel, type, f.V(0));
        for (int i = 0; i < 9; i++) type = f.Pi(f.D, type);
        ExprId r9 = f.Ax("r9", type);
        ExprId Nest(ExprId[] x)
        {
            ExprId t = x[7];
            for (int i = 6; i >= 0; i--) t = f.App(f.G, x[i], t);
            return t;
        }
        var args = new ExprId[9];
        for (int i = 0; i < 9; i++) args[i] = i % 2 == 0 ? f.V(0) : f.D1;
        for (int round = 0; round < 3; round++)
            f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(f.Use, Nest(args), args[8], f.App(r9, args))));
        for (int i = 0; i < 9; i++)
        {
            var other = (ExprId[])args.Clone();
            other[i] = f.D2;
            f.Rejects(f.Pi(f.D, f.D), f.Lam(f.D, f.App(f.Use, Nest(args), args[8], f.App(r9, other))));
            f.Accepts(f.Pi(f.D, f.D), f.Lam(f.D, f.App(f.Use, Nest(other), other[8], f.App(r9, other))));
        }
    }
}

public sealed class ValueJudgmentReuseTests(ValueKernelClassGuard guard) : ValueJudgmentReuseTestsBase(guard)
{
    protected override bool UseValueChecker => true;

    [Fact]
    public void Withdrawing_a_constant_ends_what_was_remembered_through_it()
    {
        Fixture f = New();
        Warm(f);
        ExprId local = f.Def("local", f.D, f.App(f.F, f.D1));
        ExprId type = f.Pi(f.D, f.D);
        ExprId body = f.Lam(f.D, f.App(f.Use, f.Left(local, f.V(0)), f.App(f.G, f.V(0), local),
            f.App(f.Mk, local, f.V(0), local)));
        f.Accepts(type, body);
        f.Env.Withdraw(f.N("local"));
        Assert.ThrowsAny<Exception>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("gone"), [], type, body));
        // The same name now stands for a term of another type.
        f.Def("local", f.E, f.E1);
        f.Rejects(type, body);
        Warm(f);
    }
}

public sealed class ValueJudgmentReuseTests_TermKernel(ValueKernelClassGuard guard) : ValueJudgmentReuseTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
