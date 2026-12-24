// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A checked run of leading arguments is remembered and skipped by the next application under
/// the same bindings. Every position of a long telescope must still be checked when it differs,
/// in the remembered run and past its end.
/// </summary>
public sealed class Round29ArgumentPrefixTests
{
    private const int Parameters = 22;

    private sealed class World
    {
        private int _declarations;
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }
        public ExprId Type { get; }

        public World()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = Names.FromParts("motive_u");
            Type = Arena.Sort(Levels.Literal(1));
            Axiom("A", Type);
            Axiom("B", Type);
            Axiom("pair", Pi(C("A"), Pi(C("A"), C("A"))));
        }

        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId C(string name) => Arena.Const(Names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(Names.FromParts("x"), domain, body);

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, Names.FromParts(name), [], type, null);

        // name : (p0 ... p21) -> A, where parameter `odd` alone has type B.
        public void Function(string name, int odd)
        {
            ExprId type = C("A");
            for (int i = Parameters - 1; i >= 0; i--) type = Pi(i == odd ? C("B") : C("A"), type);
            Axiom(name, type);
        }

        // Under (a : A) (b : B): every argument is a, except b at `wrong`.
        public ExprId Call(string name, int wrong)
        {
            ExprId f = C(name);
            for (int i = 0; i < Parameters; i++) f = Arena.App(f, i == wrong ? V(0) : V(1));
            return f;
        }

        public void Define(ExprId body)
            => Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("case" + _declarations++), [],
                Pi(C("A"), Pi(C("B"), C("A"))), Lam(C("A"), Lam(C("B"), body)));

        public ExprId Both(ExprId first, ExprId second)
            => Arena.App(Arena.App(C("pair"), first), second);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_later_application_is_rejected_at_each_differing_argument(bool ceiling)
    {
        var w = new World();
        w.Function("g", -1);
        if (ceiling) w.Tc.MaxTraverseStepsPerDeclaration = 1_000_000;
        ExprId good = w.Call("g", -1);
        w.Define(w.Both(good, good));
        for (int k = 0; k < Parameters; k++)
        {
            ExprId bad = w.Call("g", k);
            Assert.Throws<TypeCheckException>(() => w.Define(w.Both(good, bad)));
            // The rejected run must not have been remembered.
            Assert.Throws<TypeCheckException>(() => w.Define(w.Both(bad, good)));
        }
        w.Define(w.Both(good, good));
    }

    [Fact]
    public void Another_function_shares_only_the_parameters_it_shares()
    {
        for (int k = 2; k < Parameters; k++)
        {
            var w = new World();
            w.Function("g", -1);
            w.Function("h", k);
            ExprId good = w.Call("g", -1);
            // The same leading arguments, with a parameter of another type at position k.
            Assert.Throws<TypeCheckException>(() => w.Define(w.Both(good, w.Call("h", -1))));
            w.Define(w.Both(good, w.Call("h", k)));
        }
    }

    [Fact]
    public void The_same_arguments_under_other_bindings_are_checked_again()
    {
        var w = new World();
        w.Function("g", -1);
        w.Axiom("consume", w.Pi(w.Pi(w.C("A"), w.C("A")), w.Pi(w.Pi(w.C("B"), w.C("A")), w.C("A"))));
        ExprId call = w.C("g");
        // Argument 12 is the innermost binder: an A in the first lambda, a B in the second.
        for (int i = 0; i < Parameters; i++) call = w.Arena.App(call, i == 12 ? w.V(0) : w.V(2));
        ExprId both = w.Arena.App(w.Arena.App(w.C("consume"), w.Lam(w.C("A"), call)), w.Lam(w.C("B"), call));
        Assert.Throws<TypeCheckException>(() => w.Define(both));
        Assert.Throws<TypeCheckException>(() => w.Define(both));
    }
}
#endif
