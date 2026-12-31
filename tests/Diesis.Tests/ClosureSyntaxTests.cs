// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

public sealed class ClosureSyntaxTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId V(uint index) => Arena.BVar(index);

        public ExprId App(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = Arena.App(fn, arg);
            return fn;
        }
    }

    [Theory]
    [InlineData(0, false)]
    [InlineData(0, true)]
    [InlineData(1, false)]
    [InlineData(1, true)]
    [InlineData(3, false)]
    [InlineData(3, true)]
    [InlineData(2000, false)]
    [InlineData(2000, true)]
    public void A_function_proved_under_another_binder_must_capture_the_stated_variable(int size, bool wrong)
        => DriverStack.Run(() => CheckCapture(size, wrong));

    private static void CheckCapture(int size, bool wrong)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId prop = f.Prop;
        ExprId g = f.C("g"), op = f.C("op"), holds = f.C("Holds"), intro = f.C("intro");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("g"), [], f.Arrow(prop, f.Arrow(prop, prop)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("op"), [], f.Arrow(prop, prop), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Holds"), [], f.Arrow(f.Arrow(prop, prop), prop), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("intro"), [],
            a.Forall(f.N("f"), f.Arrow(prop, prop), a.App(holds, f.V(0))), null);

        // Size zero builds a shared body with two compound children.
        // Other sizes vary the length of a single application path.
        ExprId Function(uint distance)
        {
            ExprId body = f.App(g, f.V(distance), f.V(0));
            for (int i = 1; i < size; i++) body = a.App(op, body);
            if (size == 0)
                for (int i = 0; i < 18; i++) body = f.App(g, body, body);
            return a.Lam(f.N("x"), prop, body);
        }

        // theorem t : ∀ (a c : Prop), Holds (fun x => .. g a x) :=
        //   fun a c => (fun (b : Prop) => intro (fun x => .. g a x)) c
        // The wrong proof reads b, which stands for c. Its syntax id differs from
        // the stated function's, as the correct one's does.
        ExprId type = a.Forall(f.N("a"), prop, a.Forall(f.N("c"), prop, a.App(holds, Function(2))));
        ExprId under = a.Lam(f.N("b"), prop, a.App(intro, Function(wrong ? 1u : 3u)));
        ExprId value = a.Lam(f.N("a"), prop, a.Lam(f.N("c"), prop, a.App(under, f.V(0))));

        if (wrong)
            Assert.Throws<TypeCheckException>(
                () => f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("t"), [], type, value));
        else
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("t"), [], type, value);
    }
}
