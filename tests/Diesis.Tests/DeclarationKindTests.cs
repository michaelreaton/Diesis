// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// No inductive type, constructor, recursor or quotient constant enters the environment as a
/// bare declaration: only as part of a checked family, or through the quotient's own check.
/// </summary>
/// <remarks>
/// <see cref="TypeChecker.AddDeclaration"/> took every kind. A bare constructor
/// <c>hole : ∀ P : Prop, P</c> was admitted without any check of a family, and
/// <c>theorem oops : ∀ P : Prop, P := hole</c> after it with nothing in its axiom closure. The
/// reader declares families only as families, so a caller of the library could do this and a
/// file could not.
/// </remarks>
public sealed class DeclarationKindTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
        }

        public NameId N(string s) => Names.FromParts(s);

        /// <summary><c>∀ P : Prop, P</c></summary>
        public ExprId Absurd => Arena.Forall(N("P"), Arena.Sort(LevelArena.Zero), Arena.BVar(0));
    }

    [Theory]
    [InlineData(ConstantKind.Inductive, true)]
    [InlineData(ConstantKind.Inductive, false)]
    [InlineData(ConstantKind.Constructor, true)]
    [InlineData(ConstantKind.Constructor, false)]
    [InlineData(ConstantKind.Recursor, true)]
    [InlineData(ConstantKind.Recursor, false)]
    [InlineData(ConstantKind.Quot, true)]
    [InlineData(ConstantKind.Quot, false)]
    public void A_bare_constant_of_a_derived_kind_is_not_declared(ConstantKind kind, bool useValueChecker)
    {
        var w = new World(useValueChecker);

        Assert.Throws<ArgumentOutOfRangeException>(() =>
            w.Tc.AddDeclaration(kind, w.N("hole"), [], w.Absurd, null));
        Assert.Null(w.Env.Find(w.N("hole")));
    }

    /// <summary>
    /// There are four quotient constants. A number that is none of them was taken for
    /// <c>Quot.ind</c> where its name and type were chosen, and where what it rests on was
    /// required it was held to <c>Quot</c> but not to <c>Quot.mk</c>: with <c>Quot.mk</c>
    /// declared as an axiom of the right type and not as the quotient constant,
    /// <c>Quot.ind</c> is refused, and under the number 255 was admitted.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_quotient_constant_is_one_of_the_four(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprArena a = w.Arena;
        var q = new QuotNames(w.N("Quot"), w.N("mk"), w.N("lift"), w.N("ind"), w.N("Eq"), w.N("refl"));
        NameId u = w.N("u");
        LevelId level = w.Levels.Param(u);
        ExprId sort = a.Sort(level);
        ExprId prop = a.Sort(LevelArena.Zero);
        ExprId Pi(ExprId dom, ExprId body) => a.Forall(NameId.Anonymous, dom, body);
        ExprId Q(uint i, uint j) => a.App(a.App(a.Const(q.Quot, [level]), a.BVar(i)), a.BVar(j));

        ExprId relation = Pi(a.BVar(0), Pi(a.BVar(1), prop));
        w.Tc.AddQuot(q, QuotConstant.Type, q.Quot, [u], Pi(sort, Pi(relation, LeanProfile.Renovated ? a.Sort(w.Levels.Max(w.Levels.Literal(1), level)) : sort)));
        w.Tc.AddDeclaration(ConstantKind.Axiom, q.Mk, [u], Pi(sort, Pi(relation, Pi(a.BVar(1), Q(2, 1)))), null);

        ExprId motive = Pi(Q(1, 0), prop);
        ExprId onMk = Pi(a.BVar(2),
            a.App(a.BVar(1), a.App(a.App(a.App(a.Const(q.Mk, [level]), a.BVar(3)), a.BVar(2)), a.BVar(0))));
        ExprId indType = Pi(sort, Pi(relation, Pi(motive, Pi(onMk, Pi(Q(3, 2), a.App(a.BVar(2), a.BVar(0)))))));

        Assert.Throws<TypeCheckException>(() => w.Tc.AddQuot(q, QuotConstant.Ind, q.Ind, [u], indType));
        Assert.Throws<ArgumentOutOfRangeException>(() => w.Tc.AddQuot(q, (QuotConstant)255, q.Ind, [u], indType));
        Assert.Throws<ArgumentOutOfRangeException>(() => w.Tc.AddQuot(q, (QuotConstant)4, q.Ind, [u], indType));
        Assert.Null(w.Env.Find(q.Ind));
    }
}
