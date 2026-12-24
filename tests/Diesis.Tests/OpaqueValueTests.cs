// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// An opaque constant has a value, like a definition: what is assumed without one is an axiom
/// or a quotient constant, and nothing else.
/// </summary>
/// <remarks>
/// Neither kernel asked an opaque constant for its value. <c>hole : ∀ P : Prop, P</c>, opaque
/// and with none, was admitted, and <c>theorem oops : ∀ P : Prop, P := hole</c> after it with
/// nothing in its axiom closure. The reader gives every opaque constant a value, so a caller
/// of the library could do this and a file could not.
/// </remarks>
public sealed class OpaqueValueTests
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
    [InlineData(true)]
    [InlineData(false)]
    public void An_opaque_constant_without_a_value_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);

        var ex = Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Opaque, w.N("hole"), [], w.Absurd, null));
        Assert.Contains("has no value", ex.Message, StringComparison.Ordinal);
        Assert.Null(w.Env.Find(w.N("hole")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_registered_opaque_constant_without_a_value_fails_its_check(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ConstantInfo hole = w.Tc.Register(ConstantKind.Opaque, w.N("hole"), [], w.Absurd, null);
        Assert.Equal([hole], w.Tc.ScheduleRest());

        var ex = Assert.Throws<TypeCheckException>(() => w.Tc.CheckRegistered(hole));
        Assert.Contains("has no value", ex.Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_opaque_constant_with_a_value_of_its_type_is_admitted(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId prop = w.Arena.Sort(LevelArena.Zero);
        ExprId identity = w.Arena.Lam(w.N("p"), prop, w.Arena.BVar(0));

        w.Tc.AddDeclaration(ConstantKind.Opaque, w.N("same"), [], w.Arena.Forall(w.N("_"), prop, prop), identity);
        Assert.NotNull(w.Env.Find(w.N("same")));
    }
}
