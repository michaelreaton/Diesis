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
}
