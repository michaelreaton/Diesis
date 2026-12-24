// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Ref;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A constant is unfolded only when it is given as many universe levels as its definition
/// declares, as in Lean's kernel (<c>is_delta</c> and <c>unfold_definition_core</c> check
/// <c>length(const_levels(f)) == info.get_num_lparams()</c>). With any other number the term
/// means nothing, and inference rejects it with the ordinary error.
/// </summary>
public abstract class DeltaLevelCountTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");

            NameId u = N("u");
            LevelId pu = Levels.Param(u);

            // T : Type, an axiom.
            Tc.AddDeclaration(ConstantKind.Axiom, N("T"), [], Arena.Sort(Levels.Literal(1)), null);

            // k.{u} : Type := T. Its value mentions no universe parameter.
            Tc.AddDeclaration(ConstantKind.Definition, N("k"), [u], Arena.Sort(Levels.Literal(1)), C("T"));

            // s.{u} : Sort (u + 2) := Sort (u + 1). Its value does.
            Tc.AddDeclaration(ConstantKind.Definition, N("s"), [u],
                Arena.Sort(Levels.Succ(Levels.Succ(pu))), Arena.Sort(Levels.Succ(pu)));

            // Nat, whose recursor Nat.rec.{u} takes one universe level.
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Arena.Sort(Levels.Literal(1)), 0, 0,
            [
                new ConstructorDecl(Sub("Nat", "zero"), C("Nat")),
                new ConstructorDecl(Sub("Nat", "succ"), Arena.Forall(N("_"), C("Nat"), C("Nat"))),
            ]), Sub("Nat", "rec"));
        }

        public NameId Sub(string p, string c) => Names.Str(N(p), c);

        /// <summary><c>Nat.rec.{us} (fun _ => T) t (fun _ _ => t) Nat.zero</c>, with an axiom <c>t : T</c>.</summary>
        public ExprId RecOnZero(params LevelId[] us)
        {
            if (!Env.Contains(N("t")))
                Tc.AddDeclaration(ConstantKind.Axiom, N("t"), [], C("T"), null);
            ExprId nat = C("Nat");
            ExprId motive = Arena.Lam(N("_"), nat, C("T"));
            ExprId onSucc = Arena.Lam(N("n"), nat, Arena.Lam(N("ih"), C("T"), C("t")));
            ExprId rec = Arena.Const(Sub("Nat", "rec"), us);
            return Arena.App(Arena.App(Arena.App(Arena.App(rec, motive), C("t")), onSucc),
                Arena.Const(Sub("Nat", "zero"), ReadOnlySpan<LevelId>.Empty));
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, params LevelId[] us) => Arena.Const(N(s), us);
    }

    public static TheoryData<string, int> WrongCounts => new()
    {
        { "k", 0 }, { "k", 2 }, { "s", 0 }, { "s", 2 },
    };

    [Theory]
    [MemberData(nameof(WrongCounts))]
    public void A_constant_with_the_wrong_number_of_levels_is_not_unfolded(string name, int count)
    {
        var f = NewFixture();
        ExprId term = f.C(name, new LevelId[count]);

        Assert.Equal(term, f.Tc.Whnf(term));
    }

    [Theory]
    [MemberData(nameof(WrongCounts))]
    public void Inference_rejects_it_with_the_ordinary_error(string name, int count)
    {
        var f = NewFixture();
        ExprId term = f.C(name, new LevelId[count]);

        var ex = Assert.Throws<TypeCheckException>(() => f.Tc.Infer(term));
        Assert.Contains($"takes 1 universe parameters, given {count}", ex.Message, StringComparison.Ordinal);
    }

    [Theory]
    [MemberData(nameof(WrongCounts))]
    public void The_reference_checker_does_not_unfold_it_either(string name, int count)
    {
        var f = NewFixture();
        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        ExprId term = f.C(name, new LevelId[count]);

        Assert.Equal(term, reference.Whnf(term));
    }

    [Fact]
    public void With_the_right_number_of_levels_both_constants_unfold()
    {
        var f = NewFixture();

        Assert.Equal(f.C("T"), f.Tc.Whnf(f.C("k", LevelArena.Zero)));
        Assert.Equal(f.Arena.Sort(f.Levels.Literal(1)), f.Tc.Whnf(f.C("s", LevelArena.Zero)));
    }

    // Lean's inductive_reduce_rec makes the same check for a recursor
    // (`length(const_levels(rec_fn)) != length(rec_info->get_lparams())`).

    [Theory]
    [InlineData(0)]
    [InlineData(2)]
    public void A_recursor_with_the_wrong_number_of_levels_does_not_reduce(int count)
    {
        var f = NewFixture();
        ExprId term = f.RecOnZero(new LevelId[count]);

        Assert.Equal(term, f.Tc.Whnf(term));
        Assert.Equal(term, new RefChecker(f.Env, f.Arena, f.Tc).Whnf(term));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(term));
    }

    [Fact]
    public void A_recursor_with_the_right_number_of_levels_reduces()
    {
        var f = NewFixture();
        ExprId term = f.RecOnZero(f.Levels.Literal(1));

        Assert.Equal(f.C("t"), f.Tc.Whnf(term));
        Assert.Equal(f.C("t"), new RefChecker(f.Env, f.Arena, f.Tc).Whnf(term));
    }
}

public sealed class DeltaLevelCountTests(ValueKernelClassGuard guard) : DeltaLevelCountTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class DeltaLevelCountTests_TermKernel(ValueKernelClassGuard guard) : DeltaLevelCountTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
