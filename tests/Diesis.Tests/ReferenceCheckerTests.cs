using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The reference checker on its own: shapes it must reduce as Lean's kernel does, so that the
/// comparisons that rely on it are not held up by a fault of its own.
/// </summary>
public sealed class ReferenceCheckerTests
{
    /// <summary>
    /// A <c>let</c> at the head of an application is unfolded, as Lean's <c>whnf_core</c> unfolds
    /// it, with its value substituted before the arguments are applied:
    /// <c>(let f : Nat → Nat → Nat := fun _ z => z; f) 1 2</c> is <c>2</c>. Until 13 December
    /// 2026 the reference unfolded a <c>let</c> only when it was the whole term, returned this
    /// one as it was and held it unequal to <c>2</c>. The smallest case is in
    /// <see cref="RandomizedDifferentialTests.A_let_at_the_head_of_an_application_is_reduced"/>.
    /// </summary>
    [Fact]
    public void A_let_whose_value_is_used_reduces_under_several_arguments()
    {
        var w = new DiffWorld();
        ExprArena a = w.Arena;
        ExprId nat = a.Const(w.Name("Nat"), ReadOnlySpan<LevelId>.Empty);
        ExprId binary = a.Forall(w.Name("_"), nat, a.Forall(w.Name("_"), nat, nat));
        ExprId second = a.Lam(w.Name("_"), nat, a.Lam(w.Name("z"), nat, a.BVar(0)));
        ExprId term = a.App(a.App(a.Let(w.Name("f"), binary, second, a.BVar(0)), a.NatLit(1)), a.NatLit(2));

        Assert.Equal(a.NatLit(2), w.Ref.Whnf(term));
        Assert.True(w.Ref.IsDefEq(term, a.NatLit(2)));
        Assert.False(w.Ref.IsDefEq(term, a.NatLit(1)));
        Assert.Equal(nat, w.Ref.Infer(term));
    }
}
