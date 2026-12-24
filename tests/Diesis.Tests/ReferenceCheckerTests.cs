// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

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

    /// <summary>
    /// Re-checking a constant gives back every term it made: after each re-check the arena holds
    /// what it held before the first, however many constants are re-checked and whether each is
    /// accepted or rejected. Until 13 December 2026 every re-check left its terms behind, and
    /// re-checking a library grew without bound (37.7 GB on <c>Init</c> before it stopped).
    /// </summary>
    [Fact]
    public void Rechecking_constants_leaves_the_arena_as_it_found_it()
    {
        var w = new DiffWorld();
        int before = w.Arena.Count;

        int rechecked = 0;
        for (int pass = 0; pass < 2; pass++)
        {
            foreach (ConstantInfo info in w.Env.Constants)
            {
                w.Ref.Recheck(info);
                rechecked++;
                Assert.Equal(before, w.Arena.Count);
            }
        }

        Assert.True(rechecked >= 40, $"Only {rechecked} constants were re-checked.");

        // One the reference rejects part of the way through: its value is a type, not a Nat.
        ExprId nat = Nat(w);
        ExprId pair = w.Arena.Const(w.Name("Pair"), [w.Levels.Literal(1), w.Levels.Literal(1)]);
        var wrong = new ConstantInfo(ConstantKind.Definition, w.Name("wrong"), [], nat,
            w.Arena.App(w.Arena.App(pair, nat), nat), ReducibilityKind.Regular, 0);
        before = w.Arena.Count;
        Assert.Throws<TypeCheckException>(() => w.Ref.Recheck(wrong));
        Assert.Equal(before, w.Arena.Count);
    }

    /// <summary>
    /// A re-check between two declarations of the production checker, while it keeps a run of
    /// declarations open, gives its terms back without disturbing the production checker: the
    /// declarations after it get the verdicts and the answers that a checker which never saw a
    /// re-check gives them, although the arena hands them the ids the re-check used.
    /// </summary>
    [Fact]
    public void A_recheck_between_declarations_leaves_the_production_checker_as_it_was()
    {
        var quiet = new DiffWorld(runTerms: 1 << 20);
        var busy = new DiffWorld(runTerms: 1 << 20);
        string[] names = ["twice0", "twice1", "twice2", "twice3"];

        for (int i = 0; i < names.Length; i++)
        {
            quiet.Tc.AddDeclaration(ConstantKind.Definition, quiet.Name(names[i]), [], Nat(quiet), TwiceValue(quiet, i));
            busy.Tc.AddDeclaration(ConstantKind.Definition, busy.Name(names[i]), [], Nat(busy), TwiceValue(busy, i));

            // The re-check makes terms above the run's and gives them back.
            int count = busy.Arena.Count;
            foreach (ConstantInfo info in busy.Env.Constants) busy.Ref.Recheck(info);
            Assert.Equal(count, busy.Arena.Count);

            // The production checker's answers about a term it built before, and about terms it
            // builds now in the ids the re-check gave back, are the quiet checker's.
            ExprId q = quiet.Arena.Const(quiet.Name(names[i]), ReadOnlySpan<LevelId>.Empty);
            ExprId b = busy.Arena.Const(busy.Name(names[i]), ReadOnlySpan<LevelId>.Empty);
            Assert.Equal(Show(quiet, quiet.Tc.Whnf(q)), Show(busy, busy.Tc.Whnf(b)));
            Assert.Equal(Show(quiet, quiet.Tc.Infer(q)), Show(busy, busy.Tc.Infer(b)));
            Assert.True(busy.Tc.IsDefEq(b, busy.Arena.NatLit((ulong)(2 * i + 2))));
            Assert.False(busy.Tc.IsDefEq(b, busy.Arena.NatLit((ulong)(2 * i + 3))));
        }

        // A declaration the production checker must reject is still rejected.
        Assert.Throws<TypeCheckException>(() => busy.Tc.AddDeclaration(
            ConstantKind.Theorem, busy.Name("bad"), [], Nat(busy), busy.Arena.NatLit(1)));
    }

    private static ExprId Nat(DiffWorld w) => w.Arena.Const(w.Name("Nat"), ReadOnlySpan<LevelId>.Empty);

    /// <summary>
    /// <c>(fun n : Nat => n + n) (i + 1)</c>, with the addition Lean's way (<c>Nat.add</c>), so that
    /// both checkers have something to reduce.
    /// </summary>
    private static ExprId TwiceValue(DiffWorld w, int i)
    {
        ExprArena a = w.Arena;
        ExprId nat = Nat(w);
        ExprId add = a.Const(w.Name("Nat.add"), ReadOnlySpan<LevelId>.Empty);
        ExprId twice = a.Lam(w.Name("n"), nat, a.App(a.App(add, a.BVar(0)), a.BVar(0)));
        return a.App(twice, a.NatLit((ulong)(i + 1)));
    }

    private static string Show(DiffWorld w, ExprId e)
    {
        ExprArena a = w.Arena;
        return a.Kind(e) switch
        {
            ExprKind.Lit => a.Literal(e).AsBigInteger().ToString(System.Globalization.CultureInfo.InvariantCulture),
            ExprKind.Const => w.Names.Format(a.ConstName(e)),
            _ => a.Kind(e).ToString(),
        };
    }
}
