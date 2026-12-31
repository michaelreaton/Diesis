// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A comparison that ends within a limit has to answer as one without a limit does. What it
/// answers is remembered, and so is the value of every term reduced on the way: a K recursor
/// compares types to see whether it can take a step, and stays as it is when they differ.
/// </summary>
/// <remarks>
/// A closed Boolean that has a name is first given to the kernel on terms. Its "yes" is a reduction
/// and settles the question. Its "no" says only that this kernel got no further. The tests put
/// such a "no" into its memory and expect the same answers as without it. A call is reduced by the
/// values, under a limit too, and that kernel is not asked at all.
/// </remarks>
public sealed class Round39Slot310LimitTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        private readonly bool _named;
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena A { get; }
        internal TypeChecker Tc { get; }
        internal ExprId Nat => C("Nat");
        internal ExprId Bool => C("Bool");
        internal ExprId True => A.Const(Names.Str(N("Bool"), "true"), []);
        internal ExprId False => A.Const(Names.Str(N("Bool"), "false"), []);
        /// <summary>A closed Boolean that is true, and one that is false.</summary>
        internal ExprId Yes => _named ? C("zeroIsZero") : App(C("isZero"), A.NatLit(0));
        internal ExprId No => _named ? C("fiveIsZero") : App(C("isZero"), A.NatLit(5));

        internal World(bool named)
        {
            _named = named;
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { UseValueChecker = true, MotiveUniverse = N("u") };
            TestBuiltins.Reserve(Names, A, Tc).AddNat().AddBool().AddAdd();
            Add("a", Nat, null);
            Add("isZero", Pi(Nat, Bool), Lam(Nat, App(A.Const(Names.Str(N("Nat"), "rec"), [Levels.Literal(1)]),
                Lam(Nat, Bool), True, Lam(Nat, Lam(Bool, False)), V(0))));
            Add("zeroIsZero", Bool, App(C("isZero"), A.NatLit(0)));
            Add("fiveIsZero", Bool, App(C("isZero"), A.NatLit(5)));
            Add("second", Pi(Nat, Pi(Bool, Bool)), Lam(Nat, Lam(Bool, V(0))));
            Add("seven", Nat, A.NatLit(7));

            // Is : Bool -> Prop with the one constructor Is.mk : Is true, so that its recursor is K.
            Tc.AddInductive(new InductiveDecl(N("Is"), [], Pi(Bool, A.Sort(LevelArena.Zero)), 0, 1,
                [new ConstructorDecl(Names.Str(N("Is"), "mk"), App(C("Is"), True))]), Names.Str(N("Is"), "rec"));
            Add("yes", App(C("Is"), Yes), null);
            Add("no", App(C("Is"), No), null);
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        internal ExprId V(uint i) => A.BVar(i);
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }
        private void Add(string name, ExprId type, ExprId? value) => Tc.AddDeclaration(
            value is null ? ConstantKind.Axiom : ConstantKind.Definition, N(name), [], type, value);

        /// <summary>Three, by a step that needs <c>Is flag</c> and <c>Is true</c> to be equal.</summary>
        internal ExprId Three(ExprId flag, string proof) => App(A.Const(Names.Str(N("Is"), "rec"), [Levels.Literal(1)]),
            Lam(Bool, Lam(App(C("Is"), V(0)), Nat)), A.NatLit(3), flag, C(proof));
        internal ExprId Plus(ExprId x, ulong n) => App(A.Const(Names.Str(N("Nat"), "add"), []), x, A.NatLit(n));

        private Dictionary<uint, ExprId> Remembered
            => (Dictionary<uint, ExprId>)typeof(TypeChecker).GetField("_whnfCache", Hidden)!.GetValue(Tc)!;

        /// <summary>The kernel on terms takes this term for one that does not reduce.</summary>
        internal void StopsAt(ExprId term) => Remembered[term.Value] = term;

        /// <summary>It empties its memory after every question, so this says whether it was asked.</summary>
        internal bool WasAsked => Remembered.Count == 0;
    }

    // An operation on numbers is computed under a limit first, and stays as it is
    // if one of its operands does. That may not be the last word, nor be remembered.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_sum_whose_operand_needs_a_type_comparison_is_computed(bool named)
    {
        var w = new World(named);
        ExprId sum = w.Plus(w.Three(w.Yes, "yes"), 4);
        w.StopsAt(w.Yes);
        Assert.True(w.Tc.IsDefEq(sum, w.C("seven")));
        Assert.Equal(named, w.WasAsked);
        Assert.True(w.Tc.IsDefEq(w.C("seven"), sum));
        Assert.True(w.Tc.IsDefEq(w.Three(w.Yes, "yes"), w.A.NatLit(3)));
    }

    // The older trials, which compare the arguments of one definition before all else.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_operand_reduced_in_an_early_trial_is_not_remembered_as_irreducible(bool named)
    {
        var w = new World(named);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("same"), [], w.Pi(w.Nat, w.Nat), w.Lam(w.Nat, w.V(0)));
        ExprId three = w.Three(w.Yes, "yes");
        w.StopsAt(w.Yes);
        Assert.True(w.Tc.IsDefEq(w.App(w.C("same"), three), w.App(w.C("same"), w.A.NatLit(3))));
        Assert.Equal(named, w.WasAsked);
        Assert.True(w.Tc.IsDefEq(three, w.A.NatLit(3)));
        Assert.True(w.Tc.IsDefEq(w.Plus(three, 4), w.C("seven")));
    }

    // The only pair of arguments that fails is the Boolean. The unfoldings are compared without a limit.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Arguments_that_differ_only_under_a_limit_do_not_decide(bool named)
    {
        var w = new World(named);
        w.StopsAt(w.Yes);
        Assert.True(w.Tc.IsDefEq(w.App(w.C("second"), w.C("a"), w.Yes), w.App(w.C("second"), w.C("a"), w.True)));
        Assert.Equal(named, w.WasAsked);
        Assert.True(w.Tc.IsDefEq(w.Yes, w.True));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_is_unequal_stays_unequal(bool named)
    {
        var w = new World(named);
        foreach (bool stopped in (bool[])[false, true])
        {
            void Prepare() { if (stopped) { w.StopsAt(w.No); w.StopsAt(w.Yes); } }
            Prepare();
            Assert.False(w.Tc.IsDefEq(w.App(w.C("second"), w.C("a"), w.No), w.App(w.C("second"), w.C("a"), w.True)));
            Prepare();
            Assert.False(w.Tc.IsDefEq(w.App(w.C("second"), w.C("a"), w.Yes), w.App(w.C("second"), w.C("a"), w.False)));
            Prepare();
            Assert.False(w.Tc.IsDefEq(w.Plus(w.Three(w.No, "no"), 4), w.C("seven")));
            Prepare();
            Assert.False(w.Tc.IsDefEq(w.Plus(w.Three(w.Yes, "yes"), 5), w.C("seven")));
        }
    }
}
