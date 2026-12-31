// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0
using System;
using Xunit;

namespace Diesis.Tests;

public sealed class TwoProofsTests
{
    [Theory]
    [InlineData(0, true)]
    [InlineData(1, true)]
    [InlineData(2, true)]
    [InlineData(0, false)]
    [InlineData(1, false)]
    [InlineData(2, false)]
    public void Two_proofs_of_one_binder_do_not_chain_two_equalities(int form, bool useValueChecker)
    {
        var names = new NameTable(); var levels = new LevelArena(); var a = new ExprArena(levels);
        NameId N(string s) => names.FromParts(s);
        var tc = new TypeChecker(new Env(), a) { MotiveUniverse = N("u"), UseValueChecker = useValueChecker };
        ExprId prop = a.Sort(LevelArena.Zero), type0 = a.Sort(levels.Literal(1));
        ExprId C(string s) => a.Const(N(s), []);
        ExprId Arrow(ExprId x, ExprId y) => a.Forall(N("_"), x, y);
        ExprId App(ExprId g, params ExprId[] xs) { foreach (ExprId x in xs) g = a.App(g, x); return g; }
        void Assume(string s, ExprId t) => tc.AddDeclaration(ConstantKind.Axiom, N(s), [], t, null);
        void Define(string s, ExprId t, ExprId v) => tc.AddDeclaration(ConstantKind.Definition, N(s), [], t, v);
        Assume("P", prop);
        ExprId pack = C("Pack"), branch = Arrow(C("P"), pack);
        tc.AddInductive(new InductiveDecl(N("Pack"), [], prop, 0, 0, [new ConstructorDecl(N("mk"), Arrow(branch, pack))]), N("rec"));
        Assume("h", pack); Assume("T", type0); Assume("v", C("T")); Assume("D", Arrow(C("T"), type0));
        ExprId motive = a.Lam(N("_"), pack, C("T"));
        ExprId minor = a.Lam(N("_"), branch,
            a.Lam(N("_"), Arrow(C("P"), C("T")), C("v")));
        ExprId rec = a.App(a.App(a.Const(N("rec"), [levels.Literal(1)]), motive), minor);
        tc.AddDeclaration(ConstantKind.Definition, N("run"), [], Arrow(pack, C("T")),
            a.Lam(N("x"), pack, a.App(rec, a.BVar(0))));
        tc.AddInductive(new InductiveDecl(N("Box"), [], Arrow(type0, type0), 1, 0, []), names.FromParts("Box", "rec"));
        ExprId left = App(C("D"), App(C("run"), C("h")));
        ExprId middle = App(C("D"), App(C("run"), App(C("mk"), a.Lam(N("_"), C("P"), C("h")))));
        ExprId right = App(C("D"), C("v"));
        Assert.True(tc.IsDefEq(left, middle)); Assert.True(tc.IsDefEq(middle, right)); Assert.False(tc.IsDefEq(left, right));

        Assume("E", type0); Assume("Q", Arrow(C("E"), prop)); Assume("k", Arrow(C("E"), C("E")));
        Assume("Good", Arrow(type0, prop)); Assume("p1", App(C("Good"), left)); Assume("p2", App(C("Good"), right));
        ExprId ft = Arrow(type0, Arrow(App(C("Good"), a.BVar(0)), C("E")));
        Assume("f", ft);
        Define("g", ft, a.Lam(N("t"), type0, a.Lam(N("x"), App(C("Good"), a.BVar(0)), App(C("f"), a.BVar(1), a.BVar(0)))));
        ExprId Call(string p) { ExprId c = App(C(form == 0 ? "f" : "g"), middle, C(p)); return form == 2 ? App(C("k"), c) : c; }
        Define("one", C("E"), Call("p1")); Define("two", C("E"), Call("p2"));
        Assume("given", App(C("Q"), C("one")));
        void State() => tc.AddDeclaration(ConstantKind.Theorem, N("stated"), [], App(C("Q"), C("two")), C("given"));
        if (!LeanProfile.Renovated)
        {
            // The known case of docs/design.md: with the rules up to 4.37 the two proofs are not
            // compared, and this is accepted where Lean refuses it. The equation holds in the theory.
            State();
            return;
        }
        Assert.Throws<TypeCheckException>(State);

        // The same in the type of a constructor, which has a check of its own.
        Assume("Use", Arrow(App(C("Q"), C("two")), type0));
        Assert.ThrowsAny<Exception>(() => tc.AddInductive(new InductiveDecl(N("Hold"), [], type0, 0, 0,
            [new ConstructorDecl(N("hold"), Arrow(App(C("Use"), C("given")), C("Hold")))]), names.FromParts("Hold", "rec")));
        Assume("fits", App(C("Q"), C("two")));
        tc.AddInductive(new InductiveDecl(N("Hold2"), [], type0, 0, 0,
            [new ConstructorDecl(N("hold2"), Arrow(App(C("Use"), C("fits")), C("Hold2")))]), names.FromParts("Hold2", "rec"));
    }

    /// <summary>
    /// Which propositions with a recursor into data make every comparison compare proofs. Only the
    /// rules of 4.38 ask, and up to 4.37 there are no flags.
    /// </summary>
    [Theory]
    [InlineData("without flags, a proof inside", true)]
    [InlineData("without flags, nothing inside", false)]
    [InlineData("without flags, a type", false)]
    [InlineData("without flags, no constructor", false)]
    [InlineData("with flags, a structure", false)]
    public void Only_a_recursor_that_takes_a_proof_apart_is_noted(string what, bool noted)
    {
        noted &= LeanProfile.Renovated;
        var names = new NameTable(); var levels = new LevelArena(); var a = new ExprArena(levels);
        NameId N(string s) => names.FromParts(s);
        var env = new Env();
        var tc = new TypeChecker(env, a) { MotiveUniverse = N("u"), UseValueChecker = true };
        ExprId prop = a.Sort(LevelArena.Zero), pack = a.Const(N("Pack"), []);
        tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], prop, null);
        ExprId holds = a.Forall(N("_"), a.Const(N("P"), []), pack);
        InductiveFeatures? flags = what.StartsWith("with flags", StringComparison.Ordinal) ? new InductiveFeatures(false, false, true, true, true) : null;
        ConstructorDecl[] constructors = what.EndsWith("no constructor", StringComparison.Ordinal) ? []
            : [new ConstructorDecl(N("mk"), what.EndsWith("nothing inside", StringComparison.Ordinal) ? pack : holds)];
        ExprId sort = what.EndsWith("a type", StringComparison.Ordinal) ? a.Sort(levels.Literal(1)) : prop;
        Assert.True(tc.LeavesProofsUncompared);
        void Add() => tc.AddInductive(new InductiveDecl(N("Pack"), [], sort, 0, 0, constructors, flags), N("rec"));
        if (flags is not null && !LeanProfile.Renovated)
        {
            Assert.Throws<InductiveException>(Add);
            return;
        }
        Add();
        Assert.Equal(noted, env.LooksIntoProofs);
        Assert.Equal(!noted, tc.LeavesProofsUncompared);
        env.Freeze();
        levels.Freeze();
        a.Freeze();
        Assert.Equal(!noted, tc.Fork(a.Fork(levels.Fork())).LeavesProofsUncompared);
    }
}
