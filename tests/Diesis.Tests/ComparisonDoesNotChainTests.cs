// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Comparison is not transitive in Lean: <c>D (run h)</c> equals <c>D (run (mk p))</c>, that equals <c>D v</c>,
/// and the first and the last are not found equal. Lean 4.32.0, 4.34.1, 4.35.0, 4.36.0, 4.37.0 and 4.37.1 answer so.
/// </summary>
public sealed class ComparisonDoesNotChainTests
{
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void A_shared_argument_does_not_chain_two_equalities(int form)
    {
        // The head is an axiom, a definition, or a definition inside another call.
        var names = new NameTable(); var levels = new LevelArena(); var a = new ExprArena(levels);
        NameId N(string s) => names.FromParts(s);
        var tc = new TypeChecker(new Env(), a) { MotiveUniverse = N("u"), UseValueChecker = true };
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

        Assume("b", App(C("Box"), middle)); Assume("E", type0); Assume("Q", Arrow(C("E"), prop)); Assume("k", Arrow(C("E"), C("E")));
        ExprId ft = Arrow(type0, Arrow(App(C("Box"), a.BVar(0)), C("E")));
        Assume("f", ft);
        Define("g", ft, a.Lam(N("t"), type0, a.Lam(N("x"), App(C("Box"), a.BVar(0)), App(C("f"), a.BVar(1), a.BVar(0)))));
        ExprId Call(ExprId t) { ExprId c = App(C(form == 0 ? "f" : "g"), t, C("b")); return form == 2 ? App(C("k"), c) : c; }
        Define("one", C("E"), Call(left)); Define("two", C("E"), Call(right));
        Assume("given", App(C("Q"), C("one")));
        Assert.Throws<TypeCheckException>(() => tc.AddDeclaration(ConstantKind.Theorem, N("stated"), [], App(C("Q"), C("two")), C("given")));
    }
}
