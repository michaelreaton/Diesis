// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Xunit;

namespace Diesis.Tests;

public sealed class IdentityLinkTests
{
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Every_formal_parameter_must_match_its_own_actual_level(bool valueKernel)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var checker = new TypeChecker(new Env(), arena) { UseValueChecker = valueKernel };
        NameId N(string name) => names.FromParts(name);
        NameId u = N("u"), v = N("v");
        LevelId a = levels.Param(u), b = levels.Param(v);
        ExprId T(LevelId x) => arena.Const(N("T"), [x]);
        ExprId X(LevelId x) => arena.Const(N("x"), [x]);
        ExprId Call(LevelId x, LevelId y)
            => arena.App(arena.Const(N("k"), [x, y]), X(x));
        checker.AddDeclaration(ConstantKind.Axiom, N("T"), [u], arena.Sort(levels.Succ(a)), null);
        checker.AddDeclaration(ConstantKind.Axiom, N("x"), [u], T(a), null);
        checker.AddDeclaration(ConstantKind.Axiom, N("k"), [u, v], arena.Forall(N("_"), T(a), T(b)), null);

        checker.AddDeclaration(ConstantKind.Axiom, N("ignore"), [u, v], arena.Forall(N("_"), T(a), T(a)), null);
        ExprId unused = arena.App(arena.Const(N("ignore"), [a, b]), X(a));

        void Check(string name, ExprId type, ExprId value)
            => checker.AddDeclaration(ConstantKind.Definition, N(name), [u, v], type, value);
        Check("id", T(b), Call(a, b));
        Check("swap", T(a), Call(b, a));
        Check("repeat", T(a), Call(a, a));
        Check("raise", T(levels.Succ(b)), Call(a, levels.Succ(b)));
        Assert.Throws<TypeCheckException>(() => Check("bad", T(b), Call(a, a)));
        Check("warm", T(a), unused);
        Assert.Throws<TypeCheckException>(() => checker.AddDeclaration(
            ConstantKind.Definition, N("unbound"), [u], T(a), unused));
    }
}
