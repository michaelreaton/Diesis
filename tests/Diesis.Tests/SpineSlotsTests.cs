// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

public sealed class SpineSlotsTests
{
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(30)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    public void PartlyConsumedSpinesKeepEveryRemainingArgument(int count)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = true };
        var x = names.FromParts("x");
        ExprId Ax(string s, ExprId t)
        {
            NameId n = names.FromParts(s);
            tc.AddDeclaration(ConstantKind.Axiom, n, [], t, null);
            return a.Const(n, ReadOnlySpan<LevelId>.Empty);
        }
        ExprId type = a.Sort(levels.Literal(1));
        ExprId d = Ax("D", type);
        ExprId u = Ax("u", d);
        ExprId v = Ax("v", d);
        ExprId ft = d;
        for (int i = 0; i < count; ++i) ft = a.Forall(x, d, ft);
        ExprId f = Ax("f", ft);
        // id ft f has type ft. Checking its remaining arguments must
        // continue past the two syntactically visible binders.
        ExprId id = Ax("id", a.Forall(x, type, a.Forall(x, a.BVar(0), a.BVar(1))));
        ExprId prefix = a.App(a.App(id, ft), f);
        ExprId beta = a.App(a.Lam(x, ft, a.BVar(0)), f);
        ExprId Apply(ExprId head, int wrong = -1, int swap = -1)
        {
            for (int j = 0; j < count; ++j)
                head = a.App(head, j == wrong ? d : ((j & 1) == 0) != (j == swap) ? u : v);
            return head;
        }
        Assert.True(tc.IsDefEq(d, tc.Infer(Apply(prefix))));
        Assert.True(tc.IsDefEq(Apply(f), Apply(beta)));
        for (int j = 0; j < count; ++j)
        {
            Assert.Throws<TypeCheckException>(() => tc.Infer(Apply(prefix, wrong: j)));
            Assert.False(tc.IsDefEq(Apply(f), Apply(beta, swap: j)));
        }
    }
}
