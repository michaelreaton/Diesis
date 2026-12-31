// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Round 31, slot 234: a compiled plan that lacks a register gave its term back to the
/// evaluator, which ran the plan again until the stack was gone. It has to be the error
/// for a variable without a value, however often the term was evaluated before.
/// </summary>
public sealed class Round31MissingRegisterTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private delegate uint Evaluate(ExprId expr, ReadOnlySpan<uint> registers, uint sub, uint epoch);

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_missing_variable_is_an_error_every_time(bool variableHead)
    {
        var t = new Round30CapturedClosureTestsBase.Terms();
        int g = t.Const("g"), head = variableHead ? t.Var(2) : g;
        int term = t.App(head, t.App(g, t.Var(0), t.Var(2)), t.App(g, t.Var(2), t.Var(0)));
        ExportFile file = t.Load();
        var store = new ValueStore();
        var checker = new ValueChecker(new TypeChecker(new Env(), file.Exprs), new Env(), file.Exprs, file.Levels, store);
        store = checker; // It has taken over what the store held.
        var eval = typeof(ValueChecker).GetMethod("EvalRev", Hidden)!.CreateDelegate<Evaluate>(checker);
        var next = typeof(ValueChecker).GetMethod("NextRevEpoch", Hidden)!.CreateDelegate<Func<uint>>(checker);
        typeof(ValueChecker).GetMethod("SyncShapeLoaded", Hidden)!.Invoke(checker, null);
        uint f = store.MkConstMono(file.Names.FromParts("g")), a = store.MkNatSmall(1);
        uint value = store.MkApp(f, [store.MkApp(f, [a, f]), store.MkApp(f, [f, a])]);
        for (int i = 0; i < 6; i++)
        {
            Assert.Throws<TypeCheckException>(() => eval(Nth(term), [a, a], ValueStore.EmptySub, next()));
            Assert.Equal(value, eval(Nth(term), [f, a, a], ValueStore.EmptySub, next()));
        }
    }
}
