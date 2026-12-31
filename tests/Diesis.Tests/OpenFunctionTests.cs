// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A function made from the registers says whether it holds a variable that is still open. Results
/// about closed values are kept longer, so a function that holds one must never pass for closed.
/// </summary>
public sealed class OpenFunctionTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private delegate uint Evaluator(ExprId term, ReadOnlySpan<uint> registers, uint sub, uint epoch);

    // The variables read lie close together, far apart, and beyond the first 32.
    [Theory]
    [InlineData(0)]
    [InlineData(0, 1)]
    [InlineData(1, 3, 6)]
    [InlineData(2, 27)]
    [InlineData(3, 31)]
    [InlineData(5, 45)]
    public void A_function_is_open_exactly_when_it_reads_an_open_value(params int[] variables)
    {
        var terms = new Round30CapturedClosureTestsBase.Terms();
        int type = terms.Const("B"), g = terms.Const("g");
        int Function(int shift)
        {
            int body = terms.Var(0);
            foreach (int v in variables) body = terms.App(g, body, terms.Var(v + shift + 1));
            return terms.Lam("x", type, body);
        }

        // The first is its own representative, the second a renamed copy of it.
        int[] functions = [Function(0), Function(1)];
        ExportFile file = terms.Load();
        var store = new ValueStore();
        var checker = new ValueChecker(new TypeChecker(new Env(), file.Exprs), new Env(), file.Exprs, file.Levels, store);
        store = checker; // It has taken over what the store held.
        T Method<T>(string name) where T : Delegate => typeof(ValueChecker).GetMethod(name, Hidden)!.CreateDelegate<T>(checker);
        Method<Action>("SyncShapeLoaded")();
        var evaluate = Method<Evaluator>("EvalRev");
        var next = Method<Func<uint>>("NextRevEpoch");

        const int Length = 48;
        for (int function = 0; function < functions.Length; function++)
        {
            for (int at = -1; at < Length; at++)
            {
                var registers = new uint[Length];
                for (int i = 0; i < Length; i++) registers[i] = store.MkNatSmall((ulong)i);
                if (at >= 0) registers[Length - 1 - at] = store.GetOrCreateLooseBVar(0);
                bool open = at >= 0 && Array.IndexOf(variables, at - function) >= 0;
                uint value = evaluate(Nth((uint)functions[function]), registers, ValueStore.EmptySub, next());
                Assert.Equal(ValKind.Lam, store.Nodes[value].Kind);
                Assert.Equal(open, store.Nodes[value].IsOpen);
            }
        }
    }
}
