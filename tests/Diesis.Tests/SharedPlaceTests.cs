// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Two terms far enough apart in the arena share a place in the table of values of one call and
/// in the table of compiled applications. Neither may get the value or the program of the other.
/// </summary>
public sealed class SharedPlaceTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private delegate uint Evaluator(ExprId term, ReadOnlySpan<uint> registers, uint sub, uint epoch);

    // A term has the place of its number in a table whose length is a power of two.
    private static uint Places(ValueChecker checker, string table)
        => (uint)((Array)typeof(ValueChecker).GetField(table, Hidden)!.GetValue(checker)!).Length;

    [Theory]
    [InlineData("_revMemo", true, false)]
    [InlineData("_revMemo", true, true)]
    [InlineData("_programs", false, false)]
    [InlineData("_programs", false, true)]
    public void Terms_with_one_place_keep_their_own_values(string table, bool oneCall, bool nested)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var checker = new TypeChecker(new Env(), arena) { UseValueChecker = true };
        NameId N(string name) => names.FromParts(name);
        ExprId C(string name) => arena.Const(N(name), []);
        ExprId type = arena.Sort(levels.Literal(1));
        void Axiom(string name, ExprId of) => checker.AddDeclaration(ConstantKind.Axiom, N(name), [], of, null);
        Axiom("T", type);
        ExprId t = C("T");
        ExprId Arrow(int arity)
        {
            ExprId of = t;
            for (int i = 0; i < arity; i++) of = arena.Forall(N("x"), t, of);
            return of;
        }

        for (int i = 0; i < 4; i++) Axiom("a" + i, t);
        Axiom("f", Arrow(1));
        Axiom("g", Arrow(2));
        checker.AddDeclaration(ConstantKind.Definition, N("d"), [], t, C("a0"));
        ExprId f = C("f"), g = C("g");
        ExprId Term(ExprId first, ExprId second) => arena.App(arena.App(g, nested ? arena.App(f, first) : first), second);

        // The parts of the second term come first, so that the term itself can be put where it is wanted.
        ExprId x = arena.BVar(0), y = arena.BVar(1);
        ExprId head = arena.App(g, nested ? arena.App(f, y) : y);
        ExprId one = Term(x, y);
        uint wanted = one.Value + Places(checker.ValueCheckerForTesting!, table) * TermNodes.Step;
        ExprId filler = C("a1");
        while (filler.Value + TermNodes.Step < wanted) filler = arena.App(f, filler);
        ExprId two = arena.App(head, x);
        Assert.Equal(wanted, two.Value);

        ValueChecker values = checker.ValueCheckerForTesting!;
        var evaluate = typeof(ValueChecker).GetMethod("EvalRev", Hidden)!.CreateDelegate<Evaluator>(values);
        var closed = typeof(ValueChecker).GetMethod("Eval", Hidden)!.CreateDelegate<Func<ExprId, uint, uint, uint>>(values);
        var next = typeof(ValueChecker).GetMethod("NextRevEpoch", Hidden)!.CreateDelegate<Func<uint>>(values);
        uint Atom(int i) => closed(C("a" + i), ValueStore.EmptyEnv, ValueStore.EmptySub);

        // Often enough that a program is compiled and used, with other values each time.
        for (int round = 0; round < 12; round++)
        {
            int a = round % 4, b = (round + 1 + round / 4) % 4;
            if (a == b) continue;
            uint[] registers = [Atom(b), Atom(a)];
            uint first = closed(Term(C("a" + a), C("a" + b)), ValueStore.EmptyEnv, ValueStore.EmptySub);
            uint second = closed(Term(C("a" + b), C("a" + a)), ValueStore.EmptyEnv, ValueStore.EmptySub);
            Assert.NotEqual(first, second);
            uint epoch = next();
            uint Epoch() => oneCall ? epoch : next();
            Assert.Equal(first, evaluate(one, registers, ValueStore.EmptySub, Epoch()));
            Assert.Equal(second, evaluate(two, registers, ValueStore.EmptySub, Epoch()));
            Assert.Equal(second, evaluate(two, registers, ValueStore.EmptySub, Epoch()));
            Assert.Equal(first, evaluate(one, registers, ValueStore.EmptySub, Epoch()));
        }
    }
}
