// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Methods compiled into their callers make some recursive frames larger. A proof that needs more
/// stack than there is must still be declined, a wrong one never accepted at any depth, and the
/// checker must work as before afterwards.
/// </summary>
public sealed class Round36Slot277Tests
{
    private enum Shape { Calls, Lambdas, Lets, Pairs }

    private sealed class Fixture
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        private readonly ExprArena _arena;
        private readonly TypeChecker _tc;
        private readonly ExprId _d, _a, _b, _d2;
        private int _count;

        internal Fixture()
        {
            _arena = new ExprArena(_levels);
            _tc = new TypeChecker(new Env(), _arena) { UseValueChecker = true };
            _d = Axiom("D", _arena.Sort(_levels.Literal(1)));
            _a = Axiom("a", _d);
            _b = Axiom("b", _d);
            _d2 = Pi(_d, Pi(_d, _d));
            Axiom("P", Pi(_d, _arena.Sort(LevelArena.Zero)));
            Axiom("Q", Pi(_d2, _arena.Sort(LevelArena.Zero)));
            Axiom("f", _d2);
            Axiom("pa", App(C("P"), _a));
            Define("same", Pi(_d, _d), Lam(_d, _arena.BVar(0)));
            Define("first", _d2, Lam(_d, Lam(_d, _arena.BVar(1))));
        }

        private NameId N(string s) => _names.FromParts(s);
        private ExprId C(string s) => _arena.Const(N(s), []);
        private ExprId Pi(ExprId domain, ExprId body) => _arena.Forall(N("x"), domain, body);
        private ExprId Lam(ExprId domain, ExprId body) => _arena.Lam(N("x"), domain, body);
        private ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = _arena.App(f, argument);
            return f;
        }
        private ExprId Axiom(string name, ExprId type)
        {
            _tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }
        private void Define(string name, ExprId type, ExprId value) => _tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        // A term of type D that is `end` after `depth` steps.
        private ExprId Term(Shape shape, int depth, ExprId end)
        {
            ExprId t = end;
            for (int i = 0; i < depth; i++)
            {
                t = shape switch
                {
                    Shape.Calls => App(C("same"), t),
                    Shape.Lambdas => App(Lam(_d, App(C("first"), _arena.BVar(0), _arena.BVar(0))), t),
                    Shape.Lets => _arena.Let(N("x"), _d, t, App(C("same"), _arena.BVar(0))),
                    _ => App(C("first"), t, App(C("f"), t, _b)),
                };
            }
            return t;
        }

        /// <summary>True: accepted. False: refused as wrong. Null: declined.</summary>
        internal bool? Check(Shape shape, int depth, bool right)
        {
            ExprId type = App(C("P"), Term(shape, depth, right ? _a : _b));
            try
            {
                _tc.AddDeclaration(ConstantKind.Theorem, N("t" + _count++), [], type, C("pa"));
                return true;
            }
            catch (TypeCheckException) { return false; }
            catch (BudgetExceededException) { return null; }
        }
    }

    [Theory]
    [InlineData(192)]
    [InlineData(256)]
    [InlineData(1024)]
    public void Depth_declines_or_answers_and_never_accepts_a_wrong_proof(int kilobytes)
    {
        int accepted = 0, refused = 0, declined = 0;
        Exception? failure = null;
        var thread = new Thread(() =>
        {
            try
            {
                foreach (Shape shape in Enum.GetValues<Shape>())
                {
                    var f = new Fixture();
                    foreach (int depth in (int[])[1, 40, 90, 200, 450, 1_000, 2_300, 5_000, 40_000])
                    {
                        bool? right = f.Check(shape, depth, right: true), wrong = f.Check(shape, depth, right: false);
                        Assert.True(right is not false, $"{shape} {depth}: a right proof was refused");
                        Assert.True(wrong is not true, $"{shape} {depth}: a wrong proof was accepted");
                        if (right is null) declined++; else accepted++;
                        if (wrong is null) declined++; else refused++;

                        // Whatever ended the last two, small ones get their answers.
                        Assert.True(f.Check(shape, 3, right: true));
                        Assert.False(f.Check(shape, 3, right: false));
                    }
                }
            }
            catch (Exception ex) { failure = ex; }
        }, maxStackSize: kilobytes * 1024);
        thread.Start();
        thread.Join();

        Assert.Null(failure);
        Assert.True(accepted > 0 && refused > 0, $"{accepted} accepted, {refused} refused");
        Assert.True(kilobytes > 256 || declined > 0, "nothing reached the stack limit");
    }
}
