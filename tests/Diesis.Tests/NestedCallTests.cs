// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Functions whose bodies call several functions of the same kind. The work grows with the term
/// and not with the number of paths through the calls.
/// </summary>
public sealed class NestedCallTests
{
    private static readonly NameTable Names = new();
    private static NameId N(string s) { lock (Names) return Names.FromParts(s); }

    // A body that applies one function several times, to arguments that are equal once they are
    // reduced, and so on down. A run of a plan leaves nothing behind, so a call of such a body
    // must take the way that remembers its terms.
    [Theory]
    [InlineData(2, 1)]
    [InlineData(3, 1)]
    [InlineData(9, 1)]
    [InlineData(3, 2)]
    [InlineData(9, 2)]
    public void Equal_calls_in_a_body_are_evaluated_once(int copies, int arity)
    {
        long Steps(int depth, int before)
        {
            var arena = new ExprArena(new LevelArena());
            var tc = new TypeChecker(new Env(), arena) { UseValueChecker = true };
            ExprId prop = arena.Sort(LevelArena.Zero), joined = prop;
            for (int i = 0; i < copies; i++) joined = arena.Forall(N("x"), prop, joined);
            tc.AddDeclaration(ConstantKind.Axiom, N("B"), [], joined, null);
            tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], prop, null);
            foreach (string name in new[] { "R", "S" }) tc.AddDeclaration(ConstantKind.Axiom, N(name), [], prop, null);
            tc.AddDeclaration(ConstantKind.Axiom, N("Q"), [], arena.Forall(N("x"), prop, prop), null);
            ExprId p = arena.Const(N("P"), []), x = arena.BVar(0), id = arena.Lam(N("x"), prop, x), second = arena.Lam(N("y"), prop, id);
            ExprId Pad(ExprId body) { for (int i = 1; i < arity; i++) body = arena.Lam(N("x"), prop, body); return body; }
            ExprId Apply(ExprId head, ExprId last) { for (int i = 1; i < arity; i++) head = arena.App(head, p); return arena.App(head, last); }
            ExprId function = Pad(id);
            for (int i = 0; i < depth; i++)
            {
                ExprId body = arena.Const(N("B"), []), argument = x;
                for (int k = 0; k < copies; k++)
                {
                    body = arena.App(body, Apply(function, argument));
                    // Two arguments at once, so that only the calls of the function have one.
                    argument = arena.App(arena.App(second, p), argument);
                }
                function = Pad(arena.Lam(N("x"), prop, body));
            }
            ExprId Joined(ExprId part, ExprId last)
            {
                ExprId result = arena.Const(N("B"), []);
                for (int k = 0; k < copies; k++) result = arena.App(result, k == copies - 1 ? last : part);
                return result;
            }
            long steps = 0;
            void Compare(ExprId argument)
            {
                ExprId expected = argument, wrong = arena.Const(N("R"), []);
                for (int i = 0; i < depth; i++) (expected, wrong) = (Joined(expected, expected), Joined(expected, wrong));
                Assert.True(tc.IsDefEq(Apply(function, argument), expected));
                steps += tc.TraverseStepsThisDeclaration;
                Assert.False(tc.IsDefEq(Apply(function, argument), wrong));
                steps += tc.TraverseStepsThisDeclaration;
            }
            ExprId Nested(int n) => n == 0 ? arena.Const(N("S"), []) : arena.App(arena.Const(N("Q"), []), Nested(n - 1));
            // Calls with other arguments bring each body closer to a plan, or past it.
            for (int i = 0; i < before; i++) Compare(Nested(i));
            Compare(p);
            return steps;
        }
        foreach (int before in new[] { 0, 1, 2, 5 })
        {
            long four = Steps(4, before), twelve = Steps(12, before);
            Assert.True(twelve < 6 * four + 200, $"{before}: {four}, {twelve}");
        }
    }
}
