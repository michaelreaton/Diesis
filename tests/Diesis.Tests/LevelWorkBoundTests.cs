// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Universe-level work is bounded by the same things as the rest of the kernel: the step
/// ceiling a caller sets, and the stack of the checking thread.
/// </summary>
/// <remarks>
/// Complete <c>imax</c> splitting branches two ways per parameter, so one comparison of two
/// sorts can take exponentially many steps while counting as one step of definitional
/// equality. A ceiling that does not see those steps does not bound the declaration.
/// </remarks>
public sealed class LevelWorkBoundTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena);
        }

        public LevelId P(string name) => Levels.Param(Names.FromParts(name));

        /// <summary><c>max (imax w u1) (max (imax w u2) ...)</c>: one split per <c>ui</c>.</summary>
        public LevelId Splitting(int parameters)
        {
            LevelId w = P("w");
            LevelId result = Levels.IMax(w, P("u1"));
            for (int i = 2; i <= parameters; i++)
                result = Levels.Max(result, Levels.IMax(w, P("u" + i)));
            return result;
        }
    }

    private static Exception? OnStackOf(int bytes, Action check)
    {
        Exception? thrown = null;
        var thread = new System.Threading.Thread(
            () =>
            {
                try { check(); }
                catch (Exception ex) { thrown = ex; }
            },
            bytes);
        thread.Start();
        thread.Join();
        return thrown;
    }

    [Fact]
    public void Level_comparison_steps_count_against_the_step_ceiling()
    {
        // Without a ceiling the comparison is decided.
        var f = new Fixture();
        LevelId l = f.Splitting(12);
        f.Tc.ResetFuel();
        Assert.False(f.Tc.IsDefEq(f.Arena.Sort(l), f.Arena.Sort(f.Levels.Max(l, f.P("z")))));

        // A ceiling far above the reduction steps it needs and far below its level steps
        // declines it.
        var g = new Fixture();
        LevelId l2 = g.Splitting(12);
        g.Tc.ResetFuel(100);
        Assert.Throws<BudgetExceededException>(
            () => g.Tc.IsDefEq(g.Arena.Sort(l2), g.Arena.Sort(g.Levels.Max(l2, g.P("z")))));
    }

    [Fact]
    public void Comparing_an_atom_with_a_normalized_maximum_visits_each_node_once()
    {
        var f = new Fixture();
        const int terms = 128;
        LevelId maximum = LevelArena.Zero;
        LevelId last = default;
        for (int i = 0; i < terms; i++)
        {
            last = f.P("u" + i);
            maximum = f.Levels.Max(maximum, last);
        }

        // Normalization orders these parameters by id, so the match comes last.
        // There are n parameters and n - 1 max nodes. Count only comparison work.
        maximum = f.Levels.Normalize(maximum);
        int steps = 0;
        Assert.True(f.Levels.Leq(last, maximum, () => steps++));
        Assert.Equal(2 * terms - 1, steps);
    }

    [Fact]
    public void Level_normalisation_deeper_than_the_stack_is_declined()
    {
        var levels = new LevelArena();
        LevelId deep = levels.Param(new NameTable().FromParts("u"));
        for (int i = 0; i < 200_000; i++) deep = levels.Max(levels.Succ(deep), deep);

        Exception? thrown = OnStackOf(256 * 1024, () => levels.Normalize(deep));

        Assert.IsType<BudgetExceededException>(thrown);
    }
}
