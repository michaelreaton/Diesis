// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Structural short-circuits in <see cref="LevelArena.Leq"/> and <c>imax</c> absorption in
/// wide normalized maxima avoid exponential splitting on common universe patterns while
/// preserving exact equivalence with semantic evaluation and the baseline splitting algorithm.
/// </summary>
public sealed class LevelImaxBoundTests
{
    private static LevelId[] MakeParams(LevelArena levels, NameTable names, int count, string prefix = "u")
    {
        var ps = new LevelId[count];
        for (int i = 0; i < count; i++)
            ps[i] = levels.Param(names.FromParts(prefix + i));
        return ps;
    }

    [Fact]
    public void Imax_max_subset_leq_avoids_exponential_splitting()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        LevelId w = levels.Param(names.FromParts("w"));
        LevelId z = levels.Param(names.FromParts("z"));
        LevelId[] us = MakeParams(levels, names, 28);

        LevelId lhs = levels.IMax(w, us[0]);
        for (int i = 1; i < us.Length; i++)
            lhs = levels.Max(lhs, levels.IMax(w, us[i]));
        LevelId rhs = levels.Max(lhs, z);

        int steps = 0;
        Assert.True(levels.Leq(lhs, rhs, () =>
        {
            if (++steps > 50_000)
                throw new InvalidOperationException($"Exceeded 50,000 level comparison steps.");
        }));
        Assert.True(steps < 5_000, $"Expected polynomial steps for imax-max subset leq, got {steps}.");
    }

    [Fact]
    public void Wide_max_absorbs_bounded_imax_operands_in_equiv()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        LevelId w = levels.Param(names.FromParts("w"));
        LevelId[] us = MakeParams(levels, names, 28);

        LevelId a = w;
        for (int i = 0; i < us.Length; i++)
            a = levels.Max(a, us[i]);

        LevelId b = a;
        for (int i = 0; i < us.Length; i++)
            b = levels.Max(b, levels.IMax(w, us[i]));

        int steps = 0;
        Assert.True(levels.Equiv(a, b, () =>
        {
            if (++steps > 50_000)
                throw new InvalidOperationException($"Exceeded 50,000 level comparison steps.");
        }));
        Assert.True(steps < 5_000, $"Expected bounded steps for wide imax absorption equiv, got {steps}.");
    }

    [Fact]
    public void Non_subset_imax_max_comparison_remains_false()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        LevelId w = levels.Param(names.FromParts("w"));
        LevelId z = levels.Param(names.FromParts("z"));
        LevelId[] us = MakeParams(levels, names, 20);

        LevelId lhs = levels.IMax(w, us[0]);
        for (int i = 1; i < us.Length; i++)
            lhs = levels.Max(lhs, levels.IMax(w, us[i]));
        LevelId rhs = levels.Max(lhs, z);

        Assert.False(levels.Leq(rhs, lhs));
        Assert.False(levels.Equiv(lhs, rhs));

        LevelId a = levels.Succ(w);
        LevelId b = w;
        for (int i = 0; i < us.Length; i++)
        {
            a = levels.Max(a, us[i]);
            b = levels.Max(b, us[i]);
            b = levels.Max(b, levels.IMax(w, us[i]));
        }

        Assert.False(levels.Leq(a, b));
        Assert.False(levels.Equiv(a, b));
    }

    [Fact]
    public void Nested_imax_upper_bound_avoids_exponential_splitting_and_preserves_refusal()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        LevelId v = levels.Param(names.FromParts("v"));
        LevelId[] us = MakeParams(levels, names, 24);

        LevelId nested = levels.Succ(v);
        LevelId upper = levels.Succ(v);
        LevelId lower = v;
        for (int i = 0; i < us.Length; i++)
        {
            nested = levels.IMax(nested, us[i]);
            upper = levels.Max(upper, us[i]);
            lower = levels.Max(lower, us[i]);
        }

        int steps = 0;
        Assert.True(levels.Leq(nested, upper, () =>
        {
            if (++steps > 50_000)
                throw new InvalidOperationException($"Exceeded 50,000 level comparison steps.");
        }));
        Assert.True(steps < 5_000, $"Expected polynomial steps for nested imax upper bound, got {steps}.");
        Assert.False(levels.Leq(nested, lower));
    }

    [Fact]
    public void Random_level_pairs_match_semantic_model_and_baseline_splitting()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        LevelId[] ps = MakeParams(levels, names, 4);
        var rng = new Random(20261225);

        LevelId Gen(int depth)
        {
            if (depth <= 0)
            {
                int leaf = rng.Next(ps.Length + 1);
                return leaf == 0 ? LevelArena.Zero : ps[leaf - 1];
            }

            return rng.Next(6) switch
            {
                0 => LevelArena.Zero,
                1 => ps[rng.Next(ps.Length)],
                2 => levels.Succ(Gen(depth - 1)),
                3 => levels.Max(Gen(depth - 1), Gen(depth - 1)),
                4 => levels.IMax(Gen(depth - 1), Gen(depth - 1)),
                _ => levels.Max(levels.IMax(Gen(depth - 1), ps[rng.Next(ps.Length)]), Gen(depth - 1)),
            };
        }

        for (int i = 0; i < 2_000; i++)
        {
            int depth = 1 + (i % 4);
            LevelId a = Gen(depth);
            LevelId b = Gen(depth);

            bool actualLeq = levels.Leq(a, b);
            bool actualEquiv = levels.Equiv(a, b);
            bool baselineLeq = BaselineLeq(levels, a, b);
            bool baselineEquiv = baselineLeq && BaselineLeq(levels, b, a);
            int bound = Math.Max(MaxSuccDepth(levels, a), MaxSuccDepth(levels, b)) + ps.Length + 1;
            bool semanticLeq = SemanticLeq(levels, a, b, ps, bound);
            bool semanticEquiv = semanticLeq && SemanticLeq(levels, b, a, ps, bound);

            Assert.True(actualLeq == baselineLeq && actualLeq == semanticLeq,
                $"Leq mismatch at pair {i}: actual={actualLeq}, baseline={baselineLeq}, semantic={semanticLeq}, " +
                $"a={levels.Format(a, names)}, b={levels.Format(b, names)}");
            Assert.True(actualEquiv == baselineEquiv && actualEquiv == semanticEquiv,
                $"Equiv mismatch at pair {i}: actual={actualEquiv}, baseline={baselineEquiv}, semantic={semanticEquiv}, " +
                $"a={levels.Format(a, names)}, b={levels.Format(b, names)}");
        }
    }

    [Fact]
    public void Random_wide_max_pairs_above_inline_threshold_match_semantic_model()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        LevelId[] ps = MakeParams(levels, names, 4);
        var rng = new Random(1732026);

        LevelId GenAtom()
        {
            int k = rng.Next(6);
            LevelId baseLv = k switch
            {
                0 => LevelArena.Zero,
                1 or 2 => ps[rng.Next(ps.Length)],
                3 or 4 => levels.IMax(ps[rng.Next(ps.Length)], ps[rng.Next(ps.Length)]),
                _ => levels.IMax(levels.Succ(ps[rng.Next(ps.Length)]), ps[rng.Next(ps.Length)]),
            };
            int off = rng.Next(3);
            for (int i = 0; i < off; i++) baseLv = levels.Succ(baseLv);
            return baseLv;
        }

        LevelId GenWide(int terms)
        {
            LevelId cur = GenAtom();
            for (int i = 1; i < terms; i++)
                cur = levels.Max(cur, GenAtom());
            return cur;
        }

        for (int i = 0; i < 200; i++)
        {
            int termsA = 17 + (i % 8);
            int termsB = 17 + ((i * 3) % 8);
            LevelId a = GenWide(termsA);
            LevelId b = GenWide(termsB);

            bool actualLeq = levels.Leq(a, b);
            bool actualEquiv = levels.Equiv(a, b);
            int bound = Math.Max(MaxSuccDepth(levels, a), MaxSuccDepth(levels, b)) + ps.Length + 1;
            bool semanticLeq = SemanticLeq(levels, a, b, ps, bound);
            bool semanticEquiv = semanticLeq && SemanticLeq(levels, b, a, ps, bound);

            Assert.True(actualLeq == semanticLeq,
                $"Wide Leq mismatch at pair {i}: actual={actualLeq}, semantic={semanticLeq}");
            Assert.True(actualEquiv == semanticEquiv,
                $"Wide Equiv mismatch at pair {i}: actual={actualEquiv}, semantic={semanticEquiv}");
        }
    }

    // Reference implementation of the pre-repair LeqCore (case-splits any imax before structural rules).
    private static bool BaselineLeq(LevelArena levels, LevelId a, LevelId b)
        => BaselineLeqCore(levels, levels.Normalize(a), levels.Normalize(b), 0);

    private static bool BaselineLeqCore(LevelArena levels, LevelId l, LevelId r, int diff)
    {
        if (l == r && diff >= 0) return true;
        if (FindAnyIMaxParam(levels, l, out LevelId param) || FindAnyIMaxParam(levels, r, out param))
        {
            LevelId l0 = levels.Normalize(levels.Substitute(l, param, LevelArena.Zero));
            LevelId r0 = levels.Normalize(levels.Substitute(r, param, LevelArena.Zero));
            if (!BaselineLeqCore(levels, l0, r0, diff)) return false;
            LevelId s = levels.Succ(param);
            LevelId l1 = levels.Normalize(levels.Substitute(l, param, s));
            LevelId r1 = levels.Normalize(levels.Substitute(r, param, s));
            return BaselineLeqCore(levels, l1, r1, diff);
        }

        LevelKind kl = levels.Kind(l), kr = levels.Kind(r);
        if (kl == LevelKind.Zero && diff >= 0) return true;
        if (kr == LevelKind.Zero && diff < 0) return false;
        if (kl == LevelKind.Succ) return BaselineLeqCore(levels, levels.ChildA(l), r, diff - 1);
        if (kr == LevelKind.Succ) return BaselineLeqCore(levels, l, levels.ChildA(r), diff + 1);
        if (kl == LevelKind.Max)
            return BaselineLeqCore(levels, levels.ChildA(l), r, diff)
                && BaselineLeqCore(levels, levels.ChildB(l), r, diff);
        if (kr == LevelKind.Max)
            return BaselineLeqCore(levels, l, levels.ChildA(r), diff)
                || BaselineLeqCore(levels, l, levels.ChildB(r), diff);
        if (kl is LevelKind.Param or LevelKind.MVar && kr is LevelKind.Param or LevelKind.MVar)
            return l == r && diff >= 0;
        return false;
    }

    private static bool FindAnyIMaxParam(LevelArena levels, LevelId l, out LevelId param)
    {
        switch (levels.Kind(l))
        {
            case LevelKind.Succ:
                return FindAnyIMaxParam(levels, levels.ChildA(l), out param);
            case LevelKind.Max:
                return FindAnyIMaxParam(levels, levels.ChildA(l), out param)
                    || FindAnyIMaxParam(levels, levels.ChildB(l), out param);
            case LevelKind.IMax:
                param = levels.ChildB(l);
                return true;
            default:
                param = default;
                return false;
        }
    }

    private static int MaxSuccDepth(LevelArena levels, LevelId l)
    {
        int here = 0;
        LevelId cur = l;
        while (levels.Kind(cur) == LevelKind.Succ) { here++; cur = levels.ChildA(cur); }
        int deeper = levels.Kind(cur) switch
        {
            LevelKind.Max or LevelKind.IMax =>
                Math.Max(MaxSuccDepth(levels, levels.ChildA(cur)), MaxSuccDepth(levels, levels.ChildB(cur))),
            _ => 0,
        };
        return here + deeper;
    }

    private static int Eval(LevelArena levels, LevelId l, int[] values, int[] paramIds)
    {
        switch (levels.Kind(l))
        {
            case LevelKind.Zero: return 0;
            case LevelKind.Succ: return Eval(levels, levels.ChildA(l), values, paramIds) + 1;
            case LevelKind.Max:
                return Math.Max(Eval(levels, levels.ChildA(l), values, paramIds),
                                Eval(levels, levels.ChildB(l), values, paramIds));
            case LevelKind.IMax:
            {
                int rhs = Eval(levels, levels.ChildB(l), values, paramIds);
                return rhs == 0 ? 0 : Math.Max(Eval(levels, levels.ChildA(l), values, paramIds), rhs);
            }
            case LevelKind.Param:
            {
                int id = levels.ParamName(l).Value;
                for (int i = 0; i < paramIds.Length; i++)
                    if (paramIds[i] == id) return values[i];
                throw new InvalidOperationException($"Unknown param {id}.");
            }
            default:
                throw new InvalidOperationException($"Cannot evaluate {levels.Kind(l)}.");
        }
    }

    private static bool SemanticLeq(LevelArena levels, LevelId a, LevelId b, LevelId[] ps, int range)
    {
        var paramIds = new int[ps.Length];
        for (int i = 0; i < ps.Length; i++) paramIds[i] = levels.ParamName(ps[i]).Value;
        var values = new int[ps.Length];
        while (true)
        {
            if (Eval(levels, a, values, paramIds) > Eval(levels, b, values, paramIds))
                return false;
            int carry = 0;
            while (carry < ps.Length)
            {
                if (++values[carry] <= range) break;
                values[carry] = 0;
                carry++;
            }
            if (carry == ps.Length) return true;
        }
    }
}
