// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// <see cref="LevelArena.Leq"/> must agree with a brute-force semantic model.
/// </summary>
/// <remarks>
/// Universe comparison is the single most bug-prone corner of a Lean kernel and the one
/// place independent checkers are known to diverge theoretically. So it is not enough to
/// test that it looks right; we evaluate both sides as integers under every assignment of
/// the universe parameters in a range and confirm the symbolic answer matches the semantic
/// one.
///
/// The range must be wide enough that "no counterexample found" really means "no
/// counterexample exists". Level expressions are monotone and piecewise-linear with unit
/// slopes, so violations, if any, are realized once the range exceeds the largest constant
/// offset plus the number of parameters. <see cref="Range"/> is set well above that for the
/// corpus we generate.
/// </remarks>
public sealed class LevelSemanticTests
{
    /// <summary>Universe parameters are assigned every value in 0..Range inclusive.</summary>
    private const int Range = 12;

    /// <summary>Narrower range for higher parameter counts, to keep the product finite.</summary>
    private const int MidRange = 8;

    /// <summary>Narrowest range, for the highest parameter count and smallest corpus.</summary>
    private const int NarrowRange = 7;

    private static (LevelArena Arena, NameTable Names, LevelId[] Params) Setup(int paramCount)
    {
        var names = new NameTable();
        var arena = new LevelArena();
        var ps = new LevelId[paramCount];
        for (int i = 0; i < paramCount; i++)
            ps[i] = arena.Param(names.FromParts("u" + i));
        return (arena, names, ps);
    }

    /// <summary>Interprets a level as a natural number under an assignment of its parameters.</summary>
    private static int Eval(LevelArena a, LevelId l, IReadOnlyDictionary<int, int> sigma)
    {
        switch (a.Kind(l))
        {
            case LevelKind.Zero:
                return 0;
            case LevelKind.Succ:
                return Eval(a, a.ChildA(l), sigma) + 1;
            case LevelKind.Max:
                return Math.Max(Eval(a, a.ChildA(l), sigma), Eval(a, a.ChildB(l), sigma));
            case LevelKind.IMax:
            {
                int rhs = Eval(a, a.ChildB(l), sigma);
                return rhs == 0 ? 0 : Math.Max(Eval(a, a.ChildA(l), sigma), rhs);
            }
            case LevelKind.Param:
                return sigma[a.ParamName(l).Value];
            default:
                throw new InvalidOperationException($"Cannot evaluate level kind {a.Kind(l)}.");
        }
    }

    /// <summary>Enumerates every assignment of the given parameters to 0..<see cref="Range"/>.</summary>
    private static IEnumerable<Dictionary<int, int>> Assignments(LevelArena a, LevelId[] ps, int range = Range)
    {
        var keys = new int[ps.Length];
        for (int i = 0; i < ps.Length; i++)
            keys[i] = a.ParamName(ps[i]).Value;

        var values = new int[ps.Length];
        while (true)
        {
            var sigma = new Dictionary<int, int>(ps.Length);
            for (int i = 0; i < ps.Length; i++)
                sigma[keys[i]] = values[i];
            yield return sigma;

            int carry = 0;
            while (carry < ps.Length)
            {
                if (++values[carry] <= range) break;
                values[carry] = 0;
                carry++;
            }
            if (carry == ps.Length) yield break;
        }
    }

    /// <summary>
    /// Generates every level expression up to a node budget, then deterministically
    /// subsamples to <paramref name="cap"/> so the pairwise test stays fast.
    /// </summary>
    /// <remarks>
    /// Subsampling strides through the generated list rather than truncating it, so the
    /// sample keeps the deep and structurally complex expressions instead of only the
    /// small ones that happen to be interned first.
    /// </remarks>
    private static List<LevelId> Corpus(LevelArena a, LevelId[] ps, int maxSize, int cap = int.MaxValue)
    {
        var atoms = new List<LevelId> { LevelArena.Zero };
        atoms.AddRange(ps);

        var bySize = new List<List<LevelId>> { new(), atoms };
        var seen = new HashSet<LevelId>(atoms);
        var all = new List<LevelId>(atoms);

        for (int size = 2; size <= maxSize; size++)
        {
            var cur = new List<LevelId>();
            void Add(LevelId l)
            {
                if (seen.Add(l)) { cur.Add(l); all.Add(l); }
            }

            foreach (LevelId x in bySize[size - 1])
                Add(a.Succ(x));

            for (int i = 1; i <= size - 2; i++)
            {
                int j = size - 1 - i;
                if (j < 1 || j >= bySize.Count) continue;
                foreach (LevelId x in bySize[i])
                foreach (LevelId y in bySize[j])
                {
                    Add(a.Max(x, y));
                    Add(a.IMax(x, y));
                }
            }

            bySize.Add(cur);
        }

        all.Sort((x, y) => x.Value.CompareTo(y.Value));

        if (all.Count <= cap)
            return all;

        var sampled = new List<LevelId>(cap);
        double stride = (double)all.Count / cap;
        for (int i = 0; i < cap; i++)
            sampled.Add(all[(int)(i * stride)]);
        return sampled;
    }

    /// <summary>Longest chain of successors anywhere in a level, i.e. its largest constant offset.</summary>
    private static int MaxSuccChain(LevelArena a, LevelId l)
    {
        int here = 0;
        LevelId cur = l;
        while (a.Kind(cur) == LevelKind.Succ) { here++; cur = a.ChildA(cur); }

        int deeper = a.Kind(cur) switch
        {
            LevelKind.Max or LevelKind.IMax =>
                Math.Max(MaxSuccChain(a, a.ChildA(cur)), MaxSuccChain(a, a.ChildB(cur))),
            _ => 0,
        };

        return Math.Max(here, deeper);
    }

    /// <summary>
    /// Guards the test itself: the assignment range must be wide enough that "no
    /// counterexample found in range" really means "no counterexample exists".
    /// </summary>
    /// <remarks>
    /// This assertion exists because the naive version of this test is unsound in a way that
    /// silently reports success. A corpus containing <c>imax(u0, u1) &lt;= u1+3</c> needs
    /// u0 to reach 5 before the counterexample appears; with a range of 0..4 the model
    /// concludes the two levels are ordered when they are not, and then blames the kernel.
    /// Deriving the required range from the corpus rather than guessing it is the fix.
    /// </remarks>
    private static void AssertRangeIsAdequate(LevelArena a, List<LevelId> corpus, int range)
    {
        int maxOffset = 0;
        foreach (LevelId l in corpus)
            maxOffset = Math.Max(maxOffset, MaxSuccChain(a, l));

        Assert.True(
            range >= maxOffset + 2,
            $"The assignment range 0..{range} is too narrow for a corpus whose largest " +
            $"constant offset is {maxOffset}. A genuine counterexample could lie outside the " +
            $"range, which would make the model report agreement that is not there. " +
            $"Need a range of at least {maxOffset + 2}.");
    }

    [Fact]
    public void Leq_agrees_with_the_semantic_model_over_two_parameters()
    {
        (LevelArena a, NameTable names, LevelId[] ps) = Setup(2);
        List<LevelId> corpus = Corpus(a, ps, maxSize: 7, cap: 500);
        var sigmas = new List<Dictionary<int, int>>(Assignments(a, ps, Range));

        AssertRangeIsAdequate(a, corpus, Range);
        Assert.True(corpus.Count >= 300, $"corpus too small to be meaningful: {corpus.Count}");

        int checkedPairs = 0;
        foreach (LevelId x in corpus)
        foreach (LevelId y in corpus)
        {
            bool semantic = true;
            foreach (Dictionary<int, int> sigma in sigmas)
            {
                if (Eval(a, x, sigma) > Eval(a, y, sigma)) { semantic = false; break; }
            }

            bool symbolic = a.Leq(x, y);
            checkedPairs++;

            Assert.True(
                symbolic == semantic,
                $"Leq disagreed with the semantic model.\n" +
                $"  x        = {a.Format(x, names)}\n" +
                $"  y        = {a.Format(y, names)}\n" +
                $"  symbolic = {symbolic}\n" +
                $"  semantic = {semantic} (over all assignments in 0..{Range})");
        }

        Assert.True(checkedPairs > 10_000, $"expected a substantial number of pairs, got {checkedPairs}");
    }

    [Fact]
    public void Leq_agrees_with_the_semantic_model_over_three_parameters()
    {
        (LevelArena a, NameTable names, LevelId[] ps) = Setup(3);
        List<LevelId> corpus = Corpus(a, ps, maxSize: 5, cap: 250);
        var sigmas = new List<Dictionary<int, int>>(Assignments(a, ps, MidRange));

        AssertRangeIsAdequate(a, corpus, MidRange);

        foreach (LevelId x in corpus)
        foreach (LevelId y in corpus)
        {
            bool semantic = true;
            foreach (Dictionary<int, int> sigma in sigmas)
            {
                if (Eval(a, x, sigma) > Eval(a, y, sigma)) { semantic = false; break; }
            }

            Assert.True(
                a.Leq(x, y) == semantic,
                $"Leq disagreed with the semantic model.\n" +
                $"  x = {a.Format(x, names)}\n" +
                $"  y = {a.Format(y, names)}\n" +
                $"  symbolic = {a.Leq(x, y)}, semantic = {semantic}");
        }
    }

    /// <summary>
    /// Four universe parameters, every assignment in 0..4.
    /// </summary>
    [Fact]
    public void Leq_agrees_with_the_semantic_model_over_four_parameters()
    {
        (LevelArena a, NameTable names, LevelId[] ps) = Setup(4);
        List<LevelId> corpus = Corpus(a, ps, maxSize: 4, cap: 90);
        var sigmas = new List<Dictionary<int, int>>(Assignments(a, ps, NarrowRange));

        AssertRangeIsAdequate(a, corpus, NarrowRange);
        Assert.Equal(4096, sigmas.Count);   // 8^4

        foreach (LevelId x in corpus)
        foreach (LevelId y in corpus)
        {
            bool semantic = true;
            foreach (Dictionary<int, int> sigma in sigmas)
            {
                if (Eval(a, x, sigma) > Eval(a, y, sigma)) { semantic = false; break; }
            }

            bool symbolic = a.Leq(x, y);
            Assert.True(
                symbolic == semantic,
                $"Leq disagreed with the semantic model.\n" +
                $"  x = {a.Format(x, names)}\n" +
                $"  y = {a.Format(y, names)}\n" +
                $"  symbolic = {symbolic}, semantic = {semantic} (assignments in 0..{NarrowRange})");
        }
    }

    [Fact]
    public void Leq_is_reflexive_and_Equiv_is_symmetric()
    {
        (LevelArena a, _, LevelId[] ps) = Setup(2);
        foreach (LevelId x in Corpus(a, ps, maxSize: 7, cap: 500))
        {
            Assert.True(a.Leq(x, x));
            Assert.True(a.Equiv(x, x));
        }
    }

    [Fact]
    public void Normalization_is_idempotent()
    {
        (LevelArena a, _, LevelId[] ps) = Setup(3);
        foreach (LevelId x in Corpus(a, ps, maxSize: 5, cap: 300))
        {
            LevelId n1 = a.Normalize(x);
            LevelId n2 = a.Normalize(n1);
            Assert.Equal(n1, n2);
        }
    }

    [Fact]
    public void Normalization_preserves_meaning()
    {
        (LevelArena a, NameTable names, LevelId[] ps) = Setup(2);
        var sigmas = new List<Dictionary<int, int>>(Assignments(a, ps));

        foreach (LevelId x in Corpus(a, ps, maxSize: 7, cap: 500))
        {
            LevelId n = a.Normalize(x);
            foreach (Dictionary<int, int> sigma in sigmas)
            {
                Assert.True(
                    Eval(a, x, sigma) == Eval(a, n, sigma),
                    $"normalization changed meaning: {a.Format(x, names)} -> {a.Format(n, names)}");
            }
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_split_under_successor_and_max_uses_the_parameter_of_each_fork(bool distribute)
    {
        (LevelArena parent, _, LevelId[] ps) = Setup(2);
        LevelId u = ps[0], v = ps[1];
        LevelId next = parent.Succ(u);
        LevelId fallback = parent.Succ(v);
        parent.Freeze();
        LevelArena first = parent.ForkReusable();
        LevelArena second = parent.ForkReusable();
        LevelId Right(LevelArena arena, LevelId parameter)
        {
            LevelId conditional = arena.IMax(next, parameter);
            return distribute
                ? arena.Max(arena.Succ(fallback), arena.Succ(conditional))
                : arena.Succ(arena.Max(fallback, conditional));
        }

        // Both forks allocate the same ids. For parameter u, either u is zero
        // and v+1 covers u+1, or imax supplies u+1. With v instead, u=1,
        // v=0 is a counterexample. The split must precede either max branch.
        LevelId a = Right(first, u);
        LevelId b = Right(second, v);
        Assert.Equal(a, b);
        Assert.True(first.Leq(first.Succ(next), a));
        Assert.False(second.Leq(second.Succ(next), b));
    }

    [Fact]
    public void Deeply_nested_imax_is_decided_and_agrees_with_the_semantics()
    {
        (LevelArena a, _, LevelId[] ps) = Setup(4);

        // imax(u0, imax(u1, imax(u2, imax(u3, ...)))) — the shape that forces repeated
        // case splitting. Complete splitting is exponential in the number of distinct
        // parameters, and it always ends: each split removes an imax. There is no step limit,
        // so the comparison must decide, and decide what the semantics says.
        LevelId nested = ps[3];
        for (int i = 0; i < 12; i++)
            nested = a.IMax(ps[i % 4], nested);

        LevelId other = a.Max(a.Succ(ps[0]), a.IMax(ps[1], ps[2]));

        var sigmas = new List<Dictionary<int, int>>(Assignments(a, ps, NarrowRange));
        bool semanticallyBelow = sigmas.TrueForAll(s => Eval(a, nested, s) <= Eval(a, other, s));
        bool semanticallyAbove = sigmas.TrueForAll(s => Eval(a, other, s) <= Eval(a, nested, s));

        Assert.Equal(semanticallyBelow, a.Leq(nested, other));
        Assert.Equal(semanticallyAbove, a.Leq(other, nested));
        Assert.True(a.Equiv(nested, nested));
    }

    [Fact]
    public void Known_identities_hold()
    {
        (LevelArena a, NameTable names, LevelId[] ps) = Setup(2);
        LevelId u = ps[0], v = ps[1];
        LevelId zero = LevelArena.Zero;

        // imax a 0 = 0
        Assert.True(a.Equiv(a.IMax(u, zero), zero));

        // imax a a = a
        Assert.True(a.Equiv(a.IMax(u, u), u));

        // imax a (b+1) = max a (b+1)
        Assert.True(a.Equiv(a.IMax(u, a.Succ(v)), a.Max(u, a.Succ(v))));

        // max is commutative, associative, idempotent
        Assert.True(a.Equiv(a.Max(u, v), a.Max(v, u)));
        Assert.True(a.Equiv(a.Max(u, u), u));

        // u <= max u v, and max u v is not <= u in general
        Assert.True(a.Leq(u, a.Max(u, v)));
        Assert.False(a.Leq(a.Max(u, v), u));

        // 0 <= anything; nothing but 0 is <= 0
        Assert.True(a.Leq(zero, u));
        Assert.False(a.Leq(u, zero));

        // u <= u+1 but not u+1 <= u
        Assert.True(a.Leq(u, a.Succ(u)));
        Assert.False(a.Leq(a.Succ(u), u));

        // A numeral is subsumed: max(u+2, 1) = u+2, because u >= 0 gives u+2 >= 2 >= 1
        Assert.True(a.Equiv(a.Max(a.Succ(a.Succ(u)), a.Literal(1)), a.Succ(a.Succ(u))));

        // Not equal levels are not equivalent
        Assert.False(a.Equiv(u, v));
        Assert.False(a.Equiv(u, a.Succ(u)));

        _ = names;
    }
}
