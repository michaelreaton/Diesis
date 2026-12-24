// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What one declaration leaves for the next: its opened binders, its list of universe parameters
/// and its place in the environment. Every case runs over loaded terms in one array, where a
/// shared prefix is followed without evaluating, and over terms in blocks, where it is not, and
/// must accept and refuse the same declarations.
/// </summary>
/// <remarks>
/// Each test fails under one way of the reuse going wrong: a prefix kept under parameters that
/// the next declaration does not declare, a prefix taken from another domain in the same slot, a
/// lambda whose domain is another one, a list of parameters recognized by its array after the
/// caller wrote to it, a prefix that outlives a refused declaration, a constant added twice.
/// </remarks>
public sealed class Round30Slot230DeclarationTests
{
    private sealed class World
    {
        public readonly NameTable Names = new();
        public readonly LevelArena Levels = new();
        public readonly ExprArena Arena;
        public readonly Env Env = new();
        public TypeChecker Tc = null!;
        private int _next;

        public World()
        {
            Arena = new ExprArena(Levels, blockShift: 8);
            Arena.BeginBulkLoad();
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId Sort(LevelId level) => Arena.Sort(level);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId C(string s, params LevelId[] levels) => Arena.AppendConstBulk(N(s), levels);
        public ExprId App(ExprId f, ExprId a) => Arena.AppendAppBulk(f, a);
        public ExprId Pi(ExprId dom, ExprId body) => Arena.AppendBinderBulk(ExprKind.ForallE, BinderInfo.Default, N("x"), dom, body);
        public ExprId Lam(ExprId dom, ExprId body) => Arena.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, N("x"), dom, body);
        public ExprId Pis(ExprId[] doms, ExprId body)
        {
            for (int i = doms.Length - 1; i >= 0; i--) body = Pi(doms[i], body);
            return body;
        }
        public ExprId Lams(ExprId[] doms, ExprId body)
        {
            for (int i = doms.Length - 1; i >= 0; i--) body = Lam(doms[i], body);
            return body;
        }

        public void Finish(bool oneArray)
        {
            int last = Arena.Count;
            do V(0); while ((Arena.Count & 255) != 0);
            Arena.EndBulkLoad();
            if (oneArray)
            {
                Assert.True(Arena.CompactLoadedBlocks());
                Assert.True(Arena.LoadedNodes.Length >= last);
            }
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
        }

        public bool Try(ExprId type, ExprId value, params NameId[] parameters)
            => Try(ConstantKind.Definition, type, value, parameters);

        public bool Try(ConstantKind kind, ExprId type, ExprId value, params NameId[] parameters)
        {
            NameId name = N("d" + _next++);
            try
            {
                Tc.AddDeclaration(kind, name, parameters, type, value);
            }
            catch (TypeCheckException)
            {
                Assert.False(Env.Contains(name));
                return false;
            }
            Assert.True(Env.Contains(name));
            return true;
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_known_prefix_needs_the_parameters_it_was_checked_under(bool oneArray)
    {
        var w = new World();
        NameId u = w.N("u"), v = w.N("v");
        ExprId typeU = w.Sort(w.Levels.Succ(w.Levels.Param(u)));
        ExprId typeV = w.Sort(w.Levels.Succ(w.Levels.Param(v)));
        // (α : Type u) (β : Type v) (x : α), and one closed domain before them.
        ExprId prop = w.Sort(LevelArena.Zero);
        ExprId[] doms = [prop, typeU, typeV, w.V(1)];
        ExprId type = w.Pis(doms, w.V(2)), value = w.Lams(doms, w.V(0));
        ExprId[] fewer = [prop, typeU, w.V(0)];
        ExprId type1 = w.Pis(fewer, w.V(1)), value1 = w.Lams(fewer, w.V(0));
        w.Finish(oneArray);

        Assert.True(w.Try(type, value, u, v));
        Assert.True(w.Try(type, value, u, v));
        Assert.False(w.Try(type, value, u));
        Assert.False(w.Try(type, value, v));
        Assert.False(w.Try(type, value));
        Assert.True(w.Try(type, value, v, u));
        Assert.True(w.Try(type1, value1, u, v));
        Assert.True(w.Try(type1, value1, u));
        Assert.False(w.Try(type, value, u));
        Assert.False(w.Try(type1, value1, v));
        Assert.True(w.Try(type1, value1, u));
        Assert.False(w.Try(type, value, u, u));
        Assert.True(w.Try(type, value, u, v));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_list_of_parameters_is_compared_by_what_it_holds(bool oneArray)
    {
        var w = new World();
        NameId u = w.N("u"), v = w.N("v");
        ExprId typeU = w.Sort(w.Levels.Succ(w.Levels.Param(u)));
        ExprId type = w.Pi(typeU, typeU), value = w.Lam(typeU, w.V(0));
        w.Finish(oneArray);

        NameId[] shared = [u];
        Assert.True(w.Try(type, value, shared));
        Assert.True(w.Try(type, value, shared));
        shared[0] = v;
        Assert.False(w.Try(type, value, shared));
        shared[0] = u;
        Assert.True(w.Try(type, value, shared));
        // Another length with the same start, and the same length with another end.
        Assert.True(w.Try(type, value, u, v));
        Assert.False(w.Try(type, value, v, w.N("w")));
        Assert.True(w.Try(type, value, v, u));
        Assert.False(w.Try(type, value));
        Assert.True(w.Try(type, value, u));
    }

    [Theory]
    [InlineData(false, 0)]
    [InlineData(true, 0)]
    [InlineData(true, 64)]
    public void A_prefix_known_from_before_is_not_an_answer_for_what_follows_it(bool oneArray, int sessionBudget)
    {
        var w = new World();
        ExprId prop = w.Sort(LevelArena.Zero), type0 = w.Sort(w.Levels.Literal(1));
        // (α : Type) (p : Prop) (h : p)
        ExprId[] doms = [type0, prop, w.V(0)];
        ExprId goodType = w.Pis(doms, w.V(1)), goodValue = w.Lams(doms, w.V(0));
        ExprId wrongBody = w.Lams(doms, w.V(1));
        ExprId wrongDomain = w.Lams([type0, prop, prop], w.V(0));
        ExprId sameDomainApart = w.Lams([type0, w.Sort(LevelArena.Zero), w.V(0)], w.V(0));
        ExprId noType = w.Pis([type0, prop, w.V(0)], w.V(0));
        ExprId badDomain = w.Pis([type0, prop, w.V(0), w.V(0)], prop), badDomainValue = w.Lams([type0, prop, w.V(0), w.V(0)], prop);
        ExprId notProp = w.Pis(doms, prop), notPropValue = w.Lams(doms, w.V(1));
        ExprId shortValue = w.Lams([type0, prop], w.Lam(w.V(0), w.V(0)));
        w.Finish(oneArray);
        if (sessionBudget > 0) w.Tc.ValueSessionBudget = sessionBudget;

        for (int round = 0; round < 3; round++)
        {
            Assert.True(w.Try(ConstantKind.Theorem, goodType, goodValue));
            Assert.False(w.Try(goodType, wrongBody));
            Assert.True(w.Try(goodType, goodValue));
            Assert.False(w.Try(goodType, wrongDomain));
            Assert.True(w.Try(goodType, sameDomainApart));
            Assert.False(w.Try(noType, goodValue));
            Assert.False(w.Try(badDomain, badDomainValue));
            Assert.False(w.Try(ConstantKind.Theorem, notProp, notPropValue));
            Assert.True(w.Try(notProp, notPropValue));
            Assert.True(w.Try(goodType, shortValue));
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_prefix_longer_than_the_kept_binders_is_opened_the_same_way(bool oneArray)
    {
        var w = new World();
        ExprId prop = w.Sort(LevelArena.Zero);
        var cases = new List<(ExprId Type, ExprId Value, bool Good)>();
        foreach (int length in new[] { 1, 2, 63, 64, 65, 66, 90 })
        {
            // Every other binder is a proof of the one before it.
            ExprId proofOfLast = w.V(0);
            var doms = Enumerable.Range(0, length).Select(i => i % 2 == 0 ? prop : proofOfLast).ToArray();
            uint last = length % 2 == 0 ? 0u : 1u;
            if (length == 1)
            {
                cases.Add((w.Pis(doms, prop), w.Lams(doms, w.V(0)), true));
                cases.Add((w.Pis(doms, w.V(0)), w.Lams(doms, w.V(0)), false));
                continue;
            }
            cases.Add((w.Pis(doms, w.V(last + 1)), w.Lams(doms, w.V(last)), true));
            cases.Add((w.Pis(doms, w.V(last + 1)), w.Lams(doms, w.V(last + 1)), false));
            // The proof of an earlier proposition has another type.
            if (length > 4) cases.Add((w.Pis(doms, w.V(last + 1)), w.Lams(doms, w.V(last + 2)), false));
        }
        w.Finish(oneArray);
        for (int round = 0; round < 2; round++)
            foreach ((ExprId type, ExprId value, bool good) in round == 0 ? cases : Enumerable.Reverse(cases))
                Assert.Equal(good, w.Try(type, value));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Domains_that_share_a_slot_are_told_apart(bool oneArray)
    {
        // More domains than the table has slots, so by counting alone some share one. Domain i
        // is P i, of which only a proof of P i, and not of P (i + 1), is accepted.
        const int count = 2600;
        var w = new World();
        ExprId prop = w.Sort(LevelArena.Zero);
        var doms = new ExprId[count + 1];
        for (int i = 0; i <= count; i++) doms[i] = w.C("P" + i);
        var good = new (ExprId, ExprId)[count];
        var bad = new (ExprId, ExprId)[count];
        for (int i = 0; i < count; i++)
        {
            good[i] = (w.Pi(doms[i], doms[i]), w.Lam(doms[i], w.V(0)));
            bad[i] = (w.Pi(doms[i], doms[i + 1]), w.Lam(doms[i], w.V(0)));
        }
        w.Finish(oneArray);
        for (int i = 0; i <= count; i++) w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("P" + i), [], prop, null);
        var random = new Random(230);
        for (int i = 0; i < 2 * count; i++)
        {
            int at = i < count ? i : random.Next(count);
            Assert.True(w.Try(good[at].Item1, good[at].Item2));
            if (i % 16 == 0) Assert.False(w.Try(bad[at].Item1, bad[at].Item2));
        }
    }

    [Fact]
    public void A_constant_is_added_once_and_not_while_frozen()
    {
        var env = new Env();
        var arena = new ExprArena(new LevelArena());
        ExprId prop = arena.Sort(LevelArena.Zero);
        ConstantInfo Make(int name) => new(ConstantKind.Axiom, new NameId(name), [], prop, null, ReducibilityKind.Regular, 0);
        foreach (int name in new[] { 3, 1023, 1024, 5000, 1 << 28, -7 })
        {
            ConstantInfo info = Make(name);
            int order = env.NextOrder, count = env.Count;
            env.Add(info);
            Assert.Equal((order, count + 1), (info.Order, env.Count));
            Assert.Same(info, env.Find(new NameId(name)));
            Assert.Throws<InvalidOperationException>(() => env.Add(Make(name)));
            Assert.Throws<InvalidOperationException>(() => env.Add(info));
            Assert.Equal((order + 1, count + 1), (env.NextOrder, env.Count));
        }
        ConstantInfo used = env.Find(new NameId(3))!;
        Assert.Throws<InvalidOperationException>(() => new Env().Add(used));
        Assert.Throws<ArgumentNullException>(() => env.Add(null!));
        env.Freeze();
        Assert.Throws<InvalidOperationException>(() => env.Add(Make(4)));
        env.Thaw();
        env.Add(Make(4));
        env.Withdraw(new NameId(4));
        Assert.False(env.Contains(new NameId(4)));
        env.Add(Make(4));
        Assert.True(env.Contains(new NameId(4)));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Packed_support_words_are_the_dense_ones(int seed)
    {
        // Blocks of 256 terms, with from no wide term to nearly all of them wide, so that every
        // number of nonzero words in eight lanes and at the end of a block occurs. A block is
        // packed when the next one starts.
        var random = new Random(seed);
        var levels = new LevelArena();
        var arena = new ExprArena(levels, blockShift: 8);
        arena.BeginBulkLoad();
        var expected = new List<uint>();
        var variables = new List<(ExprId Id, uint Mask)>();
        for (uint v = 0; v < 31; v++)
        {
            ExprId id = arena.BVar(v);
            variables.Add((id, 1u << (int)v));
            expected.Add(1u << (int)v);
        }
        var recent = new List<(ExprId Id, uint Mask)>(variables);
        for (int block = 0; block < 120; block++)
        {
            int wide = random.Next(101);
            do
            {
                (ExprId Id, uint Mask) a, b;
                if (random.Next(100) < wide)
                {
                    a = recent[random.Next(recent.Count)];
                    b = variables[random.Next(31)];
                }
                else a = b = variables[random.Next(11)];
                ExprId id = arena.AppendAppBulk(a.Id, b.Id);
                expected.Add(a.Mask | b.Mask);
                recent.Add((id, a.Mask | b.Mask));
            } while ((arena.Count & 255) != 0);
        }
        arena.EndBulkLoad();
        Assert.Equal(expected.Count, arena.Count);
        for (int i = 0; i < expected.Count; i++)
            Assert.Equal(expected[i], arena.SupportMask(new ExprId((uint)i)));
    }
}
