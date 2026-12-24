// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A binder opened by one declaration may be found again by a later one. What is found is the
/// judgment that would be made again, for the same domain behind the same binders, whatever
/// size the table has and whatever was refused, withdrawn or declared in between.
/// </summary>
public sealed class Round33Slot250Tests
{
    private sealed class Kernel
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }
        public ExprId Type, Prop, D, E;
        private int _count;

        public Kernel(int slots = 0)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = true };
            Type = Arena.Sort(Levels.Literal(1));
            Prop = Arena.Sort(LevelArena.Zero);
            D = Ax("D", Type);
            E = Ax("E", Type);
            Ax("F", Pi(Type, Type));
            Ax("P", Pi(D, Prop));
            Ax("d", D);
#if DIESIS_V5
            if (slots != 0) Shrink(slots);
#endif
        }

#if DIESIS_V5
        // Every binder competes for the same few entries.
        private void Shrink(int slots)
        {
            FieldInfo table = typeof(ValueChecker).GetField("_prefix", BindingFlags.Instance | BindingFlags.NonPublic)!;
            table.SetValue(Tc.ValueCheckerForTesting!, Array.CreateInstance(table.FieldType.GetElementType()!, slots));
        }
#endif

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId App(ExprId f, ExprId x) => Arena.App(f, x);
        public ExprId SortOf(string u) => Arena.Sort(Levels.Param(N(u)));

        public ExprId Ax(string name, ExprId type, params NameId[] levels)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), levels, type, null);
            return C(name);
        }

        public bool Takes(ExprId type, ExprId value, params NameId[] levels)
        {
            try
            {
                Tc.AddDeclaration(ConstantKind.Definition, N("t" + _count++), levels, type, value);
                return true;
            }
            catch (TypeCheckException) { return false; }
        }

        // The function over these domains that returns `value`, declared at `type`.
        public bool TakesTelescope(ReadOnlySpan<ExprId> domains, ExprId type, ExprId value, params NameId[] levels)
        {
            for (int i = domains.Length - 1; i >= 0; i--)
            {
                type = Pi(domains[i], type);
                value = Lam(domains[i], value);
            }
            return Takes(type, value, levels);
        }
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void A_binder_found_again_still_needs_its_universe_declared(int slots)
    {
        var k = new Kernel(slots);
        NameId u = k.N("u"), v = k.N("v");
        ExprId sort = k.SortOf("u");
        for (int round = 0; round < 3; round++)
        {
            Assert.True(k.TakesTelescope([sort, k.V(0)], k.V(1), k.V(0), u));
            Assert.True(k.TakesTelescope([sort, k.V(0)], k.V(1), k.V(0), u, v));
            Assert.False(k.TakesTelescope([sort, k.V(0)], k.V(1), k.V(0)));
            Assert.False(k.TakesTelescope([sort, k.V(0)], k.V(1), k.V(0), v));
        }
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    public void A_domain_that_was_refused_is_refused_again(int slots)
    {
        var k = new Kernel(slots);
        ExprId notAType = k.C("d"), wrong = k.App(k.C("P"), k.V(0));
        for (int round = 0; round < 3; round++)
        {
            Assert.False(k.TakesTelescope([k.D, notAType], k.D, k.V(1)));
            Assert.True(k.TakesTelescope([k.D, k.E], k.D, k.V(1)));
            // P takes a D. Behind an E the same written domain is wrong.
            Assert.True(k.TakesTelescope([k.D, wrong], k.D, k.V(1)));
            Assert.False(k.TakesTelescope([k.E, wrong], k.E, k.V(1)));
            Assert.False(k.TakesTelescope([k.D, k.E, wrong], k.D, k.V(2)));
        }
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    public void A_binder_over_a_withdrawn_constant_is_not_found(int slots)
    {
        var k = new Kernel(slots);
        InductiveAdmission open = k.Tc.OpenAdmission();
        ExprId t = k.Ax("T", k.Type);
        Assert.True(k.TakesTelescope([t, t], t, k.V(0)));
        open.Dispose();

        Assert.False(k.TakesTelescope([t, t], t, k.V(0)));
        k.Ax("T", k.D);
        Assert.False(k.TakesTelescope([t, t], t, k.V(0)));
        Assert.True(k.TakesTelescope([k.D, k.D], k.D, k.V(0)));
    }

    // Random telescopes over few domains, right and wrong, so that prefixes repeat, part and
    // meet again. A checker that has seen nothing else gives the answer to compare with.
    [Theory]
    [InlineData(0, 1)]
    [InlineData(1, 2)]
    [InlineData(3, 3)]
    [InlineData(8, 4)]
    public void A_shared_prefix_changes_no_answer(int slotsPower, int seed)
    {
        int slots = slotsPower == 0 ? 0 : 1 << (slotsPower - 1);
        var random = new Random(seed);
        var shared = new Kernel(slots);
        int taken = 0, refused = 0;
        for (int i = 0; i < 400; i++)
        {
            int length = random.Next(1, 7);
            var picks = new int[length];
            var picked = new uint[length];
            for (int j = 0; j < length; j++)
            {
                picks[j] = random.Next(10) < 7 ? random.Next(3) : random.Next(3, 9);
                picked[j] = (uint)random.Next(Math.Max(1, j));
            }
            bool declareU = random.Next(4) != 0;
            int result = random.Next(length);

            bool Ask(Kernel k)
            {
                ExprId Domain(int j) => picks[j] switch
                {
                    0 => k.D,
                    1 => k.Type,
                    2 => k.E,
                    3 => k.App(k.C("F"), k.V(picked[j])),
                    4 => k.App(k.C("P"), k.V(picked[j])),
                    5 => k.V(picked[j]),
                    6 => k.SortOf("u"),
                    7 => k.Pi(k.V(picked[j]), k.D),
                    _ => k.App(k.C("P"), k.C("d")),
                };
                var domains = new ExprId[length];
                for (int j = 0; j < length; j++) domains[j] = Domain(j);
                // The type of the binder that is returned, seen from the end.
                ExprId type = Subst.Lift(k.Arena, domains[result], length - result);
                NameId[] levels = declareU ? [k.N("u")] : [];
                return k.TakesTelescope(domains, type, k.V((uint)(length - 1 - result)), levels);
            }

            bool alone = Ask(new Kernel());
            Assert.Equal(alone, Ask(shared));
            if (alone) taken++; else refused++;
        }
        Assert.True(taken > 60 && refused > 60, $"{taken} taken, {refused} refused");
    }

#if DIESIS_V5
    [Fact]
    public void A_small_table_was_really_used()
    {
        var k = new Kernel(1);
        FieldInfo table = typeof(ValueChecker).GetField("_prefix", BindingFlags.Instance | BindingFlags.NonPublic)!;
        Assert.True(k.TakesTelescope([k.D, k.E], k.D, k.V(1)));
        var slots = (Array)table.GetValue(k.Tc.ValueCheckerForTesting!)!;
        object slot = Assert.Single(slots)!;
        uint Read(string name) => (uint)slot.GetType().GetField(name, BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(slot)!;
        Assert.Equal(k.E.Value, Read("Domain"));
        Assert.NotEqual(0u, Read("Parent"));
    }
#endif
}
