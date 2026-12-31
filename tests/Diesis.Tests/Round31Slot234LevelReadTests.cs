// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 31, slot 234: a level list reads its parameters straight from the substitution. Every
/// answer is compared with the general replacement followed by normalization.
/// </summary>
public sealed class Round31LevelReadTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class Rig
    {
        public readonly NameTable Names = new();
        public readonly LevelArena Levels;
        public readonly ExprArena Exprs;
        public readonly ValueStore Store = new();
        public readonly ValueChecker Checker;
        public readonly Func<LevelId, uint, LevelId> One;
        public readonly Func<uint, uint, uint> List;
        public readonly Action Reset;

        public Rig()
        {
            Levels = new LevelArena();
            Exprs = new ExprArena(Levels);
            Checker = new ValueChecker(new TypeChecker(new Env(), Exprs), new Env(), Exprs, Levels, Store);
            Store = Checker; // It has taken over what the store held.
            Type type = typeof(ValueChecker);
            One = type.GetMethod("EvalLevelSlow", Hidden)!.CreateDelegate<Func<LevelId, uint, LevelId>>(Checker);
            List = type.GetMethod("SubstituteList", Hidden)!.CreateDelegate<Func<uint, uint, uint>>(Checker);
            Reset = type.GetMethod("ResetSessionStore", Hidden)!.CreateDelegate<Action>(Checker);
            // The general path charges its steps, so it needs an allowance.
            type.GetProperty("_fuel", Hidden)!.SetValue(Checker, 1_000_000_000L);
        }

        public NameId N(string s) => Names.FromParts(s);

        public LevelId Expected(LevelId level, NameId[] names, LevelId[] values)
            => Levels.Normalize(Levels.InstantiateParams(level, names, values));

        public uint Source(params LevelId[] levels) => Exprs.ConstLevelsId(Exprs.Const(N("c"), levels));
    }

    private static List<LevelId> Written(Rig rig, NameId[] names)
    {
        LevelArena lv = rig.Levels;
        var written = new List<LevelId> { LevelArena.Zero, lv.Succ(LevelArena.Zero) };
        foreach (NameId name in names)
        {
            LevelId p = lv.Param(name);
            written.Add(p);
            written.Add(lv.Succ(p));
            written.Add(lv.Succ(lv.Succ(p)));
            written.Add(lv.Max(p, lv.Param(names[0])));
            written.Add(lv.Succ(lv.Max(p, lv.Succ(lv.Param(names[^1])))));
            written.Add(lv.IMax(lv.Param(names[0]), p));
        }
        return written;
    }

    // Normal levels of every kind, among them a maximum, whose successor is not normal.
    private static LevelId[] Values(Rig rig, int count, int turn)
    {
        LevelArena lv = rig.Levels;
        LevelId a = lv.Param(rig.N("a")), b = lv.Param(rig.N("b"));
        LevelId[] pool =
        [
            LevelArena.Zero, lv.Succ(LevelArena.Zero), a, b, lv.Succ(a), lv.Max(a, b), lv.Max(lv.Succ(a), b), lv.IMax(a, b), lv.Succ(lv.Succ(b)),
        ];
        var values = new LevelId[count];
        for (int i = 0; i < count; i++) values[i] = lv.Normalize(pool[(i * 5 + turn) % pool.Length]);
        return values;
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    [InlineData(9)]
    [InlineData(20)]
    public void Every_position_reads_its_own_level(int count)
    {
        var rig = new Rig();
        var names = new NameId[count];
        for (int i = 0; i < count; i++) names[i] = rig.N($"u{i}");
        List<LevelId> written = Written(rig, names);
        for (int turn = 0; turn < 9; turn++)
        {
            LevelId[] values = Values(rig, count, turn);
            uint sub = rig.Store.InternSub(names, rig.Store.InternLevelList(values));
            foreach (LevelId level in written)
                Assert.Equal(rig.Expected(level, names, values), rig.One(level, sub));
            for (int length = 1; length <= 18; length++)
                for (int start = 0; start < written.Count; start += 3)
                {
                    var source = new LevelId[length];
                    var expected = new LevelId[length];
                    for (int i = 0; i < length; i++)
                    {
                        source[i] = written[(start + i * 7) % written.Count];
                        expected[i] = rig.Expected(source[i], names, values);
                    }
                    uint got = rig.List(rig.Source(source), sub);
                    Assert.Equal(expected, rig.Store.LevelListSpan(got).ToArray());
                    Assert.Equal(rig.Store.InternLevelList(expected), got);
                }
            if (turn % 3 == 2) rig.Reset();
        }
    }

    // A name that the substitution lacks stays. Of two equal names the first one counts.
    [Fact]
    public void Missing_and_repeated_names_follow_the_general_rule()
    {
        var rig = new Rig();
        LevelArena lv = rig.Levels;
        NameId[] names = [rig.N("u"), rig.N("v"), rig.N("w"), rig.N("x"), rig.N("v"), rig.N("x")];
        LevelId[] values = Values(rig, names.Length, 1);
        Assert.NotEqual(values[3], values[5]);
        uint sub = rig.Store.InternSub(names, rig.Store.InternLevelList(values));
        foreach (string s in new[] { "u", "v", "w", "x", "missing" })
        {
            LevelId p = lv.Param(rig.N(s));
            foreach (LevelId level in new[] { p, lv.Succ(p) })
            {
                Assert.Equal(rig.Expected(level, names, values), rig.One(level, sub));
                uint got = rig.List(rig.Source(level, p, LevelArena.Zero), sub);
                Assert.Equal([rig.Expected(level, names, values), rig.Expected(p, names, values), LevelArena.Zero],
                    rig.Store.LevelListSpan(got).ToArray());
            }
        }
        Assert.Equal(values[3], rig.One(lv.Param(rig.N("x")), sub));
    }

    // Two substitutions that differ in one late entry only.
    [Fact]
    public void A_late_entry_tells_two_substitutions_apart()
    {
        var rig = new Rig();
        LevelArena lv = rig.Levels;
        var names = new NameId[7];
        for (int i = 0; i < names.Length; i++) names[i] = rig.N($"u{i}");
        var source = new LevelId[names.Length];
        for (int i = 0; i < source.Length; i++) source[i] = lv.Param(names[i]);
        uint list = rig.Source(source);
        LevelId[] values = Values(rig, names.Length, 0);
        for (int at = 0; at < names.Length; at++)
        {
            var changed = (LevelId[])values.Clone();
            changed[at] = lv.Succ(lv.Succ(lv.Succ(LevelArena.Zero)));
            uint first = rig.Store.InternSub(names, rig.Store.InternLevelList(values));
            uint second = rig.Store.InternSub(names, rig.Store.InternLevelList(changed));
            Assert.Equal(values, rig.Store.LevelListSpan(rig.List(list, first)).ToArray());
            Assert.Equal(changed, rig.Store.LevelListSpan(rig.List(list, second)).ToArray());
            Assert.Equal(changed[at], rig.One(source[at], second));
            Assert.Equal(values[at], rig.One(source[at], first));
        }
    }

    // The general path refuses unequal counts, and the direct read must not hide that.
    [Fact]
    public void Unequal_counts_are_still_refused()
    {
        var rig = new Rig();
        LevelArena lv = rig.Levels;
        NameId[] names = [rig.N("u0"), rig.N("u1"), rig.N("u2"), rig.N("u3"), rig.N("u4")];
        uint sub = rig.Store.InternSub(names, rig.Store.InternLevelList(Values(rig, 4, 0)));
        Assert.Throws<ArgumentException>(() => rig.One(lv.Param(names[3]), sub));
        Assert.Throws<ArgumentException>(() => rig.List(rig.Source(lv.Param(names[4]), lv.Param(names[3])), sub));
    }
}
