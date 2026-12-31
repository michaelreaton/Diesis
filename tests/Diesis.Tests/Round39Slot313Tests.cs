// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Diesis.Cli;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

public sealed class Round39Slot313Tests
{
    private sealed class FileTerms
    {
        public readonly LevelArena Levels = new();
        public readonly NameTable Names = new();
        public readonly Env Env = new();
        public readonly ExprArena Arena;
        public readonly List<ConstantInfo> File = [];

        public FileTerms() => Arena = new ExprArena(Levels);

        public ExprId Atom(int n) => Arena.Const(Names.Num(NameId.Anonymous, n), []);
        public ExprId Instance(ExprId domain, ExprId body)
            => Arena.Forall(NameId.Anonymous, domain, body, BinderInfo.InstImplicit);

        public void Add(ExprId type)
        {
            var c = new ConstantInfo(ConstantKind.Axiom, Names.Num(NameId.Anonymous, File.Count + 100_000),
                [], type, null, ReducibilityKind.Regular, 0);
            Env.Add(c);
            File.Add(c);
        }

        public void CheckOrder(int from, int[] order)
        {
            var round = new List<ConstantInfo>(File);
            var weights = new uint[File.Count];
            uint previous = 0;
            foreach (ConstantInfo c in File)
            {
                uint end = Math.Max(previous, Place(c.Type.Value));
                weights[c.Order] = end - previous;
                previous = end;
            }
            uint[]? work = RelatedOrder.Apply(round, Names, from, 1, () => true, out bool back, Arena);
            Assert.True(back);
            Assert.NotNull(work);
            Assert.Equal(order, round.Select(c => c.Order));
            uint sum = 0;
            Assert.Equal(order.Select(i => sum += weights[i]), work);
        }
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(3)]
    public void Groups_are_stable_inside_the_movable_suffix(int from)
    {
        var t = new FileTerms();
        ExprId plain = t.Atom(0), a = t.Atom(1), b = t.Atom(2);
        ExprId ia = t.Instance(t.Arena.App(a, plain), plain);
        ExprId ib = t.Instance(b, plain);
        t.Add(plain);
        t.Add(ib);
        t.Add(ia);
        t.Add(plain);
        t.Add(t.Arena.Forall(default, a, t.Instance(t.Arena.App(b, a), ia)));
        t.Add(t.Instance(t.Arena.App(a, b), ib));
        t.Add(t.Arena.Forall(default, a, plain, BinderInfo.Implicit));
        t.Add(t.Instance(a, t.Atom(3)));
        t.Add(t.Instance(b, t.Atom(4)));
        // The head of the first instance, and which one it is. Within a head the same ones come together.
        int[] groups = [0, 2, 1, 0, 2, 1, 0, 1, 2], instances = [0, 1, 2, 0, 3, 4, 0, 5, 1];
        var suffix = Enumerable.Range(from, groups.Length - from);
        int[] expected = [.. Enumerable.Range(0, from),
            .. suffix.GroupBy(i => groups[i]).OrderBy(g => g.Key == 0).SelectMany(g => g.GroupBy(i => instances[i]).SelectMany(same => same))];
        t.CheckOrder(from, expected);

        var current = new List<ConstantInfo>(t.File);
        var byName = new List<ConstantInfo>(t.File);
        Assert.Equal(RelatedOrder.Apply(byName, t.Names, from, 1, () => false, out _),
            RelatedOrder.Apply(current, t.Names, from, 1, () => false, out bool back, t.Arena));
        Assert.False(back);
        Assert.Equal(byName, current);
    }

    [Fact]
    public void A_collision_changes_only_the_group()
    {
        var t = new FileTerms();
        ExprId plain = t.Atom(0), a = t.Atom(1), b = t.Atom(2);
        ExprId other = default;
        for (int i = 3; i <= 65537; i++) other = t.Atom(i);
        Assert.NotEqual(a, other);
        Assert.Equal((ushort)a.Value, unchecked((ushort)other.Value));
        t.Add(plain);
        t.Add(t.Instance(a, plain));
        t.Add(t.Instance(b, plain));
        t.Add(t.Instance(other, plain));
        t.CheckOrder(0, [1, 3, 2, 0]);
    }

    [Fact]
    public void A_long_shared_type_cannot_keep_the_ordering_walk_busy()
    {
        var t = new FileTerms();
        ExprId plain = t.Atom(0), a = t.Atom(1), b = t.Atom(2);
        ExprId deep = t.Instance(a, plain);
        for (int i = 0; i < 5000; i++) deep = t.Arena.Forall(default, plain, deep);
        t.Add(plain);
        t.Add(deep);
        t.Add(deep);
        t.Add(t.Instance(b, plain));
        t.Add(deep);
        t.CheckOrder(0, [1, 0, 2, 3, 4]);
    }

    [Fact]
    public void A_repeated_name_cannot_be_used_to_drop_a_declaration()
    {
        var t = new FileTerms();
        for (int i = 0; i < 20; i++) t.Add(t.Instance(t.Atom(i), t.Atom(0)));
        t.File.Add(t.File[0]);
        var round = new List<ConstantInfo>(t.File);
        Assert.Null(RelatedOrder.Apply(round, t.Names, 0, 1, () => true, out _, t.Arena));
        Assert.Equal(t.File, round);
    }

    [Fact]
    public void An_invalid_definition_is_still_rejected_between_valid_ones()
    {
        var t = new FileTerms();
        var tc = new TypeChecker(t.Env, t.Arena) { UseValueChecker = true };
        _ = t.Arena.BVar(0); // Keep the instance domain out of the ungrouped bucket.
        ExprId sort = t.Arena.Sort(t.Levels.Literal(1));
        ExprId instance = t.Instance(sort, sort);
        ExprId value = t.Arena.Lam(default, sort, t.Arena.BVar(0), BinderInfo.InstImplicit);
        var round = new List<ConstantInfo>();
        for (int i = 0; i < 24; i++)
        {
            ExprId type = i % 3 == 0 ? sort : instance;
            ExprId? body = i % 3 == 0 ? null : i == 7 ? sort : value;
            round.Add(tc.Register(body.HasValue ? ConstantKind.Definition : ConstantKind.Axiom,
                t.Names.Num(NameId.Anonymous, i + 1), [], type, body));
            _ = t.Arena.BVar((uint)i + 1);
        }
        // Give the suffix enough distinct syntax for a reordered round.
        round.Add(tc.Register(ConstantKind.Axiom, t.Names.FromParts("last"), [],
            t.Arena.Forall(default, sort, sort), null));
        ConstantInfo bad = round[7];
        Assert.NotNull(RelatedOrder.Apply(round, t.Names, 0, 1, tc.NamesOnlyEarlierConstants, out bool back, t.Arena));
        Assert.True(back);
        Assert.NotEqual(7, round.IndexOf(bad));
        tc.ScheduleRest();
        t.Arena.Freeze();
        t.Env.Freeze();
        TypeChecker fork = tc.Fork(t.Arena.Fork(t.Levels.Fork()), new CheckCancellation());
        foreach (ConstantInfo c in round)
        {
            if (ReferenceEquals(c, bad)) Assert.Throws<TypeCheckException>(() => fork.TryCheckRegistered(c, 1 << 20, anyPlace: true));
            else Assert.True(fork.TryCheckRegistered(c, 1 << 20, anyPlace: true));
        }
    }
}
