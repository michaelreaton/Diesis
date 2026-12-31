// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Arguments checked against each shape of telescope domain, with one wrong argument at a time,
/// once with the terms loaded as from an export and once with them interned.
/// </summary>
public sealed class CheckedArgumentTests
{
    // Terms are built first and declarations are checked after loading ends.
    private sealed class World
    {
        private readonly List<(ConstantKind Kind, string Name, NameId[] Levels, ExprId Type, ExprId? Value, bool Good)> _pending = [];
        private readonly bool _loaded;

        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(bool loaded)
        {
            _loaded = loaded;
            Arena = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = Names.FromParts("motive_u");
            if (loaded) Arena.BeginBulkLoad();
            Type = Arena.Sort(Levels.Literal(1));
        }

        public ExprId Type { get; }
        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId C(string name, params LevelId[] levels) => Arena.Const(Names.FromParts(name), levels);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(Names.FromParts("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public ExprId Ax(string name, ExprId type, params NameId[] levels)
        {
            _pending.Add((ConstantKind.Axiom, name, levels, type, null, true));
            return C(name, Array.ConvertAll(levels, Levels.Param));
        }

        public void Expect(bool good, ExprId type, ExprId value, params NameId[] levels)
            => _pending.Add((ConstantKind.Definition, "case" + _pending.Count, levels, type, value, good));

        public void Check(long lastLimit = TypeChecker.NoLimit)
        {
            if (_loaded)
            {
                // Only whole blocks are loaded. Fill the last one.
                int used = Arena.Count;
                while (!Arena.FillsBlocks()) Arena.BVar(0);
                Arena.EndBulkLoad();
                Assert.True(Arena.CompactLoadedBlocks());
                Assert.True(Arena.LoadedCount >= used);
            }
            foreach (var (kind, name, levels, type, value, good) in _pending)
            {
                if (name == _pending[^1].Name) Tc.MaxTraverseStepsPerDeclaration = lastLimit;
                void Add() => Tc.AddDeclaration(kind, Names.FromParts(name), levels, type, value);
                if (good) Add();
                else Assert.Throws<TypeCheckException>(Add);
            }
        }
    }

    private static ExprId Under(World w, ExprId[] domains, ExprId body, bool pi)
    {
        for (int i = domains.Length - 1; i >= 0; i--)
            body = pi ? w.Pi(domains[i], body) : w.Lam(domains[i], body);
        return body;
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void Mixed_arguments_reject_a_mismatch_at_every_position(bool loaded, bool build)
    {
        var w = new World(loaded);
        ExprId type = w.Type;
        ExprId d = w.Ax("D", type);
        ExprId pair = w.Ax("Pair", w.Pi(type, w.Pi(type, type)));
        ExprId wrap = w.Ax("F", w.Pi(type, type));
        ExprId mkPair = w.Ax("mkPair", w.Pi(type, w.Pi(type, w.Pi(w.V(1), w.Pi(w.V(1), w.App(pair, w.V(3), w.V(2)))))));
        ExprId mkWrap = w.Ax("mkF", w.Pi(type, w.Pi(w.V(0), w.App(wrap, w.V(1)))));
        // mix (A B : Type) (x : A) (y : B) (r : F A) (p : Pair A B) (g : A -> B) (T : Type) : Pair A B
        ExprId mix = w.Ax("mix", w.Pi(type, w.Pi(type, w.Pi(w.V(1), w.Pi(w.V(1),
            w.Pi(w.App(wrap, w.V(3)), w.Pi(w.App(pair, w.V(4), w.V(3)),
            w.Pi(w.Pi(w.V(5), w.V(5)), w.Pi(type, w.App(pair, w.V(7), w.V(6)))))))))));
        ExprId same = w.Ax("same", w.Pi(type, w.Pi(w.V(0), type)));
        ExprId refl = w.Ax("refl", w.Pi(type, w.Pi(w.V(0), w.App(same, w.V(1), w.V(0)))));
        ExprId use = w.Ax("use", w.Pi(type, w.Pi(w.V(0), w.Pi(w.App(same, w.V(1), w.V(0)), d))));

        // Under (A B : Type) (x : A) (y : B) (h : F A) (q : Pair A B).
        ExprId[] context = [type, type, w.V(1), w.V(1), w.App(wrap, w.V(3)), w.App(pair, w.V(4), w.V(3))];
        ExprId a = w.V(5), b = w.V(4), x = w.V(3), y = w.V(2);
        ExprId[] good =
        [
            a, b, x, y,
            build ? w.App(mkWrap, a, x) : w.V(1),
            build ? w.App(mkPair, a, b, x, y) : w.V(0),
            w.Lam(a, w.V(3)),
            build ? w.App(wrap, a) : b,
        ];
        ExprId[] bad = [x, y, y, x, w.App(mkWrap, b, y), w.App(mkPair, b, a, y, x), w.Lam(a, w.V(0)), x];
        ExprId want = Under(w, context, w.App(pair, a, b), pi: true);
        ExprId Body(ExprId[] args) => Under(w, context, w.App(mix, args), pi: false);

        w.Expect(true, want, Body(good));
        for (int i = 0; i < good.Length; i++)
        {
            ExprId[] args = [.. good];
            args[i] = bad[i];
            w.Expect(false, want, Body(args));
        }
        w.Expect(true, want, Body(good));

        // The second call shares its arguments with the first, so they are
        // already verified and evaluated. The consumer compares whole values,
        // including the last argument, which no type mentions.
        ExprId both = w.App(pair, a, b);
        ExprId[] other = [.. good];
        other[7] = w.App(wrap, b);
        ExprId[] swapped = [.. good];
        swapped[4] = bad[4];
        ExprId Use(ExprId[] left, ExprId[] right) => Under(w, context,
            w.App(use, both, w.App(mix, left), w.App(refl, both, w.App(mix, right))), pi: false);
        ExprId wantD = Under(w, context, d, pi: true);
        w.Expect(true, wantD, Use(good, good));
        w.Expect(false, wantD, Use(good, other));
        w.Expect(false, wantD, Use(good, swapped));
        w.Expect(true, wantD, Use(other, other));
        w.Check();
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Equal_operands_still_need_equal_universes(bool loaded)
    {
        var w = new World(loaded);
        NameId u = w.Names.FromParts("u"), v = w.Names.FromParts("v");
        LevelId lu = w.Levels.Param(u), lv = w.Levels.Param(v);
        ExprId d = w.Ax("D", w.Type);
        // The universe of H appears nowhere else in its type.
        w.Ax("H", w.Pi(d, w.Type), u);
        w.Ax("useH", w.Pi(d, w.Pi(w.App(w.C("H", lu), w.V(0)), d)), u);
        ExprId Call(LevelId head, LevelId given) => w.Lam(d, w.Lam(w.App(w.C("H", given), w.V(0)),
            w.App(w.C("useH", head), w.V(1), w.V(0))));
        ExprId Want(LevelId given) => w.Pi(d, w.Pi(w.App(w.C("H", given), w.V(0)), d));
        w.Expect(true, Want(lu), Call(lu, lu), u, v);
        w.Expect(false, Want(lv), Call(lu, lv), u, v);
        w.Expect(false, Want(lu), Call(lv, lu), u, v);
        w.Expect(true, Want(lv), Call(lv, lv), u, v);
        w.Expect(false, Want(lu), Call(lu, lu), v);

        // Sort domains Sort u, Type u and Type.
        foreach (var (name, level, wrong) in new[]
        {
            ("takeSort", lu, lv), ("takeType", w.Levels.Succ(lu), w.Levels.Succ(lv)), ("takeSet", w.Levels.Literal(1), w.Levels.Literal(2)),
        })
        {
            ExprId take = w.Ax(name, w.Pi(w.Arena.Sort(level), d), u);
            ExprId Local(LevelId given) => w.Lam(w.Arena.Sort(given), w.App(take, w.V(0)));
            w.Expect(true, w.Pi(w.Arena.Sort(level), d), Local(level), u, v);
            w.Expect(false, w.Pi(w.Arena.Sort(wrong), d), Local(wrong), u, v);
        }
        w.Check();
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Equal_operands_still_need_the_same_family(bool loaded)
    {
        var w = new World(loaded);
        ExprId d = w.Ax("D", w.Type);
        ExprId p = w.Ax("P", w.Pi(d, w.Type));
        ExprId q = w.Ax("Q", w.Pi(d, w.Type));
        ExprId take = w.Ax("takeP", w.Pi(d, w.Pi(w.App(p, w.V(0)), d)));
        ExprId Call(ExprId family) => w.Lam(d, w.Lam(w.App(family, w.V(0)), w.App(take, w.V(1), w.V(0))));
        ExprId Want(ExprId family) => w.Pi(d, w.Pi(w.App(family, w.V(0)), d));
        w.Expect(true, Want(p), Call(p));
        w.Expect(false, Want(q), Call(q));
        w.Expect(true, Want(p), Call(p));
        w.Check();
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_traversal_limit_one_short_of_the_total_is_enforced(bool loaded)
    {
        // use (A : Type) (x y z : A) (r : F A) : A, called on local variables.
        World Build()
        {
            var w = new World(loaded);
            ExprId wrap = w.Ax("F", w.Pi(w.Type, w.Type));
            ExprId use = w.Ax("use", w.Pi(w.Type, w.Pi(w.V(0), w.Pi(w.V(1), w.Pi(w.V(2),
                w.Pi(w.App(wrap, w.V(3)), w.V(4)))))));
            ExprId[] context = [w.Type, w.V(0), w.App(wrap, w.V(1))];
            w.Expect(true, Under(w, context, w.V(2), pi: true),
                Under(w, context, w.App(use, w.V(2), w.V(1), w.V(1), w.V(1), w.V(0)), pi: false));
            return w;
        }
        World free = Build();
        free.Check(1_000_000);
        long total = free.Tc.TraverseStepsThisDeclaration;
        Assert.InRange(total, 5, 500);
        Build().Check(total);
        for (long limit = 1; limit < total; limit++)
            Assert.Throws<BudgetExceededException>(() => Build().Check(limit));
    }
}
