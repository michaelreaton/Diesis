// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The type of an application that ends in a sort or a constant reads no argument, and is kept
/// for the head as it is written. Heads with other levels, heads at the same place of the table,
/// other sessions, scratch stores and terms made during the run each need an answer of their own.
/// </summary>
public sealed class ResultsKeptForHeadsTests
{
    private const int Places = 16384;

    private sealed class World
    {
        private readonly List<(ConstantKind Kind, string Name, NameId[] Levels, ExprId Type, ExprId? Value, bool Good)> _pending = [];
        private readonly bool _loaded;
        private readonly NameTable _names = new();

        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId D { get; }

        public World(bool loaded)
        {
            _loaded = loaded;
            A = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, A) { UseValueChecker = true };
            if (loaded) A.BeginBulkLoad();
            D = Ax("D", Sort(1));
            foreach (string x in (string[])["a", "b", "c"]) Ax(x, D);
            Ax("both", Pi(D, Pi(D, D)));
            // sort.{u} : D -> Sort (u+1), wantsSortN : Sort (N+1) -> D
            Ax("sort", Pi(D, A.Sort(Levels.Succ(U))), "u");
            // K.{u} : Sort (u+1), const.{u} : D -> K.{u}, wantsConstN : K.{N} -> D
            Ax("K", A.Sort(Levels.Succ(U)), "u");
            Ax("const", Pi(D, C("K", U)), "u");
            Ax("sortOf", Pi(A.Sort(Levels.Succ(U)), D), "u");
            Ax("constOf", Pi(C("K", U), D), "u");
            for (int n = 0; n < 4; n++)
            {
                Ax("wantsSort" + n, Pi(Sort(n + 1), D));
                Ax("wantsConst" + n, Pi(C("K", L(n)), D));
            }
        }

        public LevelId U => Levels.Param(N("u"));
        public LevelId V => Levels.Param(N("v"));
        public LevelId L(int n) => Levels.Literal(n);
        public NameId N(string s) => _names.FromParts(s);
        public ExprId Sort(int n) => A.Sort(L(n));
        public ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);

        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }

        public ExprId All(params ExprId[] parts)
        {
            ExprId all = parts[0];
            for (int i = 1; i < parts.Length; i++) all = App(C("both"), all, parts[i]);
            return all;
        }

        public ExprId Ax(string name, ExprId type, params string[] levels)
        {
            _pending.Add((ConstantKind.Axiom, name, Array.ConvertAll(levels, N), type, null, true));
            return C(name, Array.ConvertAll(levels, l => Levels.Param(N(l))));
        }

        /// <summary>A definition of type D -> D with this body, in which variable 0 may occur.</summary>
        public void Expect(bool good, ExprId body, params string[] levels)
            => _pending.Add((ConstantKind.Definition, "case" + _pending.Count, Array.ConvertAll(levels, N), Pi(D, D), Lam(D, body), good));

        public void Load()
        {
            if (!_loaded) return;
            int used = A.Count;
            while (!A.FillsBlocks()) A.BVar(0);
            A.EndBulkLoad();
            Assert.True(A.CompactLoadedBlocks());
            Assert.True(A.LoadedCount >= used);
        }

        public void Check()
        {
            Load();
            foreach (var (kind, name, levels, type, value, good) in _pending)
            {
                void Add() => Tc.AddDeclaration(kind, N(name), levels, type, value);
                if (good) Add();
                else Assert.Throws<TypeCheckException>(Add);
            }
        }
    }

    [Theory]
    [InlineData(false, "Sort")]
    [InlineData(true, "Sort")]
    [InlineData(false, "Const")]
    [InlineData(true, "Const")]
    public void Heads_with_other_levels_have_other_results(bool loaded, string kind)
    {
        var w = new World(loaded);
        string head = kind.ToLowerInvariant();
        ExprId Made(int level, ExprId x) => w.App(w.C(head, w.L(level)), x);
        ExprId Use(int wanted, int level, ExprId x) => w.App(w.C("wants" + kind + wanted), Made(level, x));
        ExprId[] xs = [w.A.BVar(0), w.C("a"), w.C("b"), w.C("c")];
        for (int turn = 0; turn < 2; turn++)
            for (int p = 0; p < 4; p++)
                for (int q = 0; q < 4; q++)
                {
                    // The same heads again and again, over a variable and over closed arguments.
                    w.Expect(true, w.All(Use(p, p, xs[0]), Use(q, q, xs[1]), Use(p, p, xs[2]), Use(q, q, xs[3])));
                    if (p == q) continue;
                    w.Expect(false, w.All(Use(p, p, xs[0]), Use(q, q, xs[1]), Use(q, p, xs[2])));
                    w.Expect(false, w.All(Use(p, p, xs[1]), Use(q, q, xs[0]), Use(p, q, xs[0])));
                    w.Expect(false, w.All(Use(p, p, xs[0]), Use(p, q, xs[0])));
                }
        w.Check();
    }

    [Theory]
    [InlineData(false, "sort")]
    [InlineData(true, "sort")]
    [InlineData(false, "const")]
    [InlineData(true, "const")]
    public void Heads_with_parameters_follow_the_parameters(bool loaded, string head)
    {
        var w = new World(loaded);
        LevelId[] levels = [w.U, w.V, w.Levels.Succ(w.U), w.Levels.Max(w.U, w.V), w.L(1)];
        ExprId Use(LevelId wanted, LevelId level, ExprId x) => w.App(w.C(head + "Of", wanted), w.App(w.C(head, level), x));
        foreach (LevelId p in levels)
            foreach (LevelId q in levels)
            {
                w.Expect(true, w.All(Use(p, p, w.A.BVar(0)), Use(q, q, w.C("a")), Use(p, p, w.C("b"))), "u", "v");
                if (p != q) w.Expect(false, w.All(Use(p, p, w.A.BVar(0)), Use(q, q, w.C("a")), Use(p, q, w.C("b"))), "u", "v");
            }
        w.Check();
    }

    [Theory]
    [InlineData("Sort")]
    [InlineData("Const")]
    public void Heads_at_the_same_place_of_the_table_are_told_apart(string kind)
    {
        var w = new World(loaded: true);
        string head = kind.ToLowerInvariant();
        ExprId first = w.C(head, w.L(0));
        while ((w.A.End - (int)first.Value) % Places != 0) w.A.BVar(0);
        ExprId second = w.C(head, w.L(1));
        Assert.Equal(first.Value % Places, second.Value % Places);
        Assert.NotEqual(first.Value, second.Value);
        ExprId Use(int wanted, ExprId f, ExprId x) => w.App(w.C("wants" + kind + wanted), w.App(f, x));
        ExprId x = w.A.BVar(0), a = w.C("a"), b = w.C("b");
        for (int turn = 0; turn < 2; turn++)
        {
            w.Expect(true, w.All(Use(0, first, x), Use(1, second, x), Use(0, first, a), Use(1, second, b)));
            w.Expect(false, w.All(Use(0, first, x), Use(0, second, x)));
            w.Expect(false, w.All(Use(1, second, x), Use(1, first, x)));
        }
        w.Check();
    }

    // ---- the table itself --------------------------------------------------

    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class Table
    {
        private readonly ValueChecker _checker;
        private readonly World _w;
        public Table(World w)
        {
            _w = w;
            _checker = new ValueChecker(w.Tc, w.Env, w.A, w.Levels);
            // A check sets the limits. Here nothing is checked, so they are set by hand.
            Set("_boundLimit", long.MaxValue / 2);
            Set("_burnLimit", long.MaxValue / 2);
            // So is the reference to the loaded terms, which every entry renews.
            Call("SyncShapeLoaded");
        }

        private static CheckerMember Field(string name) => new(name);
        public T Get<T>(string name) => (T)Field(name).GetValue(_checker)!;
        public void Set(string name, object value) => Field(name).SetValue(_checker, value);
        public void EnterScratch() => CheckerWays.EnterScratch(_checker, 1);
        public void Call(string name) => typeof(ValueChecker).GetMethod(name, Hidden, [])!.Invoke(_checker, null);

        public uint SortAsked(ExprId head, int level)
            => (uint)typeof(ValueChecker).GetMethod("ResultOfHead", Hidden)!.Invoke(_checker, [head.Value, (uint)_w.L(level).Value, ValueStore.EmptySub, default(ExprId)])!;

        public (ulong Key, uint Value) this[ExprId head]
        {
            get
            {
                object slot = Get<Array>("_headResults").GetValue((int)(head.Value % Places))!;
                return ((ulong)slot.GetType().GetField("Key", Hidden)!.GetValue(slot)!, (uint)slot.GetType().GetField("Value", Hidden)!.GetValue(slot)!);
            }
            set
            {
                Array slots = Get<Array>("_headResults");
                object slot = slots.GetValue((int)(head.Value % Places))!;
                slot.GetType().GetField("Key", Hidden)!.SetValue(slot, value.Key);
                slot.GetType().GetField("Value", Hidden)!.SetValue(slot, value.Value);
                slots.SetValue(slot, (int)(head.Value % Places));
            }
        }

        public ulong KeyOf(ExprId head) => (ulong)head.Value << 32 | Get<uint>("_generation");
    }

    [Fact]
    public void A_result_is_kept_for_one_head_and_one_session()
    {
        var w = new World(loaded: true);
        ExprId head = w.C("sort", w.L(0));
        w.Load();
        var table = new Table(w);
        uint one = table.SortAsked(head, 1), two = table.SortAsked(w.C("a"), 2);
        Assert.NotEqual(one, two);
        Assert.Equal((table.KeyOf(head), one), table[head]);

        // What is kept is what is given, and only as long as the session lasts.
        table[head] = (table.KeyOf(head), two);
        Assert.Equal(two, table.SortAsked(head, 1));
        table.Call("ResetPrograms");
        Assert.Equal(one, table.SortAsked(head, 1));
        Assert.Equal((table.KeyOf(head), one), table[head]);
    }

    [Fact]
    public void Nothing_is_left_when_the_sessions_are_counted_from_the_start_again()
    {
        var w = new World(loaded: true);
        ExprId head = w.C("sort", w.L(0));
        w.Load();
        var table = new Table(w);
        uint one = table.SortAsked(head, 1), two = table.SortAsked(w.C("a"), 2);
        table[head] = ((ulong)head.Value << 32 | 1, two);
        table.Set("_generation", uint.MaxValue);
        table.Call("ResetPrograms");
        Assert.Equal(1u, table.Get<uint>("_generation"));
        Assert.Equal((0UL, 0u), table[head]);
        Assert.Equal(one, table.SortAsked(head, 1));
    }

    [Fact]
    public void A_scratch_store_neither_reads_nor_writes_the_table()
    {
        var w = new World(loaded: true);
        ExprId head = w.C("sort", w.L(0));
        w.Load();
        var table = new Table(w);
        table.EnterScratch();
        uint one = table.SortAsked(head, 1);
        Assert.Equal((0UL, 0u), table[head]);
        table[head] = (table.KeyOf(head), one + 1);
        Assert.Equal(one, table.SortAsked(head, 1));
        Assert.Equal((table.KeyOf(head), one + 1), table[head]);
    }

    [Fact]
    public void Nothing_is_kept_for_a_term_made_during_the_run()
    {
        var w = new World(loaded: true);
        w.Load();
        ExprId head = w.C("sort", w.L(3));
        Assert.True(head.Value >= (uint)w.A.LoadedNodes.Length);
        var table = new Table(w);
        uint one = table.SortAsked(head, 1);
        Assert.NotEqual(0u, one);
        Assert.Equal((0UL, 0u), table[head]);
        Assert.Equal(table.SortAsked(head, 2), table.SortAsked(head, 2));
        Assert.NotEqual(one, table.SortAsked(head, 2));
    }
}
