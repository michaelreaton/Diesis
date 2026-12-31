// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Open applications that capture several locals may be checked without building a closure,
/// and the judgment reused for a repeat. These cases pin what such a repeat must still reject.
/// </summary>
public sealed class Round29StagedApplicationTests
{
    private sealed class World
    {
        private readonly bool _loaded;
        private int _declarations;

        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId Type { get; private set; }

        public World(bool loaded)
        {
            _loaded = loaded;
            Arena = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = Names.FromParts("motive_u");
            if (loaded) Arena.BeginBulkLoad();
            Type = Arena.Sort(Levels.Literal(1));
        }

        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId C(string name) => Arena.Const(Names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(Names.FromParts("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public void EndLoad()
        {
            if (!_loaded) return;
            int used = Arena.Count;
            while (!Arena.FillsBlocks()) Arena.BVar(0);
            Arena.EndBulkLoad();
            Assert.True(Arena.CompactLoadedBlocks());
            Assert.True(Arena.LoadedCount >= used);
        }

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, Names.FromParts(name), [], type, null);

        public void Define(ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("case" + _declarations++), [], type, value);
    }

    // f : A -> A -> A -> A, two : A -> A -> A, use : A -> A, pair : A -> A -> A.
    private sealed class Fixture
    {
        public World W { get; }
        public ExprId A { get; }
        public ExprId B { get; }
        public (ExprId Type, ExprId Value) Good, OtherBinding, SameBindings, WrongFirst, WrongMiddle,
            WrongLast, WrongArity, Absent;

        public Fixture(bool loaded)
        {
            W = new World(loaded);
            A = W.C("A");
            B = W.C("B");
            ExprId f = W.C("f"), pair = W.C("pair"), use = W.C("use"), missing = W.C("missing");

            // Under (x y z : A) the open application captures three locals.
            ExprId open = W.App(f, W.V(2), W.V(1), W.V(0));
            ExprId checkedOnce = W.App(use, open);

            Good = Three(A, A, A, W.App(pair, checkedOnce, checkedOnce));

            // The same expression ids under binders (x y : A) (z : B).
            ExprId first = W.Lam(A, checkedOnce);
            ExprId second = W.Lam(B, checkedOnce);
            ExprId consume = W.C("consume");
            OtherBinding = Two(W.App(consume, first, second));
            SameBindings = Two(W.App(W.C("consumeSame"), first, W.Lam(A, checkedOnce)));

            WrongFirst = Three(B, A, A, checkedOnce);
            WrongMiddle = Three(A, B, A, checkedOnce);
            WrongLast = Three(A, A, B, checkedOnce);
            WrongArity = Three(A, A, A, W.App(use, W.App(f, W.V(2), W.V(1), W.V(0), W.V(0))));
            Absent = Three(A, A, A, W.App(use, W.App(f, W.V(2), W.V(1), W.App(missing, W.V(0)))));

            ExprId consumeType = W.Pi(W.Pi(A, A), W.Pi(W.Pi(B, A), A));
            ExprId consumeSameType = W.Pi(W.Pi(A, A), W.Pi(W.Pi(A, A), A));
            ExprId fType = W.Pi(A, W.Pi(A, W.Pi(A, A)));
            ExprId pairType = W.Pi(A, W.Pi(A, A));
            ExprId useType = W.Pi(A, A);
            W.EndLoad();

            W.Axiom("A", W.Type);
            W.Axiom("B", W.Type);
            W.Axiom("f", fType);
            W.Axiom("pair", pairType);
            W.Axiom("use", useType);
            W.Axiom("consume", consumeType);
            W.Axiom("consumeSame", consumeSameType);
        }

        private (ExprId, ExprId) Three(ExprId x, ExprId y, ExprId z, ExprId body)
            => (W.Pi(x, W.Pi(y, W.Pi(z, A))), W.Lam(x, W.Lam(y, W.Lam(z, body))));

        private (ExprId, ExprId) Two(ExprId body)
            => (W.Pi(A, W.Pi(A, A)), W.Lam(A, W.Lam(A, body)));

        public void Accept((ExprId Type, ExprId Value) c) => W.Define(c.Type, c.Value);

        public void Reject((ExprId Type, ExprId Value) c)
            => Assert.Throws<TypeCheckException>(() => W.Define(c.Type, c.Value));
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void A_repeat_is_not_reused_where_a_captured_binding_changes_type(bool loaded, bool ceiling)
    {
        var t = new Fixture(loaded);
        // A ceiling turns the closure-free path off. Both paths give the same verdicts.
        if (ceiling) t.W.Tc.MaxTraverseStepsPerDeclaration = 1_000_000;
        t.Accept(t.Good);
        t.Accept(t.SameBindings);
        t.Reject(t.OtherBinding);
        t.Reject(t.OtherBinding);
        t.Accept(t.SameBindings);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Each_captured_position_is_checked_before_and_after_a_success(bool loaded)
    {
        var t = new Fixture(loaded);
        t.Reject(t.WrongFirst);
        t.Reject(t.WrongMiddle);
        t.Reject(t.WrongLast);
        t.Accept(t.Good);
        // The successful judgment of the same expression must not answer these.
        t.Reject(t.WrongFirst);
        t.Reject(t.WrongMiddle);
        t.Reject(t.WrongLast);
        t.Reject(t.WrongArity);
        t.Accept(t.Good);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_failed_or_absent_check_supplies_no_judgment(bool loaded)
    {
        var t = new Fixture(loaded);
        t.Reject(t.Absent);
        t.Reject(t.Absent);
        t.Reject(t.WrongArity);
        t.Reject(t.WrongArity);
        t.Accept(t.Good);
    }
}
