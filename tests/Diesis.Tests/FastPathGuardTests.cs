// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Boundary and soundness guards for level imax simplification, 3-parameter level-list
/// substitution, wide copied lambda frames (>31 and >64 variables), multi-argument motive
/// lambda domains, known-pattern memoization collisions, closed-prefix copying, peeled-lambda
/// and wide let-chain definition projection, and parametric constructor field projection.
/// </summary>
public sealed class FastPathGuardTests
{
    private sealed class EnvBuilder
    {
        private readonly NameTable _names = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId Prop { get; }
        public ExprId Type0 { get; }

        public EnvBuilder(bool useValueChecker)
        {
            A = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(Env, A) { UseValueChecker = useValueChecker, MotiveUniverse = N("u_m") };
            Prop = A.Sort(LevelArena.Zero);
            Type0 = A.Sort(Levels.Literal(1));
        }

        public NameId N(string s) => _names.FromParts(s);
        public NameId[] Ns(string words) => [.. words.Split(' ', StringSplitOptions.RemoveEmptyEntries).Select(N)];
        public LevelId L(string s) => Levels.Param(N(s));
        public ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }
    }

    [Fact]
    public void Level_IMax_simplifies_all_edge_cases_identically()
    {
        var names = new NameTable();
        var lv = new LevelArena();
        LevelId z = LevelArena.Zero;
        LevelId one = lv.Literal(1);
        LevelId two = lv.Literal(2);
        LevelId u = lv.Param(names.FromParts("u"));
        LevelId v = lv.Param(names.FromParts("v"));
        LevelId su = lv.Succ(u);
        LevelId m = lv.Max(u, v);

        Assert.Equal(z, lv.IMax(u, z));
        Assert.Equal(z, lv.IMax(two, z));
        Assert.Equal(u, lv.IMax(u, u));
        Assert.Equal(u, lv.IMax(z, u));
        Assert.Equal(one, lv.IMax(z, one));
        Assert.Equal(lv.Max(u, one), lv.IMax(u, one));
        Assert.Equal(lv.Max(v, su), lv.IMax(v, su));
        Assert.Equal(LevelKind.IMax, lv.Kind(lv.IMax(u, v)));
        Assert.Equal(LevelKind.IMax, lv.Kind(lv.IMax(u, m)));
        Assert.True(lv.Equiv(lv.IMax(u, su), lv.Max(u, su)));
        Assert.False(lv.Equiv(lv.IMax(u, v), lv.Max(u, v)));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Three_param_level_list_identity_permutation_and_arity_are_checked_accurately(bool useValue)
    {
        var w = new EnvBuilder(useValue);
        LevelId u = w.L("u");
        LevelId v = w.L("v");
        LevelId k = w.L("k");
        LevelId z = w.L("z");
        LevelId l1 = w.Levels.Literal(1);
        LevelId l2 = w.Levels.Literal(2);
        LevelId l3 = w.Levels.Literal(3);
        LevelId l4 = w.Levels.Literal(4);

        // Poly3.{u, v, k} : Type u -> Type v -> Type k -> Prop
        ExprId polyType = w.Pi(w.A.Sort(w.Levels.Succ(u)),
            w.Pi(w.A.Sort(w.Levels.Succ(v)),
                w.Pi(w.A.Sort(w.Levels.Succ(k)), w.Prop)));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("Poly3"), w.Ns("u v k"), polyType, null);

        // Same order (u, v, k) -> identity fast path for len==3
        ExprId sameTy = w.Pi(w.A.Sort(w.Levels.Succ(u)),
            w.Pi(w.A.Sort(w.Levels.Succ(v)),
                w.Pi(w.A.Sort(w.Levels.Succ(k)),
                    w.App(w.C("Poly3", u, v, k), w.A.BVar(2), w.A.BVar(1), w.A.BVar(0)))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("mkSame"), w.Ns("u v k"), sameTy, null);

        // Permuted order (v, u, k) must NOT be confused with identity (u, v, k)
        ExprId permTy = w.Pi(w.A.Sort(w.Levels.Succ(u)),
            w.Pi(w.A.Sort(w.Levels.Succ(v)),
                w.Pi(w.A.Sort(w.Levels.Succ(k)),
                    w.App(w.C("Poly3", v, u, k), w.A.BVar(1), w.A.BVar(2), w.A.BVar(0)))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("useSame"), w.Ns("u v k"), sameTy, w.C("mkSame", u, v, k), ReducibilityKind.Regular);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badPerm"), w.Ns("u v k"), permTy, w.C("mkSame", u, v, k), ReducibilityKind.Regular));

        // Param2 mismatch: 3-param sub {u,v,k} substituting into [u, v, u] must yield [1, 2, 1], NOT [1, 2, 3].
        ExprId uvuTy = w.Pi(w.A.Sort(w.Levels.Succ(u)),
            w.Pi(w.A.Sort(w.Levels.Succ(v)),
                w.Pi(w.A.Sort(w.Levels.Succ(u)),
                    w.Pi(w.App(w.C("Poly3", u, v, u), w.A.BVar(2), w.A.BVar(1), w.A.BVar(0)),
                        w.App(w.C("Poly3", u, v, u), w.A.BVar(3), w.A.BVar(2), w.A.BVar(1))))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("idUVU"), w.Ns("u v k"), uvuTy, null);

        // 4-param sub {u,v,k,z} substituting into 3-level list [u, v, k] must yield 3 levels, NOT 4.
        ExprId fourTy = w.Pi(w.A.Sort(w.Levels.Succ(u)),
            w.Pi(w.A.Sort(w.Levels.Succ(v)),
                w.Pi(w.A.Sort(w.Levels.Succ(k)),
                    w.Pi(w.App(w.C("Poly3", u, v, k), w.A.BVar(2), w.A.BVar(1), w.A.BVar(0)),
                        w.App(w.C("Poly3", u, v, k), w.A.BVar(3), w.A.BVar(2), w.A.BVar(1))))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("idFour"), w.Ns("u v k z"), fourTy, null);

        ExprId a1 = w.A.Sort(l1);
        ExprId a2 = w.A.Sort(l2);
        ExprId a3 = w.A.Sort(l3);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("p121"), [], w.App(w.C("Poly3", l1, l2, l1), a1, a2, a1), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("p123"), [], w.App(w.C("Poly3", l1, l2, l3), a1, a2, a3), null);

        // Concrete instantiation forces SubstituteList on [u, v, u] with sub=[1,2,3] and on [u, v, k] with sub=[1,2,3,4]
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("okParam2"), [],
            w.App(w.C("Poly3", l1, l2, l1), a1, a2, a1),
            w.App(w.C("idUVU", l1, l2, l3), a1, a2, a1, w.C("p121")), ReducibilityKind.Opaque);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("badParam2"), [],
                w.App(w.C("Poly3", l1, l2, l1), a1, a2, a1),
                w.App(w.C("idUVU", l1, l2, l3), a1, a2, a3, w.C("p123")), ReducibilityKind.Opaque));

        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("okArity4"), [],
            w.App(w.C("Poly3", l1, l2, l3), a1, a2, a3),
            w.App(w.C("idFour", l1, l2, l3, l4), a1, a2, a3, w.C("p123")), ReducibilityKind.Opaque);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Multi_argument_motive_domain_accepts_matching_and_rejects_mismatched_body(bool useValue)
    {
        var w = new EnvBuilder(useValue);
        ExprId t = w.C("T");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("T"), [], w.Type0, null);
        ExprId a = w.C("a");
        ExprId b = w.C("b");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("a"), [], t, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("b"), [], t, null);

        // applyMotive : (P : T -> T -> Type) -> (x y : T) -> P x y -> P x y
        ExprId motiveTy = w.Pi(t, w.Pi(t, w.Type0));
        ExprId fnTy = w.Pi(motiveTy,
            w.Pi(t, w.Pi(t,
                w.Pi(w.App(w.A.BVar(2), w.A.BVar(1), w.A.BVar(0)),
                    w.App(w.A.BVar(3), w.A.BVar(2), w.A.BVar(1))))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("applyMotive"), [], fnTy, null);

        // applyMotiveLam : (P : T -> T -> Type) -> (x y : T) -> (T -> T -> P x y) -> P x y
        // Passing a 2-binder lambda exercises CheckOpenLamMulti with a 2-arg BVar motive (EvalRevApp2).
        ExprId fnLamTy = w.Pi(motiveTy,
            w.Pi(t, w.Pi(t,
                w.Pi(w.Pi(t, w.Pi(t, w.App(w.A.BVar(4), w.A.BVar(3), w.A.BVar(2)))),
                    w.App(w.A.BVar(3), w.A.BVar(2), w.A.BVar(1))))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("applyMotiveLam"), [], fnLamTy, null);

        // applyMotiveLam3 : (P : T -> T -> T -> Type) -> (x y z : T) -> (T -> T -> P x y z) -> P x y z
        // Passing a 2-binder lambda exercises EvalRevAppMulti (3-arg BVar motive).
        ExprId motive3Ty = w.Pi(t, w.Pi(t, w.Pi(t, w.Type0)));
        ExprId fnLam3Ty = w.Pi(motive3Ty,
            w.Pi(t, w.Pi(t, w.Pi(t,
                w.Pi(w.Pi(t, w.Pi(t, w.App(w.A.BVar(5), w.A.BVar(4), w.A.BVar(3), w.A.BVar(2)))),
                    w.App(w.A.BVar(4), w.A.BVar(3), w.A.BVar(2), w.A.BVar(1)))))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("applyMotiveLam3"), [], fnLam3Ty, null);

        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("Q"), [], motiveTy, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("Q3"), [], motive3Ty, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("qab"), [], w.App(w.C("Q"), a, b), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("qba"), [], w.App(w.C("Q"), b, a), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("qaba"), [], w.App(w.C("Q3"), a, b, a), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("qbaa"), [], w.App(w.C("Q3"), b, a, a), null);

        ExprId lamMotive = w.Lam(t, w.Lam(t, w.App(w.C("Q"), w.A.BVar(1), w.A.BVar(0))));
        ExprId lamMotive3 = w.Lam(t, w.Lam(t, w.Lam(t, w.App(w.C("Q3"), w.A.BVar(2), w.A.BVar(1), w.A.BVar(0)))));

        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("ok2"), [], w.App(w.C("Q"), a, b),
            w.App(w.C("applyMotive"), lamMotive, a, b, w.C("qab")), ReducibilityKind.Regular);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("bad2"), [], w.App(w.C("Q"), a, b),
                w.App(w.C("applyMotive"), lamMotive, a, b, w.C("qba")), ReducibilityKind.Regular));

        // 2-arg and 3-arg motive 2-binder lambda arguments (valid + rejected)
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("okLam2"), [], w.App(w.C("Q"), a, b),
            w.App(w.C("applyMotiveLam"), lamMotive, a, b, w.Lam(t, w.Lam(t, w.C("qab")))), ReducibilityKind.Regular);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badLam2"), [], w.App(w.C("Q"), a, b),
                w.App(w.C("applyMotiveLam"), lamMotive, a, b, w.Lam(t, w.Lam(t, w.C("qba")))), ReducibilityKind.Regular));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("okLam3"), [], w.App(w.C("Q3"), a, b, a),
            w.App(w.C("applyMotiveLam3"), lamMotive3, a, b, a, w.Lam(t, w.Lam(t, w.C("qaba")))), ReducibilityKind.Regular);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badLam3"), [], w.App(w.C("Q3"), a, b, a),
                w.App(w.C("applyMotiveLam3"), lamMotive3, a, b, a, w.Lam(t, w.Lam(t, w.C("qbaa")))), ReducibilityKind.Regular));

        // Partial call (too few args) and non-unfolding axiom motive Q
        ExprId partialTy = w.Pi(t, w.Pi(w.App(w.C("Q"), a, w.A.BVar(0)), w.App(w.C("Q"), a, w.A.BVar(1))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("okPartial"), [], partialTy,
            w.App(w.C("applyMotive"), lamMotive, a), ReducibilityKind.Regular);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("okOpaque"), [], w.App(w.C("Q"), a, b),
            w.App(w.C("applyMotiveLam"), w.C("Q"), a, b, w.Lam(t, w.Lam(t, w.C("qab")))), ReducibilityKind.Regular);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badOpaque"), [], w.App(w.C("Q"), a, b),
                w.App(w.C("applyMotiveLam"), w.C("Q"), a, b, w.Lam(t, w.Lam(t, w.C("qba")))), ReducibilityKind.Regular));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Known_pattern_memo_respects_expr_identity_on_bucket_collision(bool useValue)
    {
        var w = new EnvBuilder(useValue);
        ExprId t = w.C("T");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("T"), [], w.Type0, null);
        ExprId a = w.C("a");
        ExprId b = w.C("b");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("a"), [], t, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("b"), [], t, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("wrap"), [], w.Pi(t, t), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("F1"), [], w.Pi(t, w.Type0), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("F2"), [], w.Pi(t, w.Type0), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("f1a"), [], w.App(w.C("F1"), w.App(w.C("wrap"), a)), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("f1b"), [], w.App(w.C("F1"), w.App(w.C("wrap"), b)), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("f2a"), [], w.App(w.C("F2"), w.App(w.C("wrap"), a)), null);

        // Nested (non-flat) domain 1: F1 (wrap (BVar 0)) so it compiles through PatternOf into _patternMemo.
        ExprId wrapB0 = w.App(w.C("wrap"), w.A.BVar(0));
        ExprId dom1 = w.App(w.C("F1"), wrapB0);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("use1"), [], w.Pi(t, w.Pi(dom1, t)), null);

        // Pad ExprArena so dom2 = F2 (wrap (BVar 0)) lands in the exact same _patternMemo bucket (mod 8192).
        ExprId f2 = w.C("F2");
        uint targetBucket = dom1.Value & 8191u;
        ExprId pad = a;
        while (((uint)w.A.End & 8191u) != targetBucket)
            pad = w.A.App(f2, pad);
        ExprId dom2 = w.A.App(f2, wrapB0);
        Assert.Equal(targetBucket, dom2.Value & 8191u);
        Assert.NotEqual(dom1, dom2);

        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("use2"), [], w.Pi(t, w.Pi(dom2, t)), null);

        // Call use1 on two distinct arguments so the 2nd call compiles dom1 into _patternMemo[targetBucket].
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("c1a"), [], t, w.App(w.C("use1"), a, w.C("f1a")), ReducibilityKind.Regular);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("c1b"), [], t, w.App(w.C("use1"), b, w.C("f1b")), ReducibilityKind.Regular);

        // Now use2's telescope compiles with dom2 colliding with dom1's bucket:
        // f2a must be accepted and f1a must be rejected.
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("c2ok"), [], t, w.App(w.C("use2"), a, w.C("f2a")), ReducibilityKind.Regular);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("c2bad"), [], t, w.App(w.C("use2"), a, w.C("f1a")), ReducibilityKind.Regular));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Closed_prefix_reused_in_open_application_preserves_argument_positions(bool useValue)
    {
        var w = new EnvBuilder(useValue);
        ExprId t = w.C("T");
        ExprId u = w.C("U");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("T"), [], w.Type0, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("U"), [], w.Type0, null);
        ExprId a = w.C("a");
        ExprId b = w.C("b");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("a"), [], t, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("b"), [], u, null);

        // g : T -> U -> T -> U -> T
        ExprId gTy = w.Pi(t, w.Pi(u, w.Pi(t, w.Pi(u, t))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("g"), [], gTy, null);

        // Shared closed prefix `g a b` applied to open variables in two lambdas.
        ExprId closedPrefix = w.App(w.C("g"), a, b);
        ExprId okFn = w.Lam(t, w.Lam(u, w.App(closedPrefix, w.A.BVar(1), w.A.BVar(0))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("prefOk1"), [], w.Pi(t, w.Pi(u, t)), okFn, ReducibilityKind.Regular);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("prefOk2"), [], w.Pi(t, w.Pi(u, t)), okFn, ReducibilityKind.Regular);

        // Swapped argument types after the closed prefix must be rejected.
        ExprId badFn = w.Lam(t, w.Lam(u, w.App(closedPrefix, w.A.BVar(0), w.A.BVar(1))));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("prefBad"), [], w.Pi(t, w.Pi(u, t)), badFn, ReducibilityKind.Regular));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Wide_copied_lambda_past_31_and_64_binders_preserves_exact_variable_identity(bool useValue)
    {
        var w = new EnvBuilder(useValue);
        ExprId t = w.C("T");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("T"), [], w.Type0, null);
        ExprId pairTy = w.Pi(t, w.Pi(t, t));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("f"), [], pairTy, null);

        ExprId eqT = w.Pi(w.Type0, w.Pi(w.A.BVar(0), w.Pi(w.A.BVar(1), w.Prop)));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("Eq0"), [], eqT, null);
        ExprId reflT = w.Pi(w.Type0, w.Pi(w.A.BVar(0), w.App(w.C("Eq0"), w.A.BVar(1), w.A.BVar(0), w.A.BVar(0))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("refl0"), [], reflT, null);

        foreach (int depth in (int[])[36, 66])
        {
            ExprId inner1 = w.Lam(t, w.App(w.C("f"), w.A.BVar(0), w.A.BVar((uint)(depth - 1))));
            ExprId inner2 = w.Lam(t, w.App(w.C("f"), w.A.BVar(0), w.A.BVar((uint)(depth - 2))));
            ExprId body = w.App(w.C("f"), w.App(inner1, w.A.BVar(0)), w.App(inner2, w.A.BVar(0)));
            ExprId fn = body;
            ExprId ty = t;
            for (int i = 0; i < depth; i++)
            {
                fn = w.Lam(t, fn);
                ty = w.Pi(t, ty);
            }
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N($"wideOk{depth}"), [], ty, fn, ReducibilityKind.Regular);

            ExprId badBody = w.App(w.C("refl0"), w.Pi(t, t), inner1);
            ExprId badTy = w.App(w.C("Eq0"), w.Pi(t, t), inner1, inner2);
            for (int i = 0; i < depth; i++)
            {
                badBody = w.Lam(t, badBody);
                badTy = w.Pi(t, badTy);
            }
            Assert.Throws<TypeCheckException>(() =>
                w.Tc.AddDeclaration(ConstantKind.Theorem, w.N($"wideBad{depth}"), [], badTy, badBody, ReducibilityKind.Opaque));
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Constructor_field_and_peeled_let_projection_respect_params_arity_and_wide_lets(bool useValue)
    {
        var w = new EnvBuilder(useValue);
        ExprId t = w.C("T");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("T"), [], w.Type0, null);
        ExprId a = w.C("a");
        ExprId b = w.C("b");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("a"), [], t, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("b"), [], t, null);

        // Parametric structure Box (A : Type) : Type := mk (val : A) (NumParams = 1, NumFields = 1)
        NameId boxName = w.N("Box");
        NameId boxMk = w.N("Box.mk");
        ExprId boxMkTy = w.Pi(w.Type0, w.Pi(w.A.BVar(0), w.App(w.C("Box"), w.A.BVar(1))));
        w.Tc.AddInductive(
            new InductiveDecl(boxName, [], w.Pi(w.Type0, w.Type0), 1, 0, [new ConstructorDecl(boxMk, boxMkTy)]),
            w.N("Box.rec"));

        // Structure Pair : Type := mk (fst : T) (snd : T -> T)
        NameId pairName = w.N("Pair");
        NameId mkName = w.N("Pair.mk");
        ExprId mkTy = w.Pi(t, w.Pi(w.Pi(t, t), w.C("Pair")));
        w.Tc.AddInductive(
            new InductiveDecl(pairName, [], w.Type0, 0, 0, [new ConstructorDecl(mkName, mkTy)]),
            w.N("Pair.rec"));

        // Short let-chain (<=32 registers) with peeled lambda field
        ExprId makePairVal = w.Lam(t,
            w.A.Let(w.N("y"), t, w.A.BVar(0),
                w.App(w.C("Pair.mk"), w.A.BVar(0), w.Lam(t, w.A.BVar(1)))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("makePair"), [], w.Pi(t, w.C("Pair")), makePairVal, ReducibilityKind.Regular);

        // Wide let-chain (34 lets > 32, hitting the env fallback loop in ProjectDefinitionWithLets)
        ExprId wideBody = w.App(w.C("Pair.mk"), w.A.BVar(0), w.Lam(t, w.A.BVar(1)));
        for (int i = 0; i < 34; i++)
            wideBody = w.A.Let(w.N($"y{i}"), t, w.A.BVar(0), wideBody);
        ExprId makePairWide = w.Lam(t, wideBody);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("makePairWide"), [], w.Pi(t, w.C("Pair")), makePairWide, ReducibilityKind.Regular);

        ExprId eqT = w.Pi(w.Type0, w.Pi(w.A.BVar(0), w.Pi(w.A.BVar(1), w.Prop)));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("Eq0"), [], eqT, null);
        ExprId reflT = w.Pi(w.Type0, w.Pi(w.A.BVar(0), w.App(w.C("Eq0"), w.A.BVar(1), w.A.BVar(0), w.A.BVar(0))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("refl0"), [], reflT, null);

        // Parametric constructor field projection checks NumParams offset
        ExprId boxProj = w.A.Proj(boxName, 0, w.App(w.C("Box.mk"), t, a));
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("boxOk"), [], w.App(w.C("Eq0"), t, boxProj, a), w.App(w.C("refl0"), t, a), ReducibilityKind.Opaque);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("boxBad"), [], w.App(w.C("Eq0"), t, boxProj, b), w.App(w.C("refl0"), t, a), ReducibilityKind.Opaque));

        // Short and wide let-chain projections
        ExprId p0 = w.A.Proj(pairName, 0, w.App(w.C("makePair"), a));
        ExprId p1 = w.App(w.A.Proj(pairName, 1, w.App(w.C("makePair"), a)), b);
        ExprId pw0 = w.A.Proj(pairName, 0, w.App(w.C("makePairWide"), a));
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("projOk0"), [], w.App(w.C("Eq0"), t, p0, a), w.App(w.C("refl0"), t, a), ReducibilityKind.Opaque);
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("projOk1"), [], w.App(w.C("Eq0"), t, p1, a), w.App(w.C("refl0"), t, a), ReducibilityKind.Opaque);
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("projWideOk0"), [], w.App(w.C("Eq0"), t, pw0, a), w.App(w.C("refl0"), t, a), ReducibilityKind.Opaque);

        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("projBad0"), [], w.App(w.C("Eq0"), t, p0, b), w.App(w.C("refl0"), t, a), ReducibilityKind.Opaque));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("projBad1"), [], w.App(w.C("Eq0"), t, p1, b), w.App(w.C("refl0"), t, a), ReducibilityKind.Opaque));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("projWideBad0"), [], w.App(w.C("Eq0"), t, pw0, b), w.App(w.C("refl0"), t, a), ReducibilityKind.Opaque));
    }

    private delegate uint EvalRevDelegate(ExprId expr, ReadOnlySpan<uint> registers, uint sub, uint epoch);

    [Fact]
    public void Wide_copied_lambda_past_31_preserves_high_variable_bindings()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        var lines = new List<string>
        {
            "{\"meta\":{\"format\":{\"version\":\"" + LeanProfile.ExportVersion + "\"}}}",
            """{"in":1,"str":{"pre":0,"str":"f"}}""",
            """{"in":2,"str":{"pre":0,"str":"T"}}""",
            """{"in":3,"str":{"pre":0,"str":"x"}}""",
        };
        int nextId = 0;
        int Line(string body)
        {
            int id = nextId++;
            lines.Add(body.Replace("@", id.ToString(System.Globalization.CultureInfo.InvariantCulture), StringComparison.Ordinal));
            return id;
        }
        int f = Line("""{"const":{"name":1,"us":[]},"ie":@}""");
        int ty = Line("""{"const":{"name":2,"us":[]},"ie":@}""");
        int b1 = Line("""{"bvar":1,"ie":@}""");
        int b63 = Line("""{"bvar":63,"ie":@}""");
        int b64 = Line("""{"bvar":64,"ie":@}""");

        // Representative lambda: reads low loose var 0 (BVar 1) and high loose var 62 (BVar 63).
        int repApp1 = Line($$$"""{"app":{"arg":{{{b1}}},"fn":{{{f}}}},"ie":@}""");
        int repBody = Line($$$"""{"app":{"arg":{{{b63}}},"fn":{{{repApp1}}}},"ie":@}""");
        int repLam = Line($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{repBody}}},"name":3,"type":{{{ty}}}}}""");

        // Copy lambda: structurally identical, reading loose var 0 (BVar 1) and loose var 63 (BVar 64).
        int copyBody = Line($$$"""{"app":{"arg":{{{b64}}},"fn":{{{repApp1}}}},"ie":@}""");
        int copyLam = Line($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{copyBody}}},"name":3,"type":{{{ty}}}}}""");
        // One full arena block (1 << 18) populates ExprArena.LoadedNodes for ShapeNumbers.
        for (int i = 0; i < 1 << 18; i++) Line("""{"bvar":0,"ie":@}""");

        var text = new StringBuilder();
        foreach (string l in lines) text.Append(l).Append('\n');
        ExportFile file = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
        WideWords.Give(file.Exprs, named: true);

        var store = new ValueStore();
        var checker = new ValueChecker(new TypeChecker(new Env(), file.Exprs), new Env(), file.Exprs, file.Levels, store);
        store = checker; // It has taken over what the store held.
        store.Shapes = checker;
        T Method<T>(string name) where T : Delegate => typeof(ValueChecker).GetMethod(name, Hidden)!.CreateDelegate<T>(checker);
        void Set(string name, object value) => typeof(ValueChecker).GetField(name, Hidden)!.SetValue(checker, value);
        Method<Action>("SyncShapeLoaded")();
        Set("_shapeNumbers", file.Exprs.LoadedShapes);
        Set("_wideNames", file.Exprs.LoadedWideShapes);
        Set("_fuelGranted", long.MaxValue / 2);
        Method<Action>("RefreshBurnLimit")();

        uint[] regs = new uint[80];
        for (int i = 0; i < regs.Length; i++)
            regs[i] = store.MkConstMono(new NameId(5000 + i));

        var eval = Method<EvalRevDelegate>("EvalRev");
        var nextEpoch = Method<Func<uint>>("NextRevEpoch");
        uint repVal = eval(Nth(repLam), regs, ValueStore.EmptySub, nextEpoch());
        uint copyVal = eval(Nth(copyLam), regs, ValueStore.EmptySub, nextEpoch());
        ref readonly ValNode lamNode = ref store.Nodes[copyVal];
        Assert.Equal(ValKind.Lam, lamNode.Kind);
        // Copy maps to repLam with loose var 0 <- regs[^1] and loose var 62 <- regs[^64].
        Assert.Equal(Nth(repLam).Value, lamNode.A);
        Assert.Equal(regs[^1], store.EnvLookup(lamNode.B, 0));
        Assert.Equal(regs[^64], store.EnvLookup(lamNode.B, 62));
        Assert.NotEqual(repVal, copyVal);
    }

    [Fact]
    public void Captured_closure_bucket_collision_distinguishes_different_captures()
    {
        var store = new ValueStore(initialCapacity: 64);
        var ids = new HashSet<int>();
        for (int i = 0; i < 400; i++)
        {
            uint a0 = store.MkConstMono(new NameId(2000 + i));
            uint a1 = store.MkConstMono(new NameId(3000 + (i * 3)));
            uint a2 = store.MkConstMono(new NameId(4000 + (i * 7)));
            uint env = store.EnvPush(store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, a0), a1), a2);
            // Sync _flat view onto env so FindOrAddCaptured takes the direct bucket path.
            _ = store.EnvLookup(env, 0);
            int id = store.FindOrAddCaptured(expr: 42u, env, support: 0b111UL, create: true);
            Assert.True(id > 0);
            Assert.True(ids.Add(id), $"Duplicate closure id {id} returned for distinct captures at iteration {i}");
        }
    }
}
