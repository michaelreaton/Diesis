// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Targeted positive and negative tests for Round 25 evaluation and application
/// inference fast paths (loaded/non-loaded InferAppSpecialized spine reads,
/// CheckClosed direct App dispatch, InferRemaining open-app verification,
/// ConvertBinderMiss GatherRetApp/wrapper handling, TryLinkTelescope checkState
/// guard, and EvalNeutralSpine 9..16 arities).
/// </summary>
public sealed class Round25EvalAndInferTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public ExprId Prop { get; }
        public ExprId Type { get; }
        public ExprId A { get; }
        public ExprId A0 { get; }
        public ExprId A1 { get; }
        public ExprId A2 { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = Names.FromParts("motive_u");
            Prop = Arena.Sort(LevelArena.Zero);
            Type = Arena.Sort(Levels.Literal(1));
            A = Ax("A", Type);
            A0 = Ax("a0", A);
            A1 = Ax("a1", A);
            A2 = Ax("a2", A);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Pi(ExprId d, ExprId b) => Arena.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => Arena.Lam(N("x"), d, b);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }
        public ExprId Ax(string name, ExprId type, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), lparams, type, null);
            return lparams.Length == 0 ? C(name) : Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }
        public void Ok(string name, ExprId type, ExprId val, params NameId[] lparams)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), lparams, type, val);
        public void Bad(string name, ExprId type, ExprId val, params NameId[] lparams)
            => Assert.Throws<TypeCheckException>(() => Tc.AddDeclaration(ConstantKind.Definition, N(name), lparams, type, val));
    }

    [Theory]
    [InlineData(9, -1)]
    [InlineData(10, -1)]
    [InlineData(12, -1)]
    [InlineData(16, -1)]
    [InlineData(9, 0)]
    [InlineData(12, 6)]
    [InlineData(16, 15)]
    public void EvalNeutralSpine_wide_arities_preserve_argument_order_and_reject_mismatches(int arity, int badIndex)
    {
        var f = new Fixture();
        ExprId g = f.Ax("g", f.Pi(f.A, f.A));
        ExprId pTy = f.Type;
        for (int i = 0; i < arity; i++) pTy = f.Pi(f.A, pTy);
        ExprId p = f.Ax("P", pTy);

        var bodyArgs = new ExprId[arity];
        var expectedArgs = new ExprId[arity];
        for (int i = 0; i < arity; i++)
        {
            if (i % 3 == 0)
            {
                bodyArgs[i] = f.V(1);
                expectedArgs[i] = f.A0;
            }
            else if (i % 3 == 1)
            {
                bodyArgs[i] = f.App(g, f.V(0));
                expectedArgs[i] = f.App(g, f.A1);
            }
            else
            {
                bodyArgs[i] = f.A2;
                expectedArgs[i] = f.A2;
            }
        }

        ExprId fnBody = f.Lam(f.A, f.Lam(f.A, f.App(p, bodyArgs)));
        f.Ok("mkWide", f.Pi(f.A, f.Pi(f.A, f.Type)), fnBody);
        ExprId call = f.App(f.C("mkWide"), f.A0, f.A1);

        if (badIndex >= 0)
            expectedArgs[badIndex] = expectedArgs[badIndex] == f.A2 ? f.A0 : f.A2;

        ExprId witness = f.Ax("w", f.App(p, expectedArgs));
        if (badIndex >= 0)
            f.Bad($"bad_{arity}_{badIndex}", call, witness);
        else
            f.Ok($"ok_{arity}", call, witness);
    }

    [Fact]
    public void InferRemaining_open_app_arguments_under_forall_and_forallconst_accept_valid_and_reject_mismatch()
    {
        var f = new Fixture();
        ExprId fam = f.Ax("Fam", f.Pi(f.A, f.Type));
        ExprId idA = f.Ax("idA", f.Pi(f.A, f.A));
        ExprId mkFam = f.Ax("mkFam", f.Pi(f.A, f.App(fam, f.V(0))));
        ExprId other = f.Ax("Other", f.Type);
        ExprId o0 = f.Ax("o0", other);

        // Build a function type returning a Pi so InferRemaining handles both Forall (dependent)
        // and ForallConst (non-dependent) arguments with open App expressions.
        ExprId depTy = f.Pi(f.A, f.Pi(f.App(fam, f.V(0)), f.Pi(f.A, f.A)));
        ExprId aliasDef = f.Lam(f.A, depTy);
        f.Ok("DepAlias", f.Pi(f.A, f.Type), aliasDef);
        ExprId useAlias = f.Ax("useAlias", f.Pi(f.A, f.App(f.C("DepAlias"), f.V(0))));

        // Valid: λ x : A => useAlias x (idA x) (mkFam (idA x)) (idA x) : A -> A
        ExprId good = f.Lam(f.A,
            f.App(useAlias, f.V(0), f.App(idA, f.V(0)), f.App(mkFam, f.App(idA, f.V(0))), f.App(idA, f.V(0))));
        f.Ok("rem_good", f.Pi(f.A, f.A), good);

        // Negative 1: wrong type for dependent argument (passes mkFam x instead of mkFam (idA x)).
        ExprId badDep = f.Lam(f.A,
            f.App(useAlias, f.V(0), f.App(idA, f.V(0)), f.App(mkFam, f.V(0)), f.App(idA, f.V(0))));
        f.Bad("rem_bad_dep", f.Pi(f.A, f.A), badDep);

        // Negative 2: wrong type for non-dependent ForallConst open App argument.
        ExprId idOther = f.Ax("idOther", f.Pi(f.A, other));
        ExprId badNonDep = f.Lam(f.A,
            f.App(useAlias, f.V(0), f.App(idA, f.V(0)), f.App(mkFam, f.App(idA, f.V(0))), f.App(idOther, f.V(0))));
        f.Bad("rem_bad_nondep", f.Pi(f.A, f.A), badNonDep);
        _ = o0;
    }

    [Fact]
    public void ConvertBinderMiss_gather_ret_app_and_check_closed_direct_app_accept_convertible_and_reject_bad()
    {
        var f = new Fixture();
        ExprId box = f.Ax("Box", f.Pi(f.A, f.Type));
        // Definition unfolding to Box x so binder domain Box x matches via ConvertBinderMiss -> GatherRetApp -> IsDefEq
        f.Ok("BoxAlias", f.Pi(f.A, f.Type), f.Lam(f.A, f.App(box, f.V(0))));
        ExprId mkBoxAlias = f.Ax("mkBoxAlias", f.Pi(f.A, f.App(f.C("BoxAlias"), f.V(0))));
        ExprId consume = f.Ax("consume", f.Pi(f.A, f.Pi(f.App(box, f.V(0)), f.A)));

        // Closed application exercising CheckClosed direct App dispatch and ConvertBinderMiss
        f.Ok("closed_ok", f.A, f.App(consume, f.A0, f.App(mkBoxAlias, f.A0)));

        // Negative: BoxAlias a1 is not convertible to Box a0
        f.Bad("closed_bad", f.A, f.App(consume, f.A0, f.App(mkBoxAlias, f.A1)));

        // Open application exercising ConvertBinderMiss + GatherRetApp
        f.Ok("open_ok", f.Pi(f.A, f.A), f.Lam(f.A, f.App(consume, f.V(0), f.App(mkBoxAlias, f.V(0)))));
        f.Bad("open_bad", f.Pi(f.A, f.A), f.Lam(f.A, f.App(consume, f.V(0), f.App(mkBoxAlias, f.A1))));
    }
}
