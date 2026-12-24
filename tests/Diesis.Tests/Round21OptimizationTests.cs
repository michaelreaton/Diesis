// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Targeted regression tests covering Round 21 optimizations:
/// - Overflow 1- and 2-variable capture metadata in Node.Flags (PackInlineSupport / DemandNode / EvalRevMiss)
/// - AVX2 PackSupportBlock parity with scalar packing across sparse and dense overflow blocks
/// - Specialized SortConstDomain / SortParamDomain / SortSuccParamDomain and LevelArena.IsSuccOf
/// - 64-bit UParamSetIsSubset bitmask fast path and >63-param wide fallback
/// - AppConst5 / InternApp5 / InternApp6 / InternApp7 / InternApp8 and EvalNeutralSpine8 arities 5..9
/// - Reusable flat compiler/eval buffers (PlanCompiler, InferAppSpecialized, ExecTelePlan, SameApplication)
/// - Alpha-invariant ShiftedSlot signature matching & mismatch rejection
/// - ValueStore 1-push-over-dense-frame flat cache, TryEnvLookup2Other _altEnvId hit, and EnvsAgreeOnSupportDiff
/// - Level substitution fast paths (Succ(Param), identity 1/2-param lists, RegisterList 1-elem)
/// - DefEq firstDiff reverse CompareVisibleSpines & closed-bool guard parity
/// </summary>
public abstract class Round21OptimizationTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    [Fact]
    public void Overflow_support_1_2_and_3_vars_match_exact_mask_and_typecheck()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        ExprId type = arena.Sort(levels.Literal(1));
        NameId tyA = names.FromParts("A");
        tc.AddDeclaration(ConstantKind.Axiom, tyA, Array.Empty<NameId>(), type, null);
        ExprId a = arena.Const(tyA, ReadOnlySpan<LevelId>.Empty);

        NameId f1 = names.FromParts("f1");
        NameId f2 = names.FromParts("f2");
        NameId f3 = names.FromParts("f3");
        tc.AddDeclaration(ConstantKind.Axiom, f1, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("x"), a, a), null);
        tc.AddDeclaration(ConstantKind.Axiom, f2, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("x"), a, arena.Forall(names.FromParts("y"), a, a)), null);
        tc.AddDeclaration(ConstantKind.Axiom, f3, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("x"), a, arena.Forall(names.FromParts("y"), a, arena.Forall(names.FromParts("z"), a, a))), null);

        ExprId cF1 = arena.Const(f1, ReadOnlySpan<LevelId>.Empty);
        ExprId cF2 = arena.Const(f2, ReadOnlySpan<LevelId>.Empty);
        ExprId cF3 = arena.Const(f3, ReadOnlySpan<LevelId>.Empty);

        // 1-var overflow: f1 (BVar 15)
        ExprId oneVar = arena.App(cF1, arena.BVar(15));
        // 2-var overflow: f2 (BVar 2) (BVar 15) and f2 (BVar 13) (BVar 16)
        ExprId twoVarLowHigh = arena.App(arena.App(cF2, arena.BVar(2)), arena.BVar(15));
        ExprId twoVarBothHigh = arena.App(arena.App(cF2, arena.BVar(13)), arena.BVar(16));
        // 3-var overflow: f3 (BVar 1) (BVar 13) (BVar 17)
        ExprId threeVar = arena.App(arena.App(arena.App(cF3, arena.BVar(1)), arena.BVar(13)), arena.BVar(17));

        Assert.Equal(1u << 15, arena.SupportMask(oneVar));
        Assert.Equal((1u << 2) | (1u << 15), arena.SupportMask(twoVarLowHigh));
        Assert.Equal((1u << 13) | (1u << 16), arena.SupportMask(twoVarBothHigh));
        Assert.Equal((1u << 1) | (1u << 13) | (1u << 17), arena.SupportMask(threeVar));

        // Combine all four inside an 18-deep lambda and verify type checking + shared-closure reuse.
        ExprId body = arena.App(arena.App(cF2, arena.App(arena.App(cF2, oneVar), twoVarLowHigh)),
            arena.App(arena.App(cF2, twoVarBothHigh), threeVar));
        ExprId lam = body;
        ExprId pi = a;
        for (int i = 0; i < 18; i++)
        {
            NameId bn = names.FromParts($"x{i}");
            lam = arena.Lam(bn, a, lam);
            pi = arena.Forall(bn, a, pi);
        }

        NameId defName = names.FromParts("overflow_capture_def");
        tc.AddDeclaration(ConstantKind.Definition, defName, Array.Empty<NameId>(), pi, lam);
        Assert.True(env.Contains(defName));
    }

    [Fact]
    public void Telescopes_arities_5_through_9_and_repeated_plan_compilation_check_cleanly()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        NameId uName = names.FromParts("u");
        LevelId u = levels.Param(uName);
        ExprId sortU = arena.Sort(u);

        // Polymorphic constructor/function with arity 5, 6, 7, 8, and 9 returning a dependent application.
        for (int arity = 5; arity <= 9; arity++)
        {
            NameId tagName = names.FromParts($"Tag{arity}");
            NameId mkName = names.FromParts($"mk{arity}");
            ExprId retType = sortU;
            for (int k = arity - 1; k >= 1; k--)
                retType = arena.Forall(names.FromParts($"a{k}"), arena.BVar((uint)(k - 1)), retType);
            retType = arena.Forall(names.FromParts("A"), sortU, retType);
            tc.AddDeclaration(ConstantKind.Axiom, tagName, new[] { uName }, retType, null);

            // Dependent return: (A : Sort u) -> (x1 : A) -> ... -> (x_{arity-1} : A) -> Tag{arity}.{u} A x1 ... x_{arity-1}
            ExprId appRet = arena.Const(tagName, new[] { u });
            for (int k = arity - 1; k >= 0; k--)
                appRet = arena.App(appRet, arena.BVar((uint)k));
            ExprId mkType = appRet;
            for (int k = arity - 1; k >= 1; k--)
                mkType = arena.Forall(names.FromParts($"x{k}"), arena.BVar((uint)(k - 1)), mkType);
            mkType = arena.Forall(names.FromParts("A"), sortU, mkType);
            tc.AddDeclaration(ConstantKind.Axiom, mkName, new[] { uName }, mkType, null);

            // Apply mk{arity} 6 times to trigger Seen1->Seen2->Seen3->TelePlan compilation and execution.
            ExprId ty0 = arena.Sort(levels.Literal(1));
            NameId domN = names.FromParts($"Dom{arity}");
            NameId valN = names.FromParts($"val{arity}");
            tc.AddDeclaration(ConstantKind.Axiom, domN, Array.Empty<NameId>(), ty0, null);
            ExprId dom = arena.Const(domN, ReadOnlySpan<LevelId>.Empty);
            tc.AddDeclaration(ConstantKind.Axiom, valN, Array.Empty<NameId>(), dom, null);
            ExprId val = arena.Const(valN, ReadOnlySpan<LevelId>.Empty);

            LevelId l1 = levels.Literal(1);
            ExprId expected = arena.Const(tagName, new[] { l1 });
            expected = arena.App(expected, dom);
            for (int k = 1; k < arity; k++) expected = arena.App(expected, val);

            ExprId call = arena.Const(mkName, new[] { l1 });
            call = arena.App(call, dom);
            for (int k = 1; k < arity; k++) call = arena.App(call, val);

            for (int rep = 0; rep < 6; rep++)
            {
                NameId thm = names.FromParts($"use_{arity}_{rep}");
                tc.AddDeclaration(ConstantKind.Definition, thm, Array.Empty<NameId>(), expected, call);
                Assert.True(env.Contains(thm));
            }
        }
    }

    [Fact]
    public void Universe_param_subset_handles_64_plus_params_and_sort_succ_param_domains()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        // Create 66 universe parameters to exercise both the 64-bit bitmask path and the >63-param fallback.
        var uparams = new NameId[66];
        var ulevels = new LevelId[66];
        for (int i = 0; i < 66; i++)
        {
            uparams[i] = names.FromParts($"u{i}");
            ulevels[i] = levels.Param(uparams[i]);
        }

        // Polymorphic identity on Sort (u0 + 1) and Sort u65 (testing SortParamDomain & SortSuccParamDomain).
        NameId idPoly = names.FromParts("idPolyWide");
        ExprId idType = arena.Forall(names.FromParts("A"), arena.Sort(levels.Succ(ulevels[0])),
            arena.Forall(names.FromParts("B"), arena.Sort(ulevels[65]),
                arena.Forall(names.FromParts("a"), arena.BVar(1), arena.BVar(2))));
        ExprId idVal = arena.Lam(names.FromParts("A"), arena.Sort(levels.Succ(ulevels[0])),
            arena.Lam(names.FromParts("B"), arena.Sort(ulevels[65]),
                arena.Lam(names.FromParts("a"), arena.BVar(1), arena.BVar(0))));

        tc.AddDeclaration(ConstantKind.Definition, idPoly, uparams, idType, idVal);
        Assert.True(env.Contains(idPoly));

        // Reject an undeclared universe parameter even with >63 declared parameters.
        NameId undeclared = names.FromParts("u_undeclared");
        ExprId badType = arena.Sort(levels.Param(undeclared));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("badWide"), uparams, badType, null));

#if DIESIS_V5
        // Direct LevelArena.IsSuccOf parity check.
        LevelId z = LevelArena.Zero;
        LevelId l1 = levels.Succ(z);
        LevelId l2 = levels.Succ(l1);
        LevelId su0 = levels.Succ(ulevels[0]);
        Assert.True(levels.IsSuccOf(l1, z));
        Assert.True(levels.IsSuccOf(l2, l1));
        Assert.True(levels.IsSuccOf(su0, ulevels[0]));
        Assert.False(levels.IsSuccOf(z, z));
        Assert.False(levels.IsSuccOf(l2, z));
        Assert.False(levels.IsSuccOf(ulevels[0], ulevels[0]));
#endif
    }

    [Fact]
    public void Alpha_equivalent_and_non_equivalent_shifted_applications_do_not_collide()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        ExprId type = arena.Sort(levels.Literal(1));
        NameId aN = names.FromParts("A");
        NameId bN = names.FromParts("B");
        tc.AddDeclaration(ConstantKind.Axiom, aN, Array.Empty<NameId>(), type, null);
        tc.AddDeclaration(ConstantKind.Axiom, bN, Array.Empty<NameId>(), type, null);
        ExprId a = arena.Const(aN, ReadOnlySpan<LevelId>.Empty);
        ExprId b = arena.Const(bN, ReadOnlySpan<LevelId>.Empty);

        // f : A -> B -> A, g : A -> B -> B
        NameId fN = names.FromParts("f");
        NameId gN = names.FromParts("g");
        tc.AddDeclaration(ConstantKind.Axiom, fN, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("x"), a, arena.Forall(names.FromParts("y"), b, a)), null);
        tc.AddDeclaration(ConstantKind.Axiom, gN, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("x"), a, arena.Forall(names.FromParts("y"), b, b)), null);
        ExprId f = arena.Const(fN, ReadOnlySpan<LevelId>.Empty);
        ExprId g = arena.Const(gN, ReadOnlySpan<LevelId>.Empty);

        // Valid nested shifted application and an ill-typed argument swap that must be rejected.
        ExprId okTerm = arena.Lam(names.FromParts("x"), a,
            arena.Lam(names.FromParts("y"), b,
                arena.App(arena.App(f, arena.BVar(1)),
                    arena.App(arena.App(g, arena.BVar(1)), arena.BVar(0)))));
        ExprId okType = arena.Forall(names.FromParts("x"), a, arena.Forall(names.FromParts("y"), b, a));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("shifted_ok"), Array.Empty<NameId>(), okType, okTerm);

        ExprId badTerm = arena.Lam(names.FromParts("x"), a,
            arena.Lam(names.FromParts("y"), b,
                arena.App(arena.App(f, arena.BVar(0)), arena.BVar(1))));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("shifted_bad"), Array.Empty<NameId>(), okType, badTerm));
    }

    [Fact]
    public void DefEq_reverse_spine_comparison_with_leading_congruent_args_preserves_soundness()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        ExprId type = arena.Sort(levels.Literal(1));
        NameId aN = names.FromParts("A");
        tc.AddDeclaration(ConstantKind.Axiom, aN, Array.Empty<NameId>(), type, null);
        ExprId a = arena.Const(aN, ReadOnlySpan<LevelId>.Empty);
        NameId xN = names.FromParts("x");
        NameId yN = names.FromParts("y");
        tc.AddDeclaration(ConstantKind.Axiom, xN, Array.Empty<NameId>(), a, null);
        tc.AddDeclaration(ConstantKind.Axiom, yN, Array.Empty<NameId>(), a, null);
        ExprId x = arena.Const(xN, ReadOnlySpan<LevelId>.Empty);
        ExprId y = arena.Const(yN, ReadOnlySpan<LevelId>.Empty);

        // id : A -> A := fun v => v; k : A -> A -> A -> A := fun p q r => r
        NameId idN = names.FromParts("idA");
        tc.AddDeclaration(ConstantKind.Definition, idN, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("v"), a, a), arena.Lam(names.FromParts("v"), a, arena.BVar(0)));
        ExprId idA = arena.Const(idN, ReadOnlySpan<LevelId>.Empty);

        NameId kN = names.FromParts("k3");
        tc.AddDeclaration(ConstantKind.Definition, kN, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("p"), a, arena.Forall(names.FromParts("q"), a, arena.Forall(names.FromParts("r"), a, a))),
            arena.Lam(names.FromParts("p"), a, arena.Lam(names.FromParts("q"), a, arena.Lam(names.FromParts("r"), a, arena.BVar(0)))));
        ExprId k3 = arena.Const(kN, ReadOnlySpan<LevelId>.Empty);

        // P : A -> Type; px : P (k3 x (idA x) x)
        NameId pN = names.FromParts("P");
        tc.AddDeclaration(ConstantKind.Axiom, pN, Array.Empty<NameId>(), arena.Forall(names.FromParts("v"), a, type), null);
        ExprId p = arena.Const(pN, ReadOnlySpan<LevelId>.Empty);
        ExprId lhs = arena.App(arena.App(arena.App(k3, x), arena.App(idA, x)), x);
        ExprId rhs = arena.App(arena.App(arena.App(k3, x), x), x);
        ExprId badRhs = arena.App(arena.App(arena.App(k3, x), x), y);
        NameId pxN = names.FromParts("px");
        tc.AddDeclaration(ConstantKind.Axiom, pxN, Array.Empty<NameId>(), arena.App(p, lhs), null);
        ExprId px = arena.Const(pxN, ReadOnlySpan<LevelId>.Empty);

        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("defeq_ok"), Array.Empty<NameId>(), arena.App(p, rhs), px);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("defeq_bad"), Array.Empty<NameId>(), arena.App(p, badRhs), px));
    }
}

public sealed class Round21OptimizationTests_V5(ValueKernelClassGuard guard) : Round21OptimizationTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class Round21OptimizationTests_Ref(ValueKernelClassGuard guard) : Round21OptimizationTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
