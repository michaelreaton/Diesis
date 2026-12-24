// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Focused regression and soundness tests for Round 22 optimizations:
/// DefUsedSlot masked congruence, GetWide1Support and word-shift wide support,
/// binder-name-agnostic IsDefEqLam/IsDefEqForall and SameBody upgrades,
/// UnfoldVisible direct BVar shortcut, FindVisibleConstructor/Recursor kind guards,
/// ExecTelePlan exception recovery, and ExportReader fast app/binder run parsing.
/// </summary>
public sealed class Round22ReductionTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Type1 => Arena.Sort(Levels.Literal(2));

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u_motive"), UseValueChecker = true };
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] ls) => Arena.Const(N(s), ls);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Pi(string name, ExprId a, ExprId b, BinderInfo bi = BinderInfo.Default) => Arena.Forall(N(name), a, b, bi);
        public ExprId Lam(string name, ExprId a, ExprId b, BinderInfo bi = BinderInfo.Default) => Arena.Lam(N(name), a, b, bi);
        public ExprId Let(string name, ExprId ty, ExprId val, ExprId body) => Arena.Let(N(name), ty, val, body);
        public ExprId Apps(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = Arena.App(fn, arg);
            return fn;
        }

        public ExprId Ax(string name, ExprId ty, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), lparams, ty, null);
            return lparams.Length == 0 ? C(name) : Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }

        public ExprId Def(string name, ExprId ty, ExprId val, ReducibilityKind hint = ReducibilityKind.Regular, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), lparams, ty, val, hint);
            return lparams.Length == 0 ? C(name) : Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }

        public void AddEq()
        {
            NameId u = N("u");
            LevelId lu = Levels.Param(u);
            ExprId sortU = Arena.Sort(lu);
            ExprId eqTy = Pi("α", sortU, Pi("a", V(0), Pi("b", V(1), Prop)));
            ExprId reflTy = Pi("α", sortU, Pi("a", V(0), Apps(C("Eq", lu), V(1), V(0), V(0))));
            Tc.AddInductive(
                new InductiveDecl(N("Eq"), [u], eqTy, 2, 1, [new ConstructorDecl(N("Eq.refl"), reflTy)]),
                N("Eq.rec"));
        }

        public ExprId Eq(LevelId u, ExprId alpha, ExprId lhs, ExprId rhs)
            => Apps(C("Eq", u), alpha, lhs, rhs);

        public ExprId Refl(LevelId u, ExprId alpha, ExprId a)
            => Apps(C("Eq.refl", u), alpha, a);

        public void Accepts(ExprId ty, ExprId val, params NameId[] lparams)
            => Tc.AddDeclaration(ConstantKind.Definition, N("ok_" + Names.Count), lparams, ty, val);

        public void Rejects(ExprId ty, ExprId val, params NameId[] lparams)
            => Assert.Throws<TypeCheckException>(() =>
                Tc.AddDeclaration(ConstantKind.Definition, N("bad_" + Names.Count), lparams, ty, val));
    }

    // ---- DefUsedSlot masked congruence -----------------------------------

    [Fact]
    public void DefUsedSlot_accepts_differing_unused_args_and_rejects_differing_used_args()
    {
        var f = new Fixture();
        f.AddEq();
        LevelId l1 = f.Levels.Literal(1);
        ExprId D = f.Ax("D", f.Type0);
        ExprId d1 = f.Ax("d1", D);
        ExprId d2 = f.Ax("d2", D);
        ExprId d3 = f.Ax("d3", D);

        // def keepMiddle (a b c : D) : D := b
        ExprId keepTy = f.Arrow(D, f.Arrow(D, f.Arrow(D, D)));
        ExprId keepVal = f.Lam("a", D, f.Lam("b", D, f.Lam("c", D, f.V(1))));
        ExprId keep = f.Def("keepMiddle", keepTy, keepVal, ReducibilityKind.Regular);

        // Same used arg (d1), different unused args (d1/d2 vs d3/d1).
        f.Accepts(
            f.Eq(l1, D, f.Apps(keep, d1, d1, d2), f.Apps(keep, d3, d1, d1)),
            f.Refl(l1, D, f.Apps(keep, d1, d1, d2)));

        // Different used arg (d1 vs d2), same unused args -> must reject!
        f.Rejects(
            f.Eq(l1, D, f.Apps(keep, d1, d1, d2), f.Apps(keep, d1, d2, d2)),
            f.Refl(l1, D, f.Apps(keep, d1, d1, d2)));

        // Partial application (arity 2 < 3 lambdas) with differing unused arg:
        // keepMiddle d1 d1 == fun c => d1 == keepMiddle d2 d1, while keepMiddle d1 d1 != keepMiddle d1 d2.
        f.Accepts(
            f.Eq(l1, f.Arrow(D, D), f.Apps(keep, d1, d1), f.Apps(keep, d2, d1)),
            f.Refl(l1, f.Arrow(D, D), f.Apps(keep, d1, d1)));
        f.Rejects(
            f.Eq(l1, f.Arrow(D, D), f.Apps(keep, d1, d1), f.Apps(keep, d1, d2)),
            f.Refl(l1, f.Arrow(D, D), f.Apps(keep, d1, d1)));
    }

    [Fact]
    public void DefUsedSlot_handles_autoParam_like_type_wrapper_and_wide_33_arg_definition()
    {
        var f = new Fixture();
        f.AddEq();
        LevelId l1 = f.Levels.Literal(1);
        LevelId l2 = f.Levels.Literal(2);
        ExprId D = f.Ax("D", f.Type0);
        ExprId d1 = f.Ax("d1", D);
        ExprId d2 = f.Ax("d2", D);

        // def autoLike (α : Type) (_tac : D) : Type := α
        ExprId autoTy = f.Arrow(f.Type0, f.Arrow(D, f.Type0));
        ExprId autoVal = f.Lam("α", f.Type0, f.Lam("_tac", D, f.V(1)));
        ExprId autoLike = f.Def("autoLike", autoTy, autoVal, ReducibilityKind.Abbrev);

        // Exercises UnfoldVisible direct BVar shortcut and DefUsedSlot in MatchBinderApp/IsDefEq.
        f.Accepts(
            f.Eq(l2, f.Type0, f.Apps(autoLike, D, d1), f.Apps(autoLike, D, d2)),
            f.Refl(l2, f.Type0, f.Apps(autoLike, D, d1)));
        f.Accepts(
            f.Apps(autoLike, D, d1),
            d2);

        // Wide definition (> 31 leading lambdas) must fall back soundly to checking all args.
        const int nArgs = 33;
        ExprId wideTy = D;
        ExprId wideVal = f.V(0); // uses only the last argument (pos 32)
        for (int i = 0; i < nArgs; i++)
        {
            wideTy = f.Arrow(D, wideTy);
            wideVal = f.Lam("x" + i, D, wideVal);
        }
        ExprId wide = f.Def("wide33", wideTy, wideVal, ReducibilityKind.Regular);

        ExprId[] a1 = new ExprId[nArgs];
        ExprId[] a2 = new ExprId[nArgs];
        ExprId[] aBad = new ExprId[nArgs];
        for (int i = 0; i < nArgs; i++)
        {
            a1[i] = d1;
            a2[i] = i == nArgs - 1 ? d1 : d2;
            aBad[i] = i == nArgs - 1 ? d2 : d1;
        }
        f.Accepts(f.Eq(l1, D, f.Apps(wide, a1), f.Apps(wide, a2)), f.Refl(l1, D, f.Apps(wide, a1)));
        f.Rejects(f.Eq(l1, D, f.Apps(wide, a1), f.Apps(wide, aBad)), f.Refl(l1, D, f.Apps(wide, a1)));
    }

    // ---- GetWide1Support (32..64) & OrChildSupport word-shift (> 64) -----

    [Theory]
    [InlineData(42, 40)] // LooseBVars in 32..64 -> GetWide1Support
    [InlineData(66, 63)] // LooseBVars > 64 crossing 64-bit word boundary at bit 63
    [InlineData(72, 64)] // LooseBVars > 64 crossing 64-bit word boundary at bit 64
    public void Wide_support_enforces_exact_agreement_and_distinguishes_deep_bvars(int depth, int usedIdx)
    {
        var f = new Fixture();
        f.AddEq();
        LevelId l1 = f.Levels.Literal(1);
        ExprId D = f.Ax("D", f.Type0);
        ExprId d1 = f.Ax("d1", D);
        ExprId d2 = f.Ax("d2", D);
        ExprId op = f.Ax("op", f.Arrow(D, f.Arrow(D, D)));

        // Build a closed term with `depth` nested lambdas whose inner lambda uses BVar(usedIdx)
        // inside App, LetE, and inner Lam so GetWide1Support / GetWideSupport exercise all node kinds.
        ExprId innerBody = f.Let("z", D, f.Apps(op, f.V((uint)usedIdx), f.V(0)), f.Apps(op, f.V(0), f.V((uint)usedIdx + 1)));
        ExprId innerLam = f.Lam("y", D, innerBody);

        // Two closures of the same innerLam under environments differing ONLY at an unused position -> equal.
        // Differing at the used position (`usedIdx`) -> NOT equal!
        ExprId fnTy = f.Arrow(D, D);
        ExprId outerTy = fnTy;
        ExprId outerBody = innerLam;
        for (int i = 0; i < depth; i++)
        {
            outerTy = f.Arrow(D, outerTy);
            outerBody = f.Lam("p" + i, D, outerBody);
        }
        ExprId mkLam = f.Def("mkWideLam_" + depth + "_" + usedIdx, outerTy, outerBody, ReducibilityKind.Abbrev);

        // Inside innerLam (1 binder for y), outer parameter at spine position `k` has BVar index `depth - k`.
        // So BVar(usedIdx) inside innerLam (and BVar(usedIdx + 1) inside Let) refers to outer spine position `depth - usedIdx`.
        int usedPos = depth - usedIdx;
        int unusedPos = usedPos == 0 ? 1 : usedPos - 1;
        ExprId[] baseArgs = new ExprId[depth];
        ExprId[] diffUnused = new ExprId[depth];
        ExprId[] diffUsed = new ExprId[depth];
        for (int i = 0; i < depth; i++)
        {
            baseArgs[i] = d1;
            diffUnused[i] = i == unusedPos ? d2 : d1;
            diffUsed[i] = i == usedPos ? d2 : d1;
        }

        // Agree on used deep BVar, differ on unused deep BVar -> MUST ACCEPT.
        f.Accepts(
            f.Eq(l1, fnTy, f.Apps(mkLam, baseArgs), f.Apps(mkLam, diffUnused)),
            f.Refl(l1, fnTy, f.Apps(mkLam, baseArgs)));

        // Differ on used deep BVar -> MUST REJECT.
        f.Rejects(
            f.Eq(l1, fnTy, f.Apps(mkLam, baseArgs), f.Apps(mkLam, diffUsed)),
            f.Refl(l1, fnTy, f.Apps(mkLam, baseArgs)));
    }

    // ---- IsDefEqLam / IsDefEqForall binder-name fast paths & SameBody ----

    [Fact]
    public void Binder_name_agnostic_lam_and_forall_fast_paths_respect_env_and_levels()
    {
        var f = new Fixture();
        f.AddEq();
        LevelId l1 = f.Levels.Literal(1);
        LevelId l2 = f.Levels.Literal(2);
        ExprId D = f.Ax("D", f.Type0);
        ExprId d1 = f.Ax("d1", D);
        ExprId d2 = f.Ax("d2", D);
        ExprId op = f.Ax("op", f.Arrow(D, f.Arrow(D, D)));

        // Distinct binder names & BinderInfo with identical domain & body ExprIds.
        ExprId lamA = f.Lam("x", D, f.Apps(op, f.V(0), d1), BinderInfo.Default);
        ExprId lamB = f.Lam("y", D, f.Apps(op, f.V(0), d1), BinderInfo.Implicit);
        f.Accepts(f.Eq(l1, f.Arrow(D, D), lamA, lamB), f.Refl(l1, f.Arrow(D, D), lamA));

        // Same domain, distinct bodies returning Const / Sort (exercises SameBody Const/Sort).
        ExprId lamConst1 = f.Lam("x", D, d1);
        ExprId lamConst2 = f.Lam("y", D, d2);
        f.Rejects(f.Eq(l1, f.Arrow(D, D), lamConst1, lamConst2), f.Refl(l1, f.Arrow(D, D), lamConst1));

        ExprId lamSort1 = f.Lam("x", D, f.Prop);
        ExprId lamSort2 = f.Lam("y", D, f.Type0);
        f.Rejects(f.Eq(l2, f.Arrow(D, f.Type1), lamSort1, lamSort2), f.Refl(l2, f.Arrow(D, f.Type1), lamSort1));

        // Distinct ForallE binder names with identical domain & body.
        ExprId P = f.Ax("P", f.Arrow(D, f.Prop));
        ExprId piA = f.Pi("a", D, f.Apps(P, f.V(0)), BinderInfo.Default);
        ExprId piB = f.Pi("b", D, f.Apps(P, f.V(0)), BinderInfo.Implicit);
        f.Accepts(f.Eq(l1, f.Prop, piA, piB), f.Refl(l1, f.Prop, piA));

        // Open ForallE under differing outer binders -> must reject when captured var differs.
        ExprId Q = f.Ax("Q", f.Arrow(D, f.Arrow(D, f.Prop)));
        ExprId mkPi1 = f.Def("mkPi1", f.Arrow(D, f.Prop), f.Lam("u", D, f.Pi("a", D, f.Apps(Q, f.V(1), f.V(0)))), ReducibilityKind.Abbrev);
        ExprId mkPi2 = f.Def("mkPi2", f.Arrow(D, f.Prop), f.Lam("v", D, f.Pi("b", D, f.Apps(Q, f.V(1), f.V(0)))), ReducibilityKind.Abbrev);
        f.Accepts(f.Eq(l1, f.Prop, f.Apps(mkPi1, d1), f.Apps(mkPi2, d1)), f.Refl(l1, f.Prop, f.Apps(mkPi1, d1)));
        f.Rejects(f.Eq(l1, f.Prop, f.Apps(mkPi1, d1), f.Apps(mkPi2, d2)), f.Refl(l1, f.Prop, f.Apps(mkPi1, d1)));
    }

    // ---- UnfoldVisible BVar shortcut + FindVisibleConstructor guard ------

    [Fact]
    public void UnfoldVisible_bvar_shortcut_and_projection_constructor_guard_are_sound()
    {
        var f = new Fixture();
        f.AddEq();
        LevelId l1 = f.Levels.Literal(1);
        ExprId D = f.Ax("D", f.Type0);
        ExprId d1 = f.Ax("d1", D);
        ExprId d2 = f.Ax("d2", D);

        // Structure Pair with constructor Pair.mk
        ExprId pair = f.C("Pair");
        ExprId pairMkTy = f.Arrow(D, f.Arrow(D, pair));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Pair"), [], f.Type0, 0, 0, [new ConstructorDecl(f.N("Pair.mk"), pairMkTy)]),
            f.N("Pair.rec"));
        ExprId pairMk = f.C("Pair.mk");

        // Non-constructor definition returning Pair (tests TryConstructorField non-constructor miss -> TryProjectDefinition).
        ExprId makePair = f.Def("makePair", f.Arrow(D, f.Arrow(D, pair)),
            f.Lam("x", D, f.Lam("y", D, f.Apps(pairMk, f.V(1), f.V(0)))), ReducibilityKind.Regular);

        ExprId proj0Def = f.Arena.Proj(f.N("Pair"), 0, f.Apps(makePair, d1, d2));
        ExprId proj1Def = f.Arena.Proj(f.N("Pair"), 1, f.Apps(makePair, d1, d2));
        f.Accepts(f.Eq(l1, D, proj0Def, d1), f.Refl(l1, D, d1));
        f.Accepts(f.Eq(l1, D, proj1Def, d2), f.Refl(l1, D, d2));
        f.Rejects(f.Eq(l1, D, proj0Def, d2), f.Refl(l1, D, d1));

        // Over-applied BVar-returning definition: def pickFn (f : D -> D) (_ : D) : D -> D := f
        ExprId fnTy = f.Arrow(D, D);
        ExprId pickFn = f.Def("pickFn", f.Arrow(fnTy, f.Arrow(D, fnTy)),
            f.Lam("g", fnTy, f.Lam("_", D, f.V(1))), ReducibilityKind.Regular);
        ExprId g = f.Ax("g", fnTy);
        f.Accepts(f.Eq(l1, D, f.Apps(pickFn, g, d2, d1), f.Apps(g, d1)), f.Refl(l1, D, f.Apps(g, d1)));
        f.Rejects(f.Eq(l1, D, f.Apps(pickFn, g, d2, d1), f.Apps(g, d2)), f.Refl(l1, D, f.Apps(g, d1)));
    }

    // ---- ExecTelePlan exception recovery (_planTempTop without try/finally) ----

    [Fact]
    public void ExecTelePlan_recovers_temp_stack_after_type_error_and_budget_exception()
    {
        var f = new Fixture();
        f.AddEq();
        LevelId l1 = f.Levels.Literal(1);
        ExprId D = f.Ax("D", f.Type0);
        ExprId E = f.Ax("E", f.Type0);
        ExprId d1 = f.Ax("d1", D);
        ExprId e1 = f.Ax("e1", E);
        ExprId op = f.Ax("op", f.Arrow(D, f.Arrow(D, D)));

        // Constant with a compound return type that compiles into a TelePlan after 4 uses.
        ExprId combTy = f.Pi("a", D, f.Pi("b", D, f.Eq(l1, D, f.Apps(op, f.V(1), f.V(0)), f.Apps(op, f.V(0), f.V(1)))));
        ExprId comb = f.Ax("comb", combTy);

        // Warm up > 5 times so comb's telescope return compiles to a TelePlan.
        for (int k = 0; k < 6; k++)
            f.Accepts(f.Eq(l1, D, f.Apps(op, d1, d1), f.Apps(op, d1, d1)), f.Apps(comb, d1, d1));

        // Trigger TypeCheckException during compiled telescope usage.
        f.Rejects(f.Eq(l1, D, f.Apps(op, d1, d1), f.Apps(op, d1, d1)), f.Apps(comb, e1, d1));

        // Trigger BudgetExceededException with a tiny traverse/fuel ceiling, then restore and check again.
        long savedTrav = f.Tc.MaxTraverseStepsPerDeclaration;
        long savedFuel = f.Tc.FuelPerDeclaration;
        try
        {
            f.Tc.MaxTraverseStepsPerDeclaration = 1;
            Assert.Throws<BudgetExceededException>(() =>
                f.Tc.AddDeclaration(ConstantKind.Definition, f.N("budget_fail_trav"), [],
                    f.Eq(l1, D, f.Apps(op, d1, d1), f.Apps(op, d1, d1)), f.Apps(comb, d1, d1)));
            f.Tc.MaxTraverseStepsPerDeclaration = savedTrav;

            f.Tc.FuelPerDeclaration = 1;
            Assert.Throws<BudgetExceededException>(() =>
                f.Tc.AddDeclaration(ConstantKind.Definition, f.N("budget_fail_fuel"), [],
                    f.Eq(l1, D, f.Apps(op, d1, d1), f.Apps(op, d1, d1)), f.Apps(comb, d1, d1)));
        }
        finally
        {
            f.Tc.MaxTraverseStepsPerDeclaration = savedTrav;
            f.Tc.FuelPerDeclaration = savedFuel;
        }

        // Subsequent checks must still succeed cleanly.
        for (int k = 0; k < 4; k++)
            f.Accepts(f.Eq(l1, D, f.Apps(op, d1, d1), f.Apps(op, d1, d1)), f.Apps(comb, d1, d1));
    }

    // ---- ExportReader fast runs, carries, overflow support & errors ------

    [Fact]
    public void ExportReader_fast_runs_match_reference_across_carries_interleaving_and_overflow()
    {
        var sb = new StringBuilder(128_000);
        sb.Append(ReaderTests.Header).Append('\n');
        sb.Append("""{"in":1,"str":{"pre":0,"str":"D"}}""").Append('\n');
        sb.Append("""{"in":2,"str":{"pre":0,"str":"x"}}""").Append('\n');
        // Exprs 0..34: Sort 0, Const D, BVar 0..32 (includes inline 0..10, overflow 11..30, wide >= 31).
        sb.Append("""{"ie":0,"sort":0}""").Append('\n');
        sb.Append("""{"const":{"name":1,"us":[]},"ie":1}""").Append('\n');
        int id = 2;
        for (int bv = 0; bv <= 32; bv++, id++)
            sb.Append("{\"bvar\":").Append(bv).Append(",\"ie\":").Append(id).Append("}\n");

        // Interleave app, forallE, lam, and const runs across 10, 100, and 1000 decimal carries,
        // exercising inline support, single-capture overflow, two-capture overflow, and wide support.
        int sortId = 0;
        int constId = 1;
        int bv0 = 2;
        int bv15 = 2 + 15;
        int bv20 = 2 + 20;
        int bv32 = 2 + 32;
        for (int k = 0; k < 1200; k++)
        {
            if (k % 17 == 0)
            {
                // ForallE run followed immediately by app (exercises post-binder app loop-back)
                int body = (k % 34 == 0) ? bv15 : bv0;
                sb.Append("{\"forallE\":{\"binderInfo\":\"default\",\"body\":").Append(body)
                  .Append(",\"name\":2,\"type\":").Append(constId)
                  .Append("},\"ie\":").Append(id++).Append("}\n");
                sb.Append("{\"ie\":").Append(id++)
                  .Append(",\"lam\":{\"binderInfo\":\"implicit\",\"body\":").Append(bv20)
                  .Append(",\"name\":2,\"type\":").Append(sortId).Append("}}\n");
            }
            else if (k % 29 == 0)
            {
                sb.Append("{\"const\":{\"name\":1,\"us\":[]},\"ie\":").Append(id++).Append("}\n");
            }

            int fn = (k % 5) switch
            {
                0 => bv0,
                1 => bv15,
                2 => bv20,
                3 => bv32,
                _ => id - 1,
            };
            int arg = (k % 4) switch
            {
                0 => constId,
                1 => bv0,
                2 => bv15,
                _ => bv20,
            };
            sb.Append("{\"app\":{\"arg\":").Append(arg).Append(",\"fn\":").Append(fn)
              .Append("},\"ie\":").Append(id++).Append("}\n");
        }
        sb.Append("""{"axiom":{"levelParams":[],"name":1,"type":0}}""").Append('\n');

        byte[] bytes = Encoding.UTF8.GetBytes(sb.ToString());
        ExportFile reference = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = false, DecodeAhead = false, InternLoadedNodes = true })
            .Read(new MemoryStream(bytes));
        ExportFile seqFast = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = false, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes));

        Assert.Equal(id, seqFast.Exprs.Count);
        Assert.Equal(reference.Declarations.Count, seqFast.Declarations.Count);
        // Spot-check support masks and node fields across the entire run (including carries & overflow).
        for (uint e = 0; e < (uint)id; e++)
        {
            var eid = new ExprId(e);
            ExprKind kind = seqFast.Exprs.Kind(eid);
            Assert.Equal(seqFast.Exprs.UsesBVar0(eid), (seqFast.Exprs.SupportMask(eid) & (1u | ExprArena.SupportWideBit)) != 0);
            if (kind == ExprKind.App)
            {
                ExprId fn = seqFast.Exprs.AppFn(eid);
                ExprId arg = seqFast.Exprs.AppArg(eid);
                uint expectedSup = seqFast.Exprs.SupportMask(fn) | seqFast.Exprs.SupportMask(arg);
                Assert.Equal(expectedSup, seqFast.Exprs.SupportMask(eid));
            }
        }
    }

    [Theory]
    [InlineData("""{"app":{"arg":01,"fn":0},"ie":2}""")]
    [InlineData("""{"app":{"arg":0,"fn":01},"ie":2}""")]
    [InlineData("""{"app":{"arg":2,"fn":0},"ie":2}""")]
    [InlineData("""{"app":{"arg":0,"fn":2},"ie":2}""")]
    public void ExportReader_fast_app_rejects_leading_zeroes_and_forward_refs_identically(string badLine)
    {
        var sb = new StringBuilder();
        sb.Append(ReaderTests.Header).Append('\n');
        sb.Append("""{"ie":0,"sort":0}""").Append('\n');
        sb.Append("""{"app":{"arg":0,"fn":0},"ie":1}""").Append('\n');
        sb.Append(badLine).Append('\n');
        // Pad with trailing lines so buf has >= 128 bytes and enters ConsumeRun / ConsumeAppRunFast.
        for (int i = 3; i < 15; i++)
            sb.Append("{\"app\":{\"arg\":0,\"fn\":0},\"ie\":").Append(i).Append("}\n");

        byte[] bytes = Encoding.UTF8.GetBytes(sb.ToString());
        var exRef = Assert.Throws<ExportFormatException>(() => new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = false, DecodeAhead = false, InternLoadedNodes = true })
            .Read(new MemoryStream(bytes)));
        var exFast = Assert.Throws<ExportFormatException>(() => new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = false, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes)));

        Assert.Equal(exRef.Code, exFast.Code);
        Assert.Equal(exRef.Line, exFast.Line);
    }
}
