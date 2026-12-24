// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Targeted regression tests covering Round 22 optimizations:
/// - CallLink keyed by (NameId, srcListId, parameters) with visibility & universe checks
/// - Definition/Axiom head congruence in MatchBinderApp / MatchPat + delta fallback
/// - O(1) epoch-stamped CompilePlanNode DAG deduplication & >128-temp fallback
/// - 3-parameter universe list identity & inline lookup in SubstituteList + SameBody
/// - ExportReader fused ConsumeRun/ConsumeAppRunFast/ConsumeBinderRunFast digit carries & malformed guard
/// - DemandNode/ReuseRenamedApplication 2nd-arg alpha-invariant signature & SameApplication guard
/// - ValueStore _valSlots 3-bit epoch tagging across >7 session resets (full wraparound)
/// - MatchBinderApp single-universe-parameter head fast path & universe mismatch rejection
/// - ExprArena.PackSupportBlock empty and sparse overflow blocks
/// </summary>
public abstract class Round22ConversionTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    [Fact]
    public void CallLink_by_name_and_level_list_reuses_across_distinct_exprs_and_checks_universes()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        NameId uName = names.FromParts("u");
        NameId vName = names.FromParts("v");
        LevelId u = levels.Param(uName);
        LevelId v = levels.Param(vName);
        ExprId sortU = arena.Sort(u);

        NameId idPoly = names.FromParts("idPoly");
        ExprId idType = arena.Forall(names.FromParts("A"), sortU,
            arena.Forall(names.FromParts("x"), arena.BVar(0), arena.BVar(1)));
        tc.AddDeclaration(ConstantKind.Axiom, idPoly, [uName], idType, null);

        NameId tyA = names.FromParts("A");
        NameId valX = names.FromParts("x");
        tc.AddDeclaration(ConstantKind.Axiom, tyA, [], arena.Sort(levels.Literal(1)), null);
        ExprId a = arena.Const(tyA, []);
        tc.AddDeclaration(ConstantKind.Axiom, valX, [], a, null);
        ExprId x = arena.Const(valX, []);

        // Multiple distinct declarations calling idPoly.{1} and idPoly.{u}
        LevelId l1 = levels.Literal(1);
        ExprId c1 = arena.Const(idPoly, [l1]);
        ExprId call1 = arena.App(arena.App(c1, a), x);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("use1"), [], a, call1);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("use2"), [], a, call1);

        // Polymorphic use with declared parameter u
        ExprId cu = arena.Const(idPoly, [u]);
        ExprId lamU = arena.Lam(names.FromParts("T"), sortU,
            arena.Lam(names.FromParts("t"), arena.BVar(0),
                arena.App(arena.App(cu, arena.BVar(1)), arena.BVar(0))));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("useU"), [uName], idType, lamU);

        // Same Const expr referencing u must be rejected when only v is declared
        ExprId lamBadU = arena.Lam(names.FromParts("T"), arena.Sort(v),
            arena.Lam(names.FromParts("t"), arena.BVar(0),
                arena.App(arena.App(cu, arena.BVar(1)), arena.BVar(0))));
        ExprId piV = arena.Forall(names.FromParts("T"), arena.Sort(v),
            arena.Forall(names.FromParts("t"), arena.BVar(0), arena.BVar(1)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("badU"), [vName], piV, lamBadU));

        // Wrong universe arity must still be rejected
        ExprId cWrongArity = arena.Const(idPoly, [l1, l1]);
        ExprId badArity = arena.App(arena.App(cWrongArity, a), x);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("badArity"), [], a, badArity));
    }

    [Fact]
    public void Definition_head_binder_congruence_accepts_defeq_args_falls_back_to_delta_and_rejects_mismatch()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        ExprId type1 = arena.Sort(levels.Literal(1));
        ExprId prop = arena.Sort(LevelArena.Zero);
        NameId tyA = names.FromParts("A");
        tc.AddDeclaration(ConstantKind.Axiom, tyA, [], type1, null);
        ExprId a = arena.Const(tyA, []);

        NameId xN = names.FromParts("x");
        NameId yN = names.FromParts("y");
        tc.AddDeclaration(ConstantKind.Axiom, xN, [], a, null);
        tc.AddDeclaration(ConstantKind.Axiom, yN, [], a, null);
        ExprId x = arena.Const(xN, []);
        ExprId y = arena.Const(yN, []);

        // idA : A -> A := fun z => z
        NameId idN = names.FromParts("idA");
        tc.AddDeclaration(ConstantKind.Definition, idN, [],
            arena.Forall(names.FromParts("z"), a, a),
            arena.Lam(names.FromParts("z"), a, arena.BVar(0)));
        ExprId idA = arena.Const(idN, []);

        // R : A -> A -> Prop (axiom)
        NameId rN = names.FromParts("R");
        tc.AddDeclaration(ConstantKind.Axiom, rN, [],
            arena.Forall(names.FromParts("p"), a, arena.Forall(names.FromParts("q"), a, prop)), null);
        ExprId r = arena.Const(rN, []);

        // RelDef : A -> A -> Prop := fun p q => R p q  (reducible Definition head)
        NameId relDefN = names.FromParts("RelDef");
        tc.AddDeclaration(ConstantKind.Definition, relDefN, [],
            arena.Forall(names.FromParts("p"), a, arena.Forall(names.FromParts("q"), a, prop)),
            arena.Lam(names.FromParts("p"), a, arena.Lam(names.FromParts("q"), a,
                arena.App(arena.App(r, arena.BVar(1)), arena.BVar(0)))));
        ExprId relDef = arena.Const(relDefN, []);

        // ConstRel : A -> A -> Prop := fun p q => R x x  (ignores arguments: congruence fails, delta succeeds!)
        NameId constRelN = names.FromParts("ConstRel");
        tc.AddDeclaration(ConstantKind.Definition, constRelN, [],
            arena.Forall(names.FromParts("p"), a, arena.Forall(names.FromParts("q"), a, prop)),
            arena.Lam(names.FromParts("p"), a, arena.Lam(names.FromParts("q"), a,
                arena.App(arena.App(r, x), x))));
        ExprId constRel = arena.Const(constRelN, []);

        // Consumer expecting RelDef p q
        NameId useRelN = names.FromParts("useRel");
        tc.AddDeclaration(ConstantKind.Axiom, useRelN, [],
            arena.Forall(names.FromParts("p"), a,
                arena.Forall(names.FromParts("q"), a,
                    arena.Forall(names.FromParts("h"),
                        arena.App(arena.App(relDef, arena.BVar(1)), arena.BVar(0)), prop))), null);
        ExprId useRel = arena.Const(useRelN, []);

        // Consumer expecting ConstRel p q
        NameId useConstRelN = names.FromParts("useConstRel");
        tc.AddDeclaration(ConstantKind.Axiom, useConstRelN, [],
            arena.Forall(names.FromParts("p"), a,
                arena.Forall(names.FromParts("q"), a,
                    arena.Forall(names.FromParts("h"),
                        arena.App(arena.App(constRel, arena.BVar(1)), arena.BVar(0)), prop))), null);
        ExprId useConstRel = arena.Const(useConstRelN, []);

        // Proof of RelDef (idA x) y passed where RelDef x y is expected -> defeq congruence succeeds
        NameId h1N = names.FromParts("h1");
        tc.AddDeclaration(ConstantKind.Axiom, h1N, [], arena.App(arena.App(relDef, arena.App(idA, x)), y), null);
        ExprId h1 = arena.Const(h1N, []);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("ok_congr"), [], prop,
            arena.App(arena.App(arena.App(useRel, x), y), h1));

        // Proof of ConstRel x x passed where ConstRel x y is expected -> congruence fails, delta fallback succeeds!
        NameId h2N = names.FromParts("h2");
        tc.AddDeclaration(ConstantKind.Axiom, h2N, [], arena.App(arena.App(constRel, x), x), null);
        ExprId h2 = arena.Const(h2N, []);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("ok_delta_fallback"), [], prop,
            arena.App(arena.App(arena.App(useConstRel, x), y), h2));

        // Proof of RelDef y y passed where RelDef x y is expected -> must be rejected
        NameId hBadN = names.FromParts("hBad");
        tc.AddDeclaration(ConstantKind.Axiom, hBadN, [], arena.App(arena.App(relDef, y), y), null);
        ExprId hBad = arena.Const(hBadN, []);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("bad_congr"), [], prop,
                arena.App(arena.App(arena.App(useRel, x), y), hBad)));
    }

    [Fact]
    public void Dag_heavy_telescope_plan_and_three_param_level_substitution_check_cleanly()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        NameId uN = names.FromParts("u");
        NameId vN = names.FromParts("v");
        NameId wN = names.FromParts("w");
        LevelId u = levels.Param(uN);
        LevelId v = levels.Param(vN);
        LevelId w = levels.Param(wN);

        // 3-param polymorphic type constructor Tri.{u,v,w} : Sort u -> Sort v -> Sort w -> Sort (max u v)
        NameId triN = names.FromParts("Tri");
        ExprId triTy = arena.Forall(names.FromParts("A"), arena.Sort(u),
            arena.Forall(names.FromParts("B"), arena.Sort(v),
                arena.Forall(names.FromParts("C"), arena.Sort(w),
                    arena.Sort(levels.Max(u, v)))));
        tc.AddDeclaration(ConstantKind.Axiom, triN, [uN, vN, wN], triTy, null);

        // Pair : Sort u -> Sort u -> Sort u
        NameId pairN = names.FromParts("Pair");
        tc.AddDeclaration(ConstantKind.Axiom, pairN, [uN],
            arena.Forall(names.FromParts("A"), arena.Sort(u),
                arena.Forall(names.FromParts("B"), arena.Sort(u), arena.Sort(u))), null);

        // DAG-heavy return type reusing shared subexpressions (triggers CompilePlanNode hash dedup)
        ExprId p = arena.Const(pairN, [u]);
        ExprId s0 = arena.BVar(0);
        ExprId s1 = arena.App(arena.App(p, s0), s0);
        ExprId s2 = arena.App(arena.App(p, s1), s1);
        ExprId s3 = arena.App(arena.App(p, s2), s2);
        ExprId s4 = arena.App(arena.App(p, s3), s3);
        ExprId triApp = arena.App(arena.App(arena.App(arena.Const(triN, [u, v, w]), s4), arena.BVar(1)), arena.BVar(2));
        NameId mkDagN = names.FromParts("mkDag");
        ExprId mkDagTy = arena.Forall(names.FromParts("C"), arena.Sort(w),
            arena.Forall(names.FromParts("B"), arena.Sort(v),
                arena.Forall(names.FromParts("A"), arena.Sort(u), triApp)));
        tc.AddDeclaration(ConstantKind.Axiom, mkDagN, [uN, vN, wN], mkDagTy, null);

        // Call 6 times with identity [u,v,w] and permuted [w,u,v] to trigger TelePlan compilation and SubstituteList fast paths.
        ExprId lamId = arena.Lam(names.FromParts("C"), arena.Sort(w),
            arena.Lam(names.FromParts("B"), arena.Sort(v),
                arena.Lam(names.FromParts("A"), arena.Sort(u),
                    arena.App(arena.App(arena.App(arena.Const(mkDagN, [u, v, w]), arena.BVar(2)), arena.BVar(1)), arena.BVar(0)))));
        for (int rep = 0; rep < 6; rep++)
        {
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts($"dag_id_{rep}"), [uN, vN, wN], mkDagTy, lamId);
        }

        // Permuted universe instantiation [w, u, v]
        ExprId s0p = arena.BVar(0);
        ExprId pp = arena.Const(pairN, [w]);
        ExprId s1p = arena.App(arena.App(pp, s0p), s0p);
        ExprId s2p = arena.App(arena.App(pp, s1p), s1p);
        ExprId s3p = arena.App(arena.App(pp, s2p), s2p);
        ExprId s4p = arena.App(arena.App(pp, s3p), s3p);
        ExprId permRet = arena.App(arena.App(arena.App(arena.Const(triN, [w, u, v]), s4p), arena.BVar(1)), arena.BVar(2));
        ExprId permTy = arena.Forall(names.FromParts("C"), arena.Sort(v),
            arena.Forall(names.FromParts("B"), arena.Sort(u),
                arena.Forall(names.FromParts("A"), arena.Sort(w), permRet)));
        ExprId permLam = arena.Lam(names.FromParts("C"), arena.Sort(v),
            arena.Lam(names.FromParts("B"), arena.Sort(u),
                arena.Lam(names.FromParts("A"), arena.Sort(w),
                    arena.App(arena.App(arena.App(arena.Const(mkDagN, [w, u, v]), arena.BVar(2)), arena.BVar(1)), arena.BVar(0)))));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("dag_perm"), [uN, vN, wN], permTy, permLam);
        Assert.True(env.Contains(names.FromParts("dag_perm")));
    }

    [Fact]
    public void ReuseRenamedApplication_distinguishes_second_argument_and_value_store_survives_epoch_wraparound()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        // Low SessionValueBudget forces >10 session resets to exercise full 3-bit _valSlots epoch wraparound.
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker, ValueSessionBudget = 64 };

        ExprId type1 = arena.Sort(levels.Literal(1));
        NameId tyA = names.FromParts("A");
        NameId tyB = names.FromParts("B");
        tc.AddDeclaration(ConstantKind.Axiom, tyA, [], type1, null);
        tc.AddDeclaration(ConstantKind.Axiom, tyB, [], type1, null);
        ExprId a = arena.Const(tyA, []);
        ExprId b = arena.Const(tyB, []);

        NameId kN = names.FromParts("k");
        tc.AddDeclaration(ConstantKind.Axiom, kN, [],
            arena.Forall(names.FromParts("x"), a,
                arena.Forall(names.FromParts("y"), a,
                    arena.Forall(names.FromParts("z"), b, a))), null);
        ExprId k = arena.Const(kN, []);

        NameId fN = names.FromParts("f");
        tc.AddDeclaration(ConstantKind.Axiom, fN, [],
            arena.Forall(names.FromParts("x"), a, a), null);
        ExprId f = arena.Const(fN, []);

        // Many declarations force >10 ValueStore resets (wrapping 3-bit epoch 1..7 -> clear -> 1..)
        for (int i = 0; i < 20; i++)
        {
            ExprId body = arena.App(f, arena.App(arena.App(arena.App(k, arena.BVar(1)), arena.App(f, arena.BVar(1))), arena.BVar(0)));
            ExprId lam = arena.Lam(names.FromParts("x"), a, arena.Lam(names.FromParts("z"), b, body));
            ExprId pi = arena.Forall(names.FromParts("x"), a, arena.Forall(names.FromParts("z"), b, a));
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts($"wrap_{i}"), [], pi, lam);
        }

        // Same head & 1st arg (BVar 1), differing 2nd arg (BVar 0 of type B instead of A): must reject!
        ExprId badLam = arena.Lam(names.FromParts("x"), a, arena.Lam(names.FromParts("z"), b,
            arena.App(arena.App(arena.App(k, arena.BVar(1)), arena.BVar(0)), arena.BVar(0))));
        ExprId piTy = arena.Forall(names.FromParts("x"), a, arena.Forall(names.FromParts("z"), b, a));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("bad_second_arg"), [], piTy, badLam));
    }

    [Fact]
    public void ExportReader_interleaved_app_and_binder_runs_handle_1000_carry_and_malformed_lines()
    {
        // Build >1050 interleaved app, forallE, and lam records crossing 10, 100, and 1000 digit carries.
        var sb = new StringBuilder();
        sb.AppendLine(ReaderTests.Header);
        sb.AppendLine("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}");
        sb.AppendLine("{\"ie\":0,\"sort\":0}");
        sb.AppendLine("{\"ie\":1,\"bvar\":0}");
        sb.AppendLine("{\"ie\":2,\"bvar\":15}");
        int nextId = 3;
        for (int i = 0; i < 1050; i++)
        {
            if ((i % 7) == 0)
            {
                sb.Append("{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":1,\"type\":0},\"ie\":")
                  .Append(nextId++).Append("}\n");
            }
            else if ((i % 7) == 1)
            {
                sb.Append("{\"ie\":").Append(nextId++)
                  .Append(",\"lam\":{\"binderInfo\":\"implicit\",\"body\":1,\"name\":1,\"type\":0}}\n");
            }
            else if ((i % 101) == 50)
            {
                // Exercise inline-support overflow inside ConsumeAppRunFast.
                sb.Append("{\"app\":{\"arg\":2,\"fn\":").Append(nextId - 1).Append("},\"ie\":")
                  .Append(nextId++).Append("}\n");
            }
            else
            {
                sb.Append("{\"app\":{\"arg\":0,\"fn\":").Append(nextId - 1).Append("},\"ie\":")
                  .Append(nextId++).Append("}\n");
            }
        }

        byte[] data = Encoding.UTF8.GetBytes(sb.ToString());
        var fastOpts = new ExportReaderOptions
        {
            ReadPlainRecords = true,
            DecodeAhead = false,
            InternLoadedNodes = false,
            ReadChunkBytes = 4096,
        };
        ExportFile file = new ExportReader(fastOpts).Read(new MemoryStream(data));
        Assert.Equal(nextId, file.Exprs.Count);

        // Non-canonical / malformed app and binder lines must not infinite-loop and must fail cleanly.
        string badApp = ReaderTests.Header + "\n"
            + "{\"ie\":0,\"sort\":0}\n"
            + "{\"app\":{\"arg\":0,\"fn\":999999},\"ie\":1}\n"
            + new string(' ', 150) + "\n";
        var badReader = new ExportReader(fastOpts);
        Assert.Throws<ExportFormatException>(() => badReader.Read(new MemoryStream(Encoding.UTF8.GetBytes(badApp))));
    }

    [Fact]
    public void MatchBinderApp_single_param_polymorphic_head_checks_universe_match_and_mismatch()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        NameId uN = names.FromParts("u");
        NameId vN = names.FromParts("v");
        LevelId u = levels.Param(uN);
        LevelId v = levels.Param(vN);
        ExprId prop = arena.Sort(LevelArena.Zero);

        // Box.{u} : Sort u -> Prop
        NameId boxN = names.FromParts("Box");
        tc.AddDeclaration(ConstantKind.Axiom, boxN, [uN],
            arena.Forall(names.FromParts("A"), arena.Sort(u), prop), null);

        // useBox.{u} : (A : Sort u) -> Box.{u} A -> Prop
        NameId useBoxN = names.FromParts("useBox");
        tc.AddDeclaration(ConstantKind.Axiom, useBoxN, [uN],
            arena.Forall(names.FromParts("A"), arena.Sort(u),
                arena.Forall(names.FromParts("h"), arena.App(arena.Const(boxN, [u]), arena.BVar(0)), prop)), null);

        // Valid use with matching universe parameter
        ExprId okTy = arena.Forall(names.FromParts("A"), arena.Sort(u),
            arena.Forall(names.FromParts("h"), arena.App(arena.Const(boxN, [u]), arena.BVar(0)), prop));
        ExprId okLam = arena.Lam(names.FromParts("A"), arena.Sort(u),
            arena.Lam(names.FromParts("h"), arena.App(arena.Const(boxN, [u]), arena.BVar(0)),
                arena.App(arena.App(arena.Const(useBoxN, [u]), arena.BVar(1)), arena.BVar(0))));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("ok_box"), [uN], okTy, okLam);

        // Mismatched universe parameter v vs u in Box.{v} A passed to useBox.{u} A -> must reject!
        ExprId badTy = arena.Forall(names.FromParts("A"), arena.Sort(u),
            arena.Forall(names.FromParts("h"), arena.App(arena.Const(boxN, [v]), arena.BVar(0)), prop));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("bad_box"), [uN, vN], badTy,
                arena.Lam(names.FromParts("A"), arena.Sort(u),
                    arena.Lam(names.FromParts("h"), arena.App(arena.Const(boxN, [v]), arena.BVar(0)),
                        arena.App(arena.App(arena.Const(useBoxN, [u]), arena.BVar(1)), arena.BVar(0))))));
    }

    [Fact]
    public void PackSupportBlock_empty_sparse_and_dense_blocks_preserve_exact_support_masks()
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels, blockShift: 8); // 256 nodes per block (8 AVX2 groups of 32)
        ExprId b0 = arena.BVar(0);
        ExprId b13 = arena.BVar(13);
        ExprId b15 = arena.BVar(15);
        ExprId b19 = arena.BVar(19);
        ExprId b25 = arena.BVar(25);
        ExprId s0 = arena.Sort(LevelArena.Zero);

        // Block 0: sparse overflow entries (only a few nodes with LooseBVars > 12)
        var sparseNodes = new (ExprId Id, uint Mask)[8];
        for (int i = 0; i < 8; i++)
        {
            ExprId lhs = (i & 1) == 0 ? b13 : b15;
            ExprId rhs = (i & 2) == 0 ? b19 : b25;
            ExprId combined = arena.App(arena.App(lhs, rhs), (i & 4) == 0 ? b0 : s0);
            uint expected = ((i & 1) == 0 ? (1u << 13) : (1u << 15))
                | ((i & 2) == 0 ? (1u << 19) : (1u << 25))
                | ((i & 4) == 0 ? 1u : 0u);
            sparseNodes[i] = (combined, expected);
            // Pad with non-overflow nodes so sparse entries span multiple 32-entry AVX2 groups.
            for (int p = 0; p < 30; p++)
                arena.App(s0, arena.Sort(levels.Literal(p + i * 32 + 1)));
        }

        // Fill Block 1 completely with closed (zero-overflow) nodes, then start Block 2 to force packing of Blocks 0 and 1.
        int startBlock1 = arena.Count;
        while (arena.Count < 600)
            arena.App(s0, arena.Sort(levels.Literal(arena.Count + 1000)));

        foreach ((ExprId id, uint expected) in sparseNodes)
            Assert.Equal(expected, arena.SupportMask(id));
        Assert.Equal(0u, arena.SupportMask(new ExprId((uint)startBlock1)));
    }
}

public sealed class Round22ConversionTests_V5(ValueKernelClassGuard guard) : Round22ConversionTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class Round22ConversionTests_Ref(ValueKernelClassGuard guard) : Round22ConversionTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
