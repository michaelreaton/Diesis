// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Targeted and adversarial regression tests for Round 24 optimizations:
/// - Outlined eager-support overflow in ConsumeAppRunFast/Tail and ConsumeBinderRunFast/Tail
///   (including closed-child small-overflow bypass and Many+closed skip)
/// - Fast ConsumeRun const dispatch, ConsumeConstLine paired index decoding,
///   TryConsumePlainDeclInPlace ref-based integer parsing, and NameTable unchecked fast paths
/// - Malformed-input rejection parity with ReadPlainRecords = false
/// - ExprArena StructurallyEqualMatch (loaded + block nodes, table/stack growth, OOB rejection)
///   and fused AppendNew / Probe / Rehashed / SealScratch
/// - LevelArena InstantiateParams unchanged short-circuit and simplification
/// - ValueChecker InternUParamSet 1/2-param cache switching and OpenLocal shadowing
/// </summary>
public sealed class Round24ReaderArenaTests
{
    [Fact]
    public void ExportReader_outlined_overflow_const_decl_and_name_fast_paths_match_reference()
    {
        var sb = new StringBuilder();
        sb.AppendLine(ReaderTests.Header);

        // Short (<32B), long (>32B, crosses first 32B unrolled chunk), and numeric names.
        sb.AppendLine("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}");
        sb.AppendLine("{\"in\":2,\"str\":{\"pre\":1,\"str\":\"very_long_component_name_exceeding_thirty_two_ascii_bytes_1234\"}}");
        sb.AppendLine("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}");
        sb.AppendLine("{\"in\":4,\"str\":{\"pre\":0,\"str\":\"u\"}}");
        sb.AppendLine("{\"in\":5,\"str\":{\"pre\":0,\"str\":\"v\"}}");
        sb.AppendLine("{\"in\":6,\"str\":{\"pre\":0,\"str\":\"w\"}}");
        sb.AppendLine("{\"in\":7,\"num\":{\"i\":42,\"pre\":1}}");
        sb.AppendLine("{\"in\":8,\"num\":{\"i\":1234567890,\"pre\":2}}");
        sb.AppendLine("{\"in\":9,\"str\":{\"pre\":0,\"str\":\"T0\"}}");
        sb.AppendLine("{\"in\":10,\"str\":{\"pre\":0,\"str\":\"D0\"}}");
        sb.AppendLine("{\"in\":11,\"str\":{\"pre\":0,\"str\":\"D1\"}}");

        // Levels: 0 = zero, 1..3 = params u, v, w
        sb.AppendLine("{\"il\":1,\"param\":4}");
        sb.AppendLine("{\"il\":2,\"param\":5}");
        sb.AppendLine("{\"il\":3,\"param\":6}");

        int ie = 0;
        sb.AppendLine($"{{\"ie\":{ie++},\"sort\":0}}"); // 0: closed
        sb.AppendLine($"{{\"const\":{{\"name\":1,\"us\":[]}},\"ie\":{ie++}}}"); // 1: closed const arity 0
        sb.AppendLine($"{{\"const\":{{\"name\":2,\"us\":[1]}},\"ie\":{ie++}}}"); // 2: arity 1
        sb.AppendLine($"{{\"const\":{{\"name\":2,\"us\":[1,2]}},\"ie\":{ie++}}}"); // 3: arity 2
        sb.AppendLine($"{{\"const\":{{\"name\":2,\"us\":[1,2,3]}},\"ie\":{ie++}}}"); // 4: arity 3
        sb.AppendLine($"{{\"bvar\":0,\"ie\":{ie++}}}"); // 5: inline {0}
        sb.AppendLine($"{{\"bvar\":11,\"ie\":{ie++}}}"); // 6: small overflow {11}
        sb.AppendLine($"{{\"bvar\":15,\"ie\":{ie++}}}"); // 7: small overflow {15}
        sb.AppendLine($"{{\"bvar\":25,\"ie\":{ie++}}}"); // 8: small overflow {25}
        sb.AppendLine($"{{\"bvar\":33,\"ie\":{ie++}}}"); // 9: wide Many {33}

        // Small overflow + closed child in BOTH orders (hits closed-child bypass in ConsumeAppRunFast)
        int smallClosed1 = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":1,\"fn\":6}},\"ie\":{ie++}}}"); // {11}
        int smallClosed2 = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":6,\"fn\":1}},\"ie\":{ie++}}}"); // {11}
        // Small overflow + small overflow -> 2-capture overflow {11, 15}
        int small2 = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":7,\"fn\":{smallClosed1}}},\"ie\":{ie++}}}");
        // 2-capture + closed -> stays 2-capture via closed-child bypass
        sb.AppendLine($"{{\"app\":{{\"arg\":1,\"fn\":{small2}}},\"ie\":{ie++}}}");
        sb.AppendLine($"{{\"app\":{{\"arg\":{small2},\"fn\":1}},\"ie\":{ie++}}}");
        // 2-capture + inline {0} -> promotes to 3-capture Many {0, 11, 15}
        int many3 = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":5,\"fn\":{small2}}},\"ie\":{ie++}}}");
        // Many + closed in BOTH orders (hits fnLoose==0 / argLoose==0 skip in ResolveAppOverflow)
        int manyClosed1 = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":1,\"fn\":{many3}}},\"ie\":{ie++}}}");
        int manyClosed2 = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":{many3},\"fn\":1}},\"ie\":{ie++}}}");
        // Many + small overflow and Many + wide
        sb.AppendLine($"{{\"app\":{{\"arg\":8,\"fn\":{manyClosed1}}},\"ie\":{ie++}}}");
        int manyWide = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":9,\"fn\":{manyClosed2}}},\"ie\":{ie++}}}");

        // Interleave const lines right inside ConsumeRun (tests c2 == 'c' fast dispatch)
        sb.AppendLine($"{{\"const\":{{\"name\":1,\"us\":[]}},\"ie\":{ie++}}}");
        sb.AppendLine($"{{\"const\":{{\"name\":2,\"us\":[2]}},\"ie\":{ie++}}}");
        sb.AppendLine($"{{\"const\":{{\"name\":2,\"us\":[2,3]}},\"ie\":{ie++}}}");
        sb.AppendLine($"{{\"const\":{{\"name\":2,\"us\":[3,2,1]}},\"ie\":{ie++}}}");

        // Binders exercising inline, small-overflow shift to inline (11 -> 10), Many+closed,
        // closed+Many, Many+Many, and wide shift under both forallE and lam.
        sb.AppendLine($"{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":6,\"name\":3,\"type\":1}},\"ie\":{ie++}}}");
        sb.AppendLine($"{{\"ie\":{ie++},\"lam\":{{\"binderInfo\":\"implicit\",\"body\":{many3},\"name\":3,\"type\":1}}}}");
        sb.AppendLine($"{{\"forallE\":{{\"binderInfo\":\"instImplicit\",\"body\":1,\"name\":3,\"type\":{many3}}},\"ie\":{ie++}}}");
        sb.AppendLine($"{{\"ie\":{ie++},\"lam\":{{\"binderInfo\":\"strictImplicit\",\"body\":{manyWide},\"name\":3,\"type\":{many3}}}}}");

        // Plain thm and def (abbrev, regular, opaque, multi-levelParams) via TryConsumePlainDeclInPlace
        sb.AppendLine("{\"thm\":{\"all\":[9],\"levelParams\":[],\"name\":9,\"type\":0,\"value\":1}}");
        sb.AppendLine("{\"def\":{\"all\":[10],\"hints\":\"abbrev\",\"levelParams\":[4,5],\"name\":10,\"safety\":\"safe\",\"type\":0,\"value\":3}}");
        sb.AppendLine("{\"def\":{\"all\":[11],\"hints\":{\"regular\":7},\"levelParams\":[4,5,6],\"name\":11,\"safety\":\"safe\",\"type\":0,\"value\":4}}");

        byte[] payload = Encoding.UTF8.GetBytes(sb.ToString());
        var fast = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = true })
            .Read(new MemoryStream(payload));
        var reference = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = false })
            .Read(new MemoryStream(payload));

        Assert.Equal(reference.Exprs.Count, fast.Exprs.Count);
        Assert.Equal(reference.Declarations.Count, fast.Declarations.Count);
        for (uint i = 0; i < (uint)reference.Exprs.Count; i++)
        {
            var id = new ExprId(i);
            Assert.Equal(reference.Exprs[id], fast.Exprs[id]);
            Assert.Equal(reference.Exprs.SupportMask(id), fast.Exprs.SupportMask(id));
            Assert.Equal(reference.Exprs.UsesBVar0(id), fast.Exprs.UsesBVar0(id));
        }
    }

    [Theory]
    [InlineData("{\"app\":{\"arg\":0,\"fn\":01},\"ie\":2}\n")]
    [InlineData("{\"app\":{\"arg\":0,\"fn\":99},\"ie\":2}\n")]
    [InlineData("{\"app\":{\"arg\":0,\"fn\":1},\"ie\":3}\n")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"bogus\",\"body\":0,\"name\":1,\"type\":0},\"ie\":2}\n")]
    [InlineData("{\"ie\":2,\"lam\":{\"binderInfo\":\"default\",\"body\":0,\"name\":99,\"type\":0}}\n")]
    [InlineData("{\"ie\":3,\"lam\":{\"binderInfo\":\"default\",\"body\":0,\"name\":1,\"type\":0}}\n")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[01]},\"ie\":2}\n")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[0,99]},\"ie\":2}\n")]
    [InlineData("{\"thm\":{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":0,\"value\":99}}\n")]
    [InlineData("{\"def\":{\"all\":[1],\"hints\":{\"regular\":01},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":1}}\n")]
    public void ExportReader_fast_paths_reject_malformed_inputs_matching_reference(string badLine)
    {
        var sb = new StringBuilder();
        sb.AppendLine(ReaderTests.Header);
        sb.AppendLine("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}");
        sb.AppendLine("{\"il\":1,\"param\":1}");
        sb.AppendLine("{\"ie\":0,\"sort\":0}");
        sb.AppendLine("{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}");
        sb.Append(badLine);
        byte[] payload = Encoding.UTF8.GetBytes(sb.ToString());

        var exFast = Assert.Throws<ExportFormatException>(() =>
            new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = true })
                .Read(new MemoryStream(payload)));
        var exRef = Assert.Throws<ExportFormatException>(() =>
            new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = false })
                .Read(new MemoryStream(payload)));

        Assert.Equal(exRef.Code, exFast.Code);
        Assert.Equal(exRef.Line, exFast.Line);
    }

    [Fact]
    public void ExprArena_structurally_equal_match_and_fused_append_cover_growth_and_oob()
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var names = new NameTable();
        NameId x = names.FromParts("x");
        NameId y = names.FromParts("y");
        NameId p = names.FromParts("P");

        ExprId s0 = arena.Sort(LevelArena.Zero);
        ExprId b0 = arena.BVar(0);
        ExprId b12 = arena.BVar(12);
        ExprId f3 = arena.FVar(3);
        ExprId app0 = arena.App(b0, b12);
        ExprId let0 = arena.Let(x, s0, f3, app0);
        ExprId proj0 = arena.Proj(p, 1, let0);

        Assert.Equal(4u, arena.MaxFVarPlus1(let0));
        Assert.Equal(4u, arena.MaxFVarPlus1(proj0));
        Assert.Equal(1u << 11, arena.SupportMask(let0));
        Assert.Equal(1u << 11, arena.SupportMask(proj0));

        // Build two deep chains (> 200 distinct pairs) that differ only in BinderInfo at leaf,
        // forcing pair-table growth and stack growth in StructurallyEqualMatch.
        ExprId left = arena.Lam(x, s0, b0, BinderInfo.Default);
        ExprId right = arena.Lam(y, s0, b0, BinderInfo.Implicit);
        ExprId exactRight = arena.Lam(y, s0, b0, BinderInfo.Default);
        for (int i = 0; i < 180; i++)
        {
            ExprId c = arena.BVar((uint)(i % 8));
            left = arena.App(left, c);
            right = arena.App(right, c);
            exactRight = arena.App(exactRight, c);
        }

        Assert.True(arena.StructurallyEqual(left, exactRight));
        Assert.False(arena.StructurallyEqual(left, right));
#if DIESIS_V5
        Assert.True(arena.StructurallyEqualIgnoringBinderInfo(left, right));
        Assert.False(arena.StructurallyEqualIgnoringBinderInfo(left, proj0));
#endif

        // Out-of-range ExprId must throw ArgumentOutOfRangeException.
        var oob = new ExprId((uint)arena.Count + 5u);
        Assert.Throws<ArgumentOutOfRangeException>(() => arena.StructurallyEqual(left, oob));
        Assert.Throws<ArgumentOutOfRangeException>(() => arena.StructurallyEqual(oob, left));
    }

    [Fact]
    public void TraversalMemo_and_TermWalk_handle_growth_overwrites_and_clear()
    {
        var memo = new TraversalMemo();
        for (uint i = 0; i < 64; i++)
            memo.Set(new ExprId(i), (int)(i & 7), new ExprId(i + 1000));
        for (uint i = 0; i < 64; i++)
        {
            Assert.True(memo.TryGetValue(new ExprId(i), (int)(i & 7), out ExprId val));
            Assert.Equal(new ExprId(i + 1000), val);
        }
        // Overwrite existing key and verify miss on uninserted depth.
        memo.Set(new ExprId(5), 5, new ExprId(9999));
        Assert.True(memo.TryGetValue(new ExprId(5), 5, out ExprId updated));
        Assert.Equal(new ExprId(9999), updated);
        Assert.False(memo.TryGetValue(new ExprId(5), 6, out _));
        memo.Clear();
        Assert.False(memo.TryGetValue(new ExprId(5), 5, out _));

#if DIESIS_V5
        var walk = new TermWalk().Begin();
        for (ulong k = 0; k < 128; k++)
        {
            Assert.False(walk.TryGet(k, out _));
            walk.Set(k, (k & 1) == 0);
        }
        for (ulong k = 0; k < 128; k++)
        {
            Assert.True(walk.TryGet(k, out bool b));
            Assert.Equal((k & 1) == 0, b);
        }
        walk.Set(7, true);
        Assert.True(walk.TryGet(7, out bool overwritten) && overwritten);
        Assert.False(walk.Add(7));
        Assert.True(walk.Add(9999));
        walk.Begin();
        Assert.False(walk.TryGet(7, out _));
#endif
    }

    [Fact]
    public void LevelArena_instantiate_params_unchanged_short_circuit_and_substitution()
    {
        var levels = new LevelArena();
        var names = new NameTable();
        NameId u = names.FromParts("u");
        NameId v = names.FromParts("v");
        NameId w = names.FromParts("w");

        LevelId lu = levels.Param(u);
        LevelId lv = levels.Param(v);
        LevelId lw = levels.Param(w);
        LevelId su = levels.Succ(lu);
        LevelId maxUV = levels.Max(lu, lv);
        LevelId imaxUV = levels.IMax(lu, lv);

        // Substituting unrelated param w leaves all three levels unchanged (exact LevelId identity).
        Assert.Equal(su, levels.InstantiateParams(su, [w], [LevelArena.Zero]));
        Assert.Equal(maxUV, levels.InstantiateParams(maxUV, [w], [LevelArena.Zero]));
        Assert.Equal(imaxUV, levels.InstantiateParams(imaxUV, [w], [LevelArena.Zero]));

        // Substituting v -> 0 simplifies imax(u, 0) = 0 and max(u, 0) = u.
        Assert.Equal(LevelArena.Zero, levels.InstantiateParams(imaxUV, [v], [LevelArena.Zero]));
        Assert.Equal(lu, levels.InstantiateParams(maxUV, [v], [LevelArena.Zero]));
        Assert.Equal(levels.Succ(lw), levels.InstantiateParams(su, [u], [lw]));
    }

    [Fact]
    public void ValueChecker_uparam_cache_switching_and_deep_same_domain_open_local()
    {
        var levels = new LevelArena();
        var exprs = new ExprArena(levels);
        var names = new NameTable();
        var env = new Env();
        var tc = new TypeChecker(env, exprs);

        NameId u = names.FromParts("u");
        NameId v = names.FromParts("v");
        NameId w = names.FromParts("w");
        LevelId lu = levels.Param(u);
        LevelId lv = levels.Param(v);
        LevelId lw = levels.Param(w);

        // Switch between distinct 1-param and 2-param universe parameter lists across declarations
        // to verify InternUParamSet 1-entry caches never alias distinct parameter lists.
        ExprId typeU = exprs.Sort(levels.Succ(lu));
        ExprId valU = exprs.Sort(lu);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("d_u"), [u], typeU, valU, ReducibilityKind.Abbrev);

        ExprId typeV = exprs.Sort(levels.Succ(lv));
        ExprId valV = exprs.Sort(lv);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("d_v"), [v], typeV, valV, ReducibilityKind.Abbrev);

        ExprId typeUV = exprs.Sort(levels.Succ(levels.Max(lu, lv)));
        ExprId valUV = exprs.Sort(levels.Max(lu, lv));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("d_uv"), [u, v], typeUV, valUV, ReducibilityKind.Abbrev);

        ExprId typeVU = exprs.Sort(levels.Succ(levels.Max(lv, lu)));
        ExprId valVU = exprs.Sort(levels.Max(lv, lu));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("d_vu"), [v, u], typeVU, valVU, ReducibilityKind.Abbrev);

        ExprId typeUW = exprs.Sort(levels.Succ(levels.Max(lu, lw)));
        ExprId valUW = exprs.Sort(levels.Max(lu, lw));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("d_uw"), [u, w], typeUW, valUW, ReducibilityKind.Abbrev);

        // Undeclared param v must still be rejected right after [u, v] and [u, w].
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("bad_v"), [u], typeV, valV, ReducibilityKind.Abbrev));

        // 12 nested binders all sharing the same evaluated domain `p` returning the innermost
        // BVar(0) vs outermost BVar(11) exercises OpenLocal's inline domain-occurrence count.
        ExprId prop = exprs.Sort(LevelArena.Zero);
        NameId pName = names.FromParts("p");
        NameId x = names.FromParts("x");
        // Under (p : Prop), binder k (0..11) has domain BVar(k) (which refers to p).
        ExprId ty = exprs.BVar(12);
        ExprId bodyInner = exprs.BVar(0);
        ExprId bodyOuter = exprs.BVar(11);
        for (int i = 11; i >= 0; i--)
        {
            ExprId dom = exprs.BVar((uint)i);
            ty = exprs.Forall(x, dom, ty);
            bodyInner = exprs.Lam(x, dom, bodyInner);
            bodyOuter = exprs.Lam(x, dom, bodyOuter);
        }
        ty = exprs.Forall(pName, prop, ty);
        bodyInner = exprs.Lam(pName, prop, bodyInner);
        bodyOuter = exprs.Lam(pName, prop, bodyOuter);
        tc.AddDeclaration(ConstantKind.Theorem, names.FromParts("sel_inner"), [], ty, bodyInner);
        tc.AddDeclaration(ConstantKind.Theorem, names.FromParts("sel_outer"), [], ty, bodyOuter);
    }
}
