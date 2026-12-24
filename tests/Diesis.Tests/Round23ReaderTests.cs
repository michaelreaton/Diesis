// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Runtime.CompilerServices;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Targeted regression tests for Round 23 input-side optimizations:
/// - Selective Many-only overflow support storage (1/2-capture overflow reconstructed from Node.Flags + LooseBVars),
///   delayed PackSupportBlock, fork/rollback parity, and Node packed layout invariants
/// - ConsumeAppRunFast / ConsumeAppRunTail / ConsumeBinderRunFast / ConsumeBinderRunTail across carry and
///   262,144-node block boundaries
/// - ConsumeConstLine arity 0/1/2/3+ fast paths and BulkConstLevels1/2/4/Slow cache coherence
/// - ConsumeRun interleaved with ConsumeNameRun and TryConsumePlainDeclInPlace across chunk boundaries
/// - Adversarial malformed-input rejection parity with ReadPlainRecords = false
/// - NameTable inline <= 16-byte slab copies and CheckId out-of-range rejection
/// </summary>
public sealed class Round23ReaderTests
{
    [Fact]
    public void Selective_many_only_support_parity_across_bulk_nonbulk_fork_and_rollback()
    {
        Assert.Equal(20, Unsafe.SizeOf<Node>());

        var levelsBulk = new LevelArena();
        var arenaBulk = new ExprArena(levelsBulk);
        var levelsRef = new LevelArena();
        var arenaRef = new ExprArena(levelsRef);
        var names = new NameTable();
        NameId xName = names.FromParts("x");
        NameId cName = names.FromParts("C");

#if DIESIS_V5
        arenaBulk.BeginBulkLoad(expectedNodes: 262_144);
#else
        arenaBulk.BeginBulkLoad();
#endif
        LevelId u0 = levelsBulk.Literal(0);
        LevelId u0Ref = levelsRef.Literal(0);

        ExprId cB = arenaBulk.AppendConstBulk(cName, [u0]);
        ExprId cR = arenaRef.Const(cName, [u0Ref]);

        // BVars spanning inline (0..10), single-capture overflow (11..30), and wide (31..40).
        uint[] bvarIndices = [0, 1, 5, 10, 11, 12, 15, 20, 30, 31, 32, 35, 40];
        var bvB = new ExprId[bvarIndices.Length];
        var bvR = new ExprId[bvarIndices.Length];
        for (int i = 0; i < bvarIndices.Length; i++)
        {
            bvB[i] = arenaBulk.BVar(bvarIndices[i]);
            bvR[i] = arenaRef.BVar(bvarIndices[i]);
        }

        // 1-capture overflow (code < 31, no _supportBlocks write)
        ExprId app1B = arenaBulk.AppendAppBulk(cB, bvB[4]); // BVar(11)
        ExprId app1R = arenaRef.App(cR, bvR[4]);

        // 2-capture overflow (code < 31, no _supportBlocks write): {11, 30}
        ExprId app2B = arenaBulk.AppendAppBulk(bvB[4], bvB[8]);
        ExprId app2R = arenaRef.App(bvR[4], bvR[8]);

        // 3-capture overflow (code == 31 Many, writes _supportBlocks): {11, 15, 30}
        ExprId app3B = arenaBulk.AppendAppBulk(app2B, bvB[6]);
        ExprId app3R = arenaRef.App(app2R, bvR[6]);

        // Wide overflow (LooseBVars > 31 -> Many + SupportWideBit): {0, 32}
        ExprId appWideB = arenaBulk.AppendAppBulk(bvB[0], bvB[10]);
        ExprId appWideR = arenaRef.App(bvR[0], bvR[10]);

        // Nested binders shifting wide bit down across 32 -> 31 and 11 -> 10 boundaries.
        ExprId lamWide1B = arenaBulk.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, xName, cB, appWideB);
        ExprId lamWide1R = arenaRef.Lam(xName, cR, appWideR);
        ExprId forallWide2B = arenaBulk.AppendBinderBulk(ExprKind.ForallE, BinderInfo.Implicit, xName, app2B, lamWide1B);
        ExprId forallWide2R = arenaRef.Forall(xName, app2R, lamWide1R, BinderInfo.Implicit);
        ExprId lamShiftToInlineB = arenaBulk.AppendBinderBulk(ExprKind.Lam, BinderInfo.StrictImplicit, xName, cB, app1B);
        ExprId lamShiftToInlineR = arenaRef.Lam(xName, cR, app1R, BinderInfo.StrictImplicit);
        ExprId lamManyShiftB = arenaBulk.AppendBinderBulk(ExprKind.Lam, BinderInfo.InstImplicit, xName, app3B, app3B);
        ExprId lamManyShiftR = arenaRef.Lam(xName, app3R, app3R, BinderInfo.InstImplicit);

        arenaBulk.EndBulkLoad();

        Assert.Equal(arenaRef.Count, arenaBulk.Count);
        for (uint i = 0; i < (uint)arenaRef.Count; i++)
        {
            var id = new ExprId(i);
            Assert.Equal(arenaRef[id], arenaBulk[id]);
            Assert.Equal(arenaRef.SupportMask(id), arenaBulk.SupportMask(id));
            Assert.Equal(arenaRef.UsesBVar0(id), arenaBulk.UsesBVar0(id));
        }

        // Fork and rollback parity after EndBulkLoad + Freeze.
        arenaBulk.Freeze();
        var fork = arenaBulk.Fork(levelsBulk.Fork());
        var mark = fork.Mark();
        int countAtMark = fork.Count;
        ExprId forkApp = fork.App(app3B, bvB[11]); // {11, 15, 30, 35}
        Assert.Equal(arenaRef.SupportMask(app3R) | (1u << 31), fork.SupportMask(forkApp));
        fork.RollbackTo(mark);
        Assert.Equal(countAtMark, fork.Count);
        for (uint i = 0; i < (uint)arenaBulk.Count; i++)
        {
            var id = new ExprId(i);
            Assert.Equal(arenaBulk.SupportMask(id), fork.SupportMask(id));
        }
    }

    [Fact]
    public void ExportReader_fast_and_reference_parity_across_carries_arities_decls_and_chunks()
    {
        var sb = new StringBuilder();
        sb.AppendLine(ReaderTests.Header);

        // Names including str and num (1-digit, 2-digit, and 10-digit num).
        sb.AppendLine("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}");
        sb.AppendLine("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"f\"}}");
        sb.AppendLine("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}");
        sb.AppendLine("{\"in\":4,\"str\":{\"pre\":1,\"str\":\"poly\"}}");
        sb.AppendLine("{\"in\":5,\"str\":{\"pre\":0,\"str\":\"T1\"}}");
        sb.AppendLine("{\"in\":6,\"str\":{\"pre\":0,\"str\":\"D1\"}}");
        sb.AppendLine("{\"in\":7,\"num\":{\"i\":1234567890,\"pre\":3}}");
        for (int n = 8; n <= 12; n++)
            sb.AppendLine($"{{\"in\":{n},\"str\":{{\"pre\":0,\"str\":\"u{n}\"}}}}");

        // Levels: 0 is zero, 1..5 are params u8..u12.
        for (int l = 1; l <= 5; l++)
            sb.AppendLine($"{{\"il\":{l},\"param\":{7 + l}}}");

        // Expressions exercising 0..105+ (crossing 9->10 and 99->100 carries).
        int ie = 0;
        sb.AppendLine($"{{\"ie\":{ie++},\"sort\":0}}"); // 0
        sb.AppendLine($"{{\"const\":{{\"name\":1,\"us\":[]}},\"ie\":{ie++}}}"); // 1: arity 0
        sb.AppendLine($"{{\"const\":{{\"name\":4,\"us\":[1]}},\"ie\":{ie++}}}"); // 2: arity 1
        sb.AppendLine($"{{\"const\":{{\"name\":4,\"us\":[1,2]}},\"ie\":{ie++}}}"); // 3: arity 2
        sb.AppendLine($"{{\"const\":{{\"name\":4,\"us\":[1,2,3]}},\"ie\":{ie++}}}"); // 4: arity 3
        sb.AppendLine($"{{\"const\":{{\"name\":4,\"us\":[1,2,3,4]}},\"ie\":{ie++}}}"); // 5: arity 4
        sb.AppendLine($"{{\"const\":{{\"name\":4,\"us\":[1,2,3,4,5]}},\"ie\":{ie++}}}"); // 6: arity 5
        // Repeat arities 1, 2, 3, 4 to hit BulkConstLevels cache.
        sb.AppendLine($"{{\"const\":{{\"name\":2,\"us\":[1]}},\"ie\":{ie++}}}"); // 7
        sb.AppendLine($"{{\"const\":{{\"name\":2,\"us\":[1,2]}},\"ie\":{ie++}}}"); // 8
        sb.AppendLine($"{{\"const\":{{\"name\":2,\"us\":[1,2,3,4]}},\"ie\":{ie++}}}"); // 9 -> carry 9->10!
        sb.AppendLine($"{{\"bvar\":0,\"ie\":{ie++}}}"); // 10
        sb.AppendLine($"{{\"bvar\":11,\"ie\":{ie++}}}"); // 11 (1-capture overflow)
        sb.AppendLine($"{{\"bvar\":25,\"ie\":{ie++}}}"); // 12 (1-capture overflow)
        sb.AppendLine($"{{\"bvar\":35,\"ie\":{ie++}}}"); // 13 (wide overflow)

        // Interleave names and plain declarations inside the active ConsumeRun.
        sb.AppendLine("{\"in\":13,\"str\":{\"pre\":0,\"str\":\"mid\"}}");
        sb.AppendLine("{\"in\":14,\"num\":{\"i\":7,\"pre\":13}}");
        sb.AppendLine("{\"thm\":{\"all\":[5],\"levelParams\":[],\"name\":5,\"type\":0,\"value\":1}}");
        sb.AppendLine("{\"def\":{\"all\":[6],\"hints\":\"abbrev\",\"levelParams\":[8],\"name\":6,\"safety\":\"safe\",\"type\":0,\"value\":2}}");

        // Apps covering inline, 1-capture, 2-capture, 3-capture Many, and wide overflow across 99->100.
        int app1 = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":11,\"fn\":1}},\"ie\":{ie++}}}"); // {11}
        int app2 = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":12,\"fn\":{app1}}},\"ie\":{ie++}}}"); // {11, 25}
        int app3 = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":10,\"fn\":{app2}}},\"ie\":{ie++}}}"); // {0, 11, 25} Many
        int appWide = ie;
        sb.AppendLine($"{{\"app\":{{\"arg\":13,\"fn\":{app3}}},\"ie\":{ie++}}}"); // wide Many

        // All 4 binder infos for both forallE and lam, inline + overflow.
        string[] infos = ["default", "implicit", "strictImplicit", "instImplicit"];
        for (int i = 0; i < infos.Length; i++)
        {
            int body = (i & 1) == 0 ? app2 : appWide;
            sb.AppendLine($"{{\"forallE\":{{\"binderInfo\":\"{infos[i]}\",\"body\":{body},\"name\":3,\"type\":1}},\"ie\":{ie++}}}");
            sb.AppendLine($"{{\"ie\":{ie++},\"lam\":{{\"binderInfo\":\"{infos[i]}\",\"body\":{body},\"name\":3,\"type\":1}}}}");
        }

        // Pad past 105 with apps and binders to cross the 99->100 carry boundary.
        while (ie < 108)
        {
            if ((ie & 3) == 0)
                sb.AppendLine($"{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{app3},\"name\":3,\"type\":1}},\"ie\":{ie++}}}");
            else if ((ie & 3) == 1)
                sb.AppendLine($"{{\"ie\":{ie++},\"lam\":{{\"binderInfo\":\"implicit\",\"body\":{app1},\"name\":3,\"type\":1}}}}");
            else
                sb.AppendLine($"{{\"app\":{{\"arg\":{app2},\"fn\":{ie - 1}}},\"ie\":{ie++}}}");
        }

        byte[] payload = Encoding.UTF8.GetBytes(sb.ToString());

        // Compare fast path (default chunk and tiny 257-byte chunk) against reference JSON path.
        var fast = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = true })
            .Read(new MemoryStream(payload));
        var fastChunked = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = true, ReadChunkBytes = 257 })
            .Read(new MemoryStream(payload));
        var reference = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = false })
            .Read(new MemoryStream(payload));

        Assert.Equal(reference.Exprs.Count, fast.Exprs.Count);
        Assert.Equal(reference.Exprs.Count, fastChunked.Exprs.Count);
        Assert.Equal(reference.Declarations.Count, fast.Declarations.Count);
        Assert.Equal(reference.Declarations.Count, fastChunked.Declarations.Count);

        for (uint i = 0; i < (uint)reference.Exprs.Count; i++)
        {
            var id = new ExprId(i);
            Assert.Equal(reference.Exprs[id], fast.Exprs[id]);
            Assert.Equal(reference.Exprs[id], fastChunked.Exprs[id]);
            Assert.Equal(reference.Exprs.SupportMask(id), fast.Exprs.SupportMask(id));
            Assert.Equal(reference.Exprs.SupportMask(id), fastChunked.Exprs.SupportMask(id));
            if (reference.Exprs[id].Tag == ExprKind.Const)
            {
                Assert.True(reference.Exprs.LevelList((int)reference.Exprs[id].B)
                    .SequenceEqual(fast.Exprs.LevelList((int)fast.Exprs[id].B)));
            }
        }
    }

    [Fact]
    public void ExportReader_tail_block_app_and_binder_runs_past_262144_match_reference()
    {
        // Cross one full shift-18 block (262,144 nodes) when contiguous preallocation is 1 block,
        // forcing ConsumeAppRunTail and ConsumeBinderRunTail in block 1.
        const int totalNodes = 262_160;
        var sb = new StringBuilder(totalNodes * 36);
        sb.AppendLine(ReaderTests.Header);
        sb.AppendLine("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}");
        sb.AppendLine("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}");
        sb.AppendLine("{\"ie\":0,\"sort\":0}");
        sb.AppendLine("{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}");
        sb.AppendLine("{\"bvar\":12,\"ie\":2}");
        sb.AppendLine("{\"bvar\":24,\"ie\":3}");
        sb.AppendLine("{\"bvar\":28,\"ie\":4}");
        sb.AppendLine("{\"app\":{\"arg\":2,\"fn\":3},\"ie\":5}"); // 2-capture
        sb.AppendLine("{\"app\":{\"arg\":4,\"fn\":5},\"ie\":6}"); // 3-capture Many in block 0
        for (int ie = 7; ie < 262_144; ie++)
            sb.AppendLine($"{{\"app\":{{\"arg\":1,\"fn\":1}},\"ie\":{ie}}}");
        // Block 1 (tail block): apps + forallE + lam referencing both block 0 (Many & inline) and block 1.
        sb.AppendLine("{\"app\":{\"arg\":6,\"fn\":1},\"ie\":262144}");
        sb.AppendLine("{\"app\":{\"arg\":262144,\"fn\":5},\"ie\":262145}");
        sb.AppendLine("{\"forallE\":{\"binderInfo\":\"default\",\"body\":262145,\"name\":2,\"type\":6},\"ie\":262146}");
        sb.AppendLine("{\"ie\":262147,\"lam\":{\"binderInfo\":\"implicit\",\"body\":262145,\"name\":2,\"type\":262144}}");
        for (int ie = 262_148; ie < totalNodes; ie++)
        {
            if ((ie & 1) == 0)
                sb.AppendLine($"{{\"app\":{{\"arg\":{ie - 1},\"fn\":6}},\"ie\":{ie}}}");
            else
                sb.AppendLine($"{{\"forallE\":{{\"binderInfo\":\"instImplicit\",\"body\":{ie - 1},\"name\":2,\"type\":1}},\"ie\":{ie}}}");
        }

        byte[] bytes = Encoding.UTF8.GetBytes(sb.ToString());
        // Pre-allocate exactly 1 contiguous block via expectedCount hint by using default options on a small stream
        // (stream length ~8.5 MB -> ~260k..350k nodes, so test both default and ReadPlainRecords = false).
        var fast = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = true })
            .Read(new MemoryStream(bytes));
        var reference = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = false })
            .Read(new MemoryStream(bytes));

        Assert.Equal(totalNodes, fast.Exprs.Count);
        Assert.Equal(totalNodes, reference.Exprs.Count);
        uint expectedMany = (1u << 12) | (1u << 24) | (1u << 28);
        Assert.Equal(expectedMany, fast.Exprs.SupportMask(new ExprId(6)));
        Assert.Equal(expectedMany, fast.Exprs.SupportMask(new ExprId(262_144)));
        Assert.Equal(expectedMany, fast.Exprs.SupportMask(new ExprId(262_145)));
        for (int ie = 262_140; ie < totalNodes; ie++)
        {
            var id = new ExprId((uint)ie);
            Assert.Equal(reference.Exprs[id], fast.Exprs[id]);
            Assert.Equal(reference.Exprs.SupportMask(id), fast.Exprs.SupportMask(id));
        }
    }

    [Theory]
    [InlineData("{\"app\":{\"arg\":01,\"fn\":1},\"ie\":5}\n")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":01},\"ie\":5}\n")]
    [InlineData("{\"app\":{\"arg\":99,\"fn\":1},\"ie\":5}\n")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":99},\"ie\":5}\n")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":1},\"ie\":6}\n")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":1},\"ie\":4}\n")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":1},\"ie\":5}extra\n")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"default\",\"body\":01,\"name\":2,\"type\":1},\"ie\":5}\n")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":02,\"type\":1},\"ie\":5}\n")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":01},\"ie\":5}\n")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"bogus\",\"body\":1,\"name\":2,\"type\":1},\"ie\":5}\n")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"default\",\"body\":99,\"name\":2,\"type\":1},\"ie\":5}\n")]
    [InlineData("{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":01,\"name\":2,\"type\":1}}\n")]
    [InlineData("{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":99,\"type\":1}}\n")]
    [InlineData("{\"const\":{\"name\":01,\"us\":[]},\"ie\":5}\n")]
    [InlineData("{\"const\":{\"name\":99,\"us\":[]},\"ie\":5}\n")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[01]},\"ie\":5}\n")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[1,01]},\"ie\":5}\n")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[1,2,01]},\"ie\":5}\n")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[99]},\"ie\":5}\n")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[1,]},\"ie\":5}\n")]
    [InlineData("{\"const\":{\"name\":1,\"us\":[1,2,]},\"ie\":5}\n")]
    [InlineData("{\"in\":3,\"str\":{\"pre\":00,\"str\":\"bad\"}}\n")]
    [InlineData("{\"in\":3,\"num\":{\"i\":01,\"pre\":0}}\n")]
    [InlineData("{\"in\":3,\"num\":{\"i\":1,\"pre\":99}}\n")]
    [InlineData("{\"thm\":{\"all\":[1],\"levelParams\":[],\"name\":99,\"type\":0,\"value\":1}}\n")]
    [InlineData("{\"def\":{\"all\":[1],\"hints\":\"bogus\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":1}}\n")]
    public void ExportReader_adversarial_malformed_lines_match_reference_rejection(string badLine)
    {
        var prefix = new StringBuilder();
        prefix.AppendLine(ReaderTests.Header);
        prefix.AppendLine("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}");
        prefix.AppendLine("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}");
        prefix.AppendLine("{\"il\":1,\"succ\":0}");
        prefix.AppendLine("{\"il\":2,\"succ\":1}");
        prefix.AppendLine("{\"ie\":0,\"sort\":0}");
        prefix.AppendLine("{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}");
        prefix.AppendLine("{\"bvar\":0,\"ie\":2}");
        prefix.AppendLine("{\"app\":{\"arg\":2,\"fn\":1},\"ie\":3}");
        prefix.AppendLine("{\"app\":{\"arg\":1,\"fn\":1},\"ie\":4}");
        string doc = prefix + badLine;
        byte[] bytes = Encoding.UTF8.GetBytes(doc);

        var exFast = Assert.Throws<ExportFormatException>(() =>
            new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = true })
                .Read(new MemoryStream(bytes)));
        var exRef = Assert.Throws<ExportFormatException>(() =>
            new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = false })
                .Read(new MemoryStream(bytes)));
        Assert.Equal(exRef.Line, exFast.Line);
    }

    [Fact]
    public void ExportReader_max_line_bytes_guard_enforced_identically()
    {
        var sb = new StringBuilder();
        sb.AppendLine(ReaderTests.Header);
        sb.AppendLine("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}");
        sb.AppendLine("{\"ie\":0,\"sort\":0}");
        sb.AppendLine("{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}");
        sb.AppendLine("{\"app\":{\"arg\":1,\"fn\":1},\"ie\":2}");
        byte[] bytes = Encoding.UTF8.GetBytes(sb.ToString());

        var exFast = Assert.Throws<ResourceLimitException>(() =>
            new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = true, MaxLineBytes = 25 })
                .Read(new MemoryStream(bytes)));
        var exRef = Assert.Throws<ResourceLimitException>(() =>
            new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = false, MaxLineBytes = 25 })
                .Read(new MemoryStream(bytes)));
        Assert.Equal(exRef.Message, exFast.Message);
    }

    [Fact]
    public void NameTable_utf8_boundaries_and_invalid_id_guard()
    {
        var names = new NameTable();
        NameId InternUtf8(byte[] bytes)
        {
#if DIESIS_V5
            return names.StrUtf8(NameId.Anonymous, bytes);
#else
            return names.Str(NameId.Anonymous, Encoding.UTF8.GetString(bytes));
#endif
        }

        int[] lengths = [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 17, 24, 32, 64];
        foreach (int len in lengths)
        {
            string s = len == 0 ? "" : new string((char)('a' + (len % 26)), len);
            byte[] utf8 = Encoding.UTF8.GetBytes(s);
            NameId idUtf8 = InternUtf8(utf8);
            NameId idStr = names.Str(NameId.Anonymous, s);
            Assert.Equal(idStr, idUtf8);
            Assert.Equal(s, names.Format(idUtf8));
        }

        // Non-ASCII UTF-8 bytes at 2, 8, 16, 17 byte lengths.
        foreach (string u in new[] { "α", "αβγδ", "αβγδεζηθ", "αβγδεζηθ!" })
        {
            byte[] utf8 = Encoding.UTF8.GetBytes(u);
            NameId id = InternUtf8(utf8);
            Assert.Equal(names.Str(NameId.Anonymous, u), id);
            Assert.Equal(u, names.Format(id));
        }

        Assert.Throws<ArgumentOutOfRangeException>(() => names.Format(new NameId(999_999)));
    }
}
