// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Differential, boundary, and malformed-input tests for the V5 UTF-8 slab
/// <see cref="NameTable"/>, pre-allocated contiguous bulk arena, extended
/// <see cref="ExportReader"/> run consumers (overflow support, multi-level
/// constants, strictImplicit, letE/proj/sort, in-place declarations, 100s carries),
/// and closed-sort binder matching.
/// </summary>
public sealed class ReaderBulkSlabTests
{
    private const string Header = ReaderTests.Header;

    private static ExportReaderOptions Options(bool plain, int? chunk = null, int? maxLine = null, bool seq = false)
        => new()
        {
            ReadPlainRecords = plain,
            DecodeAhead = false,
            InternLoadedNodes = false,
            RequireSequentialIndices = seq,
            ReadChunkBytes = chunk ?? ExportReaderOptions.DefaultReadChunkBytes,
            MaxLineBytes = maxLine ?? ExportReaderOptions.DefaultMaxLineBytes,
        };

    private sealed record Outcome(ExportFile? File, long Lines, ExportErrorCode? Code, long ErrorLine, bool Limit = false);

    private static Outcome Run(byte[] bytes, ExportReaderOptions options)
    {
        var reader = new ExportReader(options);
        try
        {
            ExportFile file = reader.Read(new MemoryStream(bytes));
            return new Outcome(file, reader.Lines, null, 0);
        }
        catch (ExportFormatException e)
        {
            return new Outcome(null, reader.Lines, e.Code, e.Line);
        }
        catch (ResourceLimitException)
        {
            return new Outcome(null, reader.Lines, null, 0, Limit: true);
        }
    }

    private static Outcome AssertSame(byte[] bytes, int? chunk = null, int? maxLine = null)
    {
        Outcome general = Run(bytes, Options(plain: false, chunk, maxLine));
        Outcome direct = Run(bytes, Options(plain: true, chunk, maxLine));
        Assert.Equal(general.Code, direct.Code);
        Assert.Equal(general.ErrorLine, direct.ErrorLine);
        Assert.Equal(general.Limit, direct.Limit);
        if (general.File is null)
        {
            Assert.Null(direct.File);
            return general;
        }
        Assert.Equal(general.Lines, direct.Lines);
        AssertSameFile(general.File, direct.File!);
        return general;
    }

    private static void AssertSameFile(ExportFile one, ExportFile two)
    {
        Assert.Equal(one.Names.Count, two.Names.Count);
        Assert.Equal(one.Levels.Count, two.Levels.Count);
        Assert.Equal(one.Exprs.Count, two.Exprs.Count);
        Assert.Equal(one.Declarations.Count, two.Declarations.Count);
        for (int i = 0; i < one.Names.Count; i++)
        {
            var id = new NameId(i);
            Assert.Equal(one.Names.Format(id), two.Names.Format(id));
            bool d1 = one.Names.TryDecompose(id, out NameId p1, out string? s1, out long n1);
            bool d2 = two.Names.TryDecompose(id, out NameId p2, out string? s2, out long n2);
            Assert.Equal((d1, p1, s1, n1), (d2, p2, s2, n2));
        }
        for (uint i = 0; i < (uint)one.Exprs.Count; i++)
        {
            var id = new ExprId(i);
            ExprKind kind = one.Exprs.Kind(id);
            Assert.Equal(kind, two.Exprs.Kind(id));
            Assert.Equal(one.Exprs.SupportMask(id), two.Exprs.SupportMask(id));
            Assert.Equal(one.Exprs.UsesBVar0(id), two.Exprs.UsesBVar0(id));
            Assert.Equal(one.Exprs.LooseBVars(id), two.Exprs.LooseBVars(id));
            Assert.Equal(one.Exprs.Flags(id), two.Exprs.Flags(id));
            switch (kind)
            {
                case ExprKind.App:
                    Assert.Equal((one.Exprs.AppFn(id), one.Exprs.AppArg(id)), (two.Exprs.AppFn(id), two.Exprs.AppArg(id)));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    Assert.Equal(
                        (one.Exprs.BindingDomain(id), one.Exprs.BindingBody(id), one.Exprs.Binder(id), one.Exprs.BinderName(id)),
                        (two.Exprs.BindingDomain(id), two.Exprs.BindingBody(id), two.Exprs.Binder(id), two.Exprs.BinderName(id)));
                    break;
                case ExprKind.LetE:
                    Assert.Equal(
                        (one.Exprs.LetType(id), one.Exprs.LetValue(id), one.Exprs.LetBody(id), one.Exprs.BinderName(id)),
                        (two.Exprs.LetType(id), two.Exprs.LetValue(id), two.Exprs.LetBody(id), two.Exprs.BinderName(id)));
                    break;
                case ExprKind.Proj:
                    Assert.Equal(
                        (one.Exprs.ProjStruct(id), one.Exprs.ProjIndex(id), one.Exprs.ProjExpr(id)),
                        (two.Exprs.ProjStruct(id), two.Exprs.ProjIndex(id), two.Exprs.ProjExpr(id)));
                    break;
                case ExprKind.Const:
                    Assert.Equal(one.Exprs.ConstName(id), two.Exprs.ConstName(id));
                    Assert.Equal(one.Exprs.ConstLevels(id).ToArray(), two.Exprs.ConstLevels(id).ToArray());
                    break;
                case ExprKind.Sort:
                    Assert.Equal(one.Exprs.SortLevel(id), two.Exprs.SortLevel(id));
                    break;
                case ExprKind.BVar:
                    Assert.Equal(one.Exprs.BVarIndex(id), two.Exprs.BVarIndex(id));
                    break;
            }
        }
        for (int i = 0; i < one.Declarations.Count; i++)
        {
            ExportedDeclaration d1 = one.Declarations[i];
            ExportedDeclaration d2 = two.Declarations[i];
            Assert.Equal(d1.GetType(), d2.GetType());
            if (d1 is ExportedTheorem t1 && d2 is ExportedTheorem t2)
            {
                Assert.Equal((t1.Name, t1.Type, t1.Value), (t2.Name, t2.Type, t2.Value));
                Assert.Equal(t1.LevelParams, t2.LevelParams);
                Assert.Equal(t1.All, t2.All);
            }
            else if (d1 is ExportedDefinition f1 && d2 is ExportedDefinition f2)
            {
                Assert.Equal((f1.Name, f1.Type, f1.Value, f1.Hints, f1.Safety), (f2.Name, f2.Type, f2.Value, f2.Hints, f2.Safety));
                Assert.Equal(f1.LevelParams, f2.LevelParams);
                Assert.Equal(f1.All, f2.All);
            }
        }
    }

    private static byte[] Bytes(IEnumerable<string> lines) => Encoding.UTF8.GetBytes(string.Join('\n', lines) + "\n");

#if DIESIS_V5
    [Fact]
    public void NameTable_utf8_slab_deduplicates_across_string_and_bytes_and_handles_slabs_and_surrogates()
    {
        var names = new NameTable();
        string[] samples = ["", "a", "Nat", "add_comm", "α", "β₁", "日本語", "a😀b", new string('x', 300)];
        foreach (string s in samples)
        {
            byte[] utf8 = Encoding.UTF8.GetBytes(s);
            NameId fromBytes = names.StrUtf8(NameId.Anonymous, utf8);
            NameId fromStr = names.Str(NameId.Anonymous, s);
            Assert.Equal(fromBytes, fromStr);
            Assert.True(names.TryDecompose(fromBytes, out NameId pre, out string? dec, out long num));
            Assert.Equal(NameId.Anonymous, pre);
            Assert.Equal(s, dec);
            Assert.Equal(0L, num);
            Assert.Equal(s, names.Format(fromBytes));
        }

        // Cross multiple 256 KiB slab chunks and verify every entry still round-trips.
        var ids = new List<(NameId Id, string Text)>();
        NameId root = names.Str(NameId.Anonymous, "Root");
        string payload = new('p', 400);
        for (int i = 0; i < 800; i++)
        {
            string s = $"{payload}_{i}";
            NameId id = names.StrUtf8(root, Encoding.UTF8.GetBytes(s));
            Assert.Equal(id, names.Str(root, s));
            ids.Add((id, s));
        }
        foreach ((NameId id, string text) in ids)
        {
            Assert.True(names.TryDecompose(id, out NameId p, out string? dec, out _));
            Assert.Equal(root, p);
            Assert.Equal(text, dec);
            Assert.Equal("Root." + text, names.Format(id));
        }

        // Oversized UTF-8 component (> 256 KiB slab size) goes to _extraStrings and still deduplicates.
        string huge = new('h', 300_000);
        NameId hugeBytes = names.StrUtf8(root, Encoding.UTF8.GetBytes(huge));
        NameId hugeStr = names.Str(root, huge);
        Assert.Equal(hugeBytes, hugeStr);
        Assert.True(names.TryDecompose(hugeBytes, out NameId hp, out string? hd, out _));
        Assert.Equal(root, hp);
        Assert.Equal(huge, hd);
        Assert.Equal("Root." + huge, names.Format(hugeBytes));

        // Unpaired UTF-16 surrogate stays distinct and round-trips via _extraStrings.
        const string unpaired = "bad\uD800surrogate";
        NameId u1 = names.Str(root, unpaired);
        NameId u2 = names.Str(root, unpaired);
        Assert.Equal(u1, u2);
        Assert.True(names.TryDecompose(u1, out NameId up, out string? ud, out _));
        Assert.Equal(root, up);
        Assert.Equal(unpaired, ud);
        Assert.Equal("Root." + unpaired, names.Format(u1));

        // Numeric components coexist without colliding with string components.
        NameId n1 = names.Num(root, 42);
        NameId s42 = names.StrUtf8(root, "42"u8);
        Assert.NotEqual(n1, s42);
        Assert.Equal(n1, names.Num(root, 42));
        Assert.True(names.TryDecompose(n1, out NameId np, out string? ns, out long nv));
        Assert.Equal((root, (string?)null, 42L), (np, ns, nv));
        Assert.Equal("Root.42", names.Format(n1));
    }

    [Fact]
    public void NameTable_ExpectNames_preallocation_preserves_lookup_and_growth()
    {
        var names = new NameTable();
        names.ExpectNames(500);
        NameId a = names.StrUtf8(NameId.Anonymous, "alpha"u8);
        for (int i = 0; i < 600; i++)
        {
            NameId id = names.StrUtf8(a, Encoding.UTF8.GetBytes("k" + i));
            Assert.Equal(id, names.Str(a, "k" + i));
        }
        Assert.Equal("alpha.k599", names.Format(names.Str(a, "k599")));
    }

    [Theory]
    [InlineData(1 << 18, (1 << 18) + 200)]       // exact 1 full block + tail
    [InlineData(1 << 18, (2 << 18) + 123)]       // underestimate (extra full block)
    [InlineData(2 << 18, (1 << 18) + 77)]        // overestimate (1 full block + tail)
    [InlineData(2 << 18, 500)]                   // overestimate (0 full blocks, tail only)
    public void Contiguous_bulk_load_handles_exact_under_and_over_estimates(int expectedNodes, int actualNodes)
    {
        var levels = new LevelArena();
        var a = new ExprArena(levels, blockShift: 18);
        a.BeginBulkLoad(expectedNodes);
        for (int i = 0; i < actualNodes; i++)
        {
            uint v = (i & 31) == 31 ? 15u + (uint)(i % 20) : (uint)(i % 11);
            ExprId id = i < 40 ? a.BVar(v) : a.AppendAppBulk(new ExprId((uint)(i - 1)), new ExprId((uint)(i % 40)));
            Assert.Equal((uint)i, id.Value);
        }
        a.EndBulkLoad();

        bool hasFullBlock = actualNodes >= (1 << 18);
        Assert.Equal(hasFullBlock, a.CompactLoadedBlocks());
        Assert.False(a.CompactLoadedBlocks());

        // Verify sampled nodes, support masks, fork reads, and rollback across block boundary.
        a.Freeze();
        ExprArena fork = a.Fork(levels.Fork());
        foreach (int idx in new[] { 0, 1, 31, 39, 40, actualNodes / 2, actualNodes - 1 })
        {
            var id = new ExprId((uint)idx);
            Assert.Equal(a.Kind(id), fork.Kind(id));
            Assert.Equal(a.SupportMask(id), fork.SupportMask(id));
            Assert.Equal(a.UsesBVar0(id), fork.UsesBVar0(id));
        }
        a.Thaw();

        // Explicit rollback into the loaded prefix restores writable blocks cleanly.
        int keep = Math.Min(actualNodes, (1 << 18) - 50);
        if (keep < actualNodes)
        {
            a.RollbackTo(new ExprArena.ArenaMark(keep, 0, 1, 0));
            Assert.Equal(keep, a.Count);
            ExprId added = a.BVar(21);
            Assert.Equal((uint)keep, added.Value);
            Assert.Equal(1u << 21, a.SupportMask(added));
        }
    }

    [Fact]
    public void Bulk_const_level_cache_tracks_level_param_flags_across_arities_and_rollback()
    {
        var lv = new LevelArena();
        var names = new NameTable();
        NameId u = names.FromParts("u");
        NameId c = names.FromParts("c");
        LevelId zero = LevelArena.Zero;
        LevelId one = lv.Succ(zero);
        LevelId param = lv.Param(u);

        var a = new ExprArena(lv);
        a.BeginBulkLoad();
        ExprId c1 = a.AppendConstBulk(c, [zero, one, zero]);
        ExprId c2 = a.AppendConstBulk(c, [zero, one, param]);
        ExprId c3 = a.AppendConstBulk(c, [zero, one, zero]);
        ExprId c4 = a.AppendConstBulk(c, [zero, one, param]);
        ExprId c5 = a.AppendConstBulk(c, [zero, one, zero, param]);
        Assert.Equal(ExprTraits.None, a.Flags(c1));
        Assert.Equal(ExprTraits.HasLevelParam, a.Flags(c2));
        Assert.Equal(ExprTraits.None, a.Flags(c3));
        Assert.Equal(ExprTraits.HasLevelParam, a.Flags(c4));
        Assert.Equal(ExprTraits.HasLevelParam, a.Flags(c5));

        a.RollbackTo(new ExprArena.ArenaMark(0, 0, 1, 0));
        ExprId after = a.AppendConstBulk(c, [zero, one, param]);
        a.EndBulkLoad();
        Assert.Equal(ExprTraits.HasLevelParam, a.Flags(after));
    }
#endif

    [Fact]
    public void Extended_run_covers_overflow_support_let_proj_sort_multilevel_const_strictImplicit_and_decls()
    {
        var lines = new List<string> { Header };
        for (int i = 1; i <= 30; i++)
            lines.Add("{\"in\":" + i + ",\"str\":{\"pre\":0,\"str\":\"n" + i + "\"}}");
        for (int i = 31; i <= 130; i++)
            lines.Add("{\"in\":" + i + ",\"num\":{\"i\":" + i + ",\"pre\":1}}");

        // Levels 1..18 (mix of concrete and param).
        lines.Add("""{"il":1,"param":1}""");
        for (int l = 2; l <= 18; l++)
            lines.Add("{\"il\":" + l + ",\"succ\":" + (l - 1) + "}");

        // BVars 0..35 (covers inline 0..10, overflow 11..30, and wide >= 31).
        int ie = 0;
        for (int v = 0; v <= 35; v++)
            lines.Add("{\"bvar\":" + v + ",\"ie\":" + (ie++) + "}");

        // Mix of sort, const (0, 1, 2, 3, 4, 16, 17 levels), app (inline & overflow),
        // lam & forallE (all 4 binder infos including strictImplicit, inline & overflow),
        // letE (nondep false & true, named & anonymous, inline & overflow), proj (inline & overflow),
        // and declarations (thm & def with abbrev, opaque, regular, 0..17 levelParams),
        // crossing 99->100, 199->200, 999->1000, 1999->2000 carry boundaries!
        lines.Add("{\"ie\":" + (ie++) + ",\"sort\":0}");
        lines.Add("{\"ie\":" + (ie++) + ",\"sort\":1}");
        int sortProp = ie - 2;
        int sortParam = ie - 1;

        foreach (int k in new[] { 0, 1, 2, 3, 4, 8, 16, 17 })
        {
            var us = new List<string>();
            for (int j = 0; j < k; j++) us.Add((j % 18 + 1).ToString());
            lines.Add("{\"const\":{\"name\":2,\"us\":[" + string.Join(',', us) + "]},\"ie\":" + (ie++) + "}");
        }

        string[] binders = ["default", "implicit", "instImplicit", "strictImplicit"];
        var rng = new Random(144);
        while (ie < 2150)
        {
            int kind = ie % 13;
            int childA = rng.Next(3) == 0 ? 11 + rng.Next(25) : rng.Next(ie);
            int childB = rng.Next(3) == 0 ? rng.Next(36) : rng.Next(ie);
            if (kind is 0 or 1 or 2 or 3 or 4 or 5)
            {
                lines.Add("{\"app\":{\"arg\":" + childB + ",\"fn\":" + childA + "},\"ie\":" + (ie++) + "}");
            }
            else if (kind == 6)
            {
                string bi = binders[ie & 3];
                lines.Add("{\"forallE\":{\"binderInfo\":\"" + bi + "\",\"body\":" + childB + ",\"name\":" + (1 + ie % 30) + ",\"type\":" + childA + "},\"ie\":" + (ie++) + "}");
            }
            else if (kind == 7)
            {
                string bi = binders[ie & 3];
                lines.Add("{\"ie\":" + (ie++) + ",\"lam\":{\"binderInfo\":\"" + bi + "\",\"body\":" + childB + ",\"name\":" + (1 + ie % 30) + ",\"type\":" + childA + "}}");
            }
            else if (kind == 8)
            {
                string nondep = (ie & 1) == 0 ? "false" : "true";
                int nm = (ie & 2) == 0 ? 0 : (1 + ie % 30);
                lines.Add("{\"ie\":" + (ie++) + ",\"letE\":{\"body\":" + childB + ",\"name\":" + nm + ",\"nondep\":" + nondep + ",\"type\":" + childA + ",\"value\":" + rng.Next(ie - 1) + "}}");
            }
            else if (kind == 9)
            {
                lines.Add("{\"ie\":" + (ie++) + ",\"proj\":{\"idx\":" + (ie % 5) + ",\"struct\":" + childA + ",\"typeName\":" + (1 + ie % 30) + "}}");
            }
            else if (kind == 10)
            {
                lines.Add("{\"ie\":" + (ie++) + ",\"sort\":" + (ie % 18) + "}");
            }
            else if (kind == 11)
            {
                int lvCnt = ie % 5;
                var us = new List<string>();
                for (int j = 0; j < lvCnt; j++) us.Add((j + 1).ToString());
                lines.Add("{\"const\":{\"name\":" + (1 + ie % 30) + ",\"us\":[" + string.Join(',', us) + "]},\"ie\":" + (ie++) + "}");
            }
            else
            {
                // Interleave declarations (thm and def with all hint kinds).
                int nameIdx = 1 + (ie % 30);
                int lpCnt = ie % 4;
                var lps = new List<string>();
                for (int j = 0; j < lpCnt; j++) lps.Add((1 + j).ToString());
                string lpText = string.Join(',', lps);
                if ((ie & 1) == 0)
                {
                    lines.Add("{\"thm\":{\"all\":[" + nameIdx + "],\"levelParams\":[" + lpText + "],\"name\":" + nameIdx + ",\"type\":" + sortProp + ",\"value\":" + sortParam + "}}");
                }
                else
                {
                    string hint = (ie % 3) switch
                    {
                        0 => "\"abbrev\"",
                        1 => "\"opaque\"",
                        _ => "{\"regular\":" + (ie % 17) + "}",
                    };
                    lines.Add("{\"def\":{\"all\":[" + nameIdx + "],\"hints\":" + hint + ",\"levelParams\":[" + lpText + "],\"name\":" + nameIdx + ",\"safety\":\"safe\",\"type\":" + sortProp + ",\"value\":" + sortParam + "}}");
                }
                lines.Add("{\"app\":{\"arg\":" + childB + ",\"fn\":" + childA + "},\"ie\":" + (ie++) + "}");
            }
        }

        byte[] data = Bytes(lines);
        Assert.Null(AssertSame(data).Code);
        Assert.Null(AssertSame(data, chunk: 137).Code);
        Assert.Null(AssertSame(data, chunk: 1024).Code);
    }

    public static IEnumerable<object[]> MalformedExtendedLines()
    {
        // letE malformed / fallback cases
        yield return ["""{"ie":{0},"letE":{"body":0,"name":1,"nondep":false,"type":0,"value":99999}}"""];
        yield return ["""{"ie":{0},"letE":{"body":0,"name":99999,"nondep":false,"type":0,"value":0}}"""];
        yield return ["""{"ie":{0},"letE":{"body":0,"name":1,"nondep":maybe,"type":0,"value":0}}"""];
        yield return ["""{"ie":{0},"letE":{"body":01,"name":1,"nondep":false,"type":0,"value":0}}"""];
        yield return ["""{"ie":{0},"letE":{"body":0,"name":1,"type":0,"value":0}}"""];
        yield return ["""{"ie":{0},"letE":{"body":0,"name":1,"nondep":false,"type":0,"value":0},"x":1}"""];
        // proj malformed / fallback cases
        yield return ["""{"ie":{0},"proj":{"idx":0,"struct":99999,"typeName":1}}"""];
        yield return ["""{"ie":{0},"proj":{"idx":0,"struct":0,"typeName":99999}}"""];
        yield return ["""{"ie":{0},"proj":{"idx":01,"struct":0,"typeName":1}}"""];
        yield return ["""{"ie":{0},"proj":{"idx":0,"struct":0,"typeName":1},"x":1}"""];
        // sort malformed / fallback cases
        yield return ["""{"ie":{0},"sort":99999}"""];
        yield return ["""{"ie":{0},"sort":01}"""];
        // const multi-level malformed / fallback cases
        yield return ["""{"const":{"name":1,"us":[0,1,99999]},"ie":{0}}"""];
        yield return ["""{"const":{"name":1,"us":[0,01,0]},"ie":{0}}"""];
        yield return ["""{"const":{"name":99999,"us":[0,1,0]},"ie":{0}}"""];
        // decl malformed / fallback cases
        yield return ["""{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"unsafe","type":0,"value":0}}"""];
        yield return ["""{"def":{"all":[1],"hints":"unknown","levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}"""];
        yield return ["""{"def":{"all":[99999],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}"""];
        yield return ["""{"thm":{"all":[1],"levelParams":[99999],"name":1,"type":0,"value":0}}"""];
        yield return ["""{"thm":{"all":[1],"levelParams":[],"name":1,"type":99999,"value":0}}"""];
        yield return ["""{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":99999}}"""];
        yield return ["""{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0},"extra":1}"""];
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Application_headers_preserve_the_head_traits_and_captures(bool forwardReference)
    {
        var lines = new List<string>
        {
            Header,
            """{"in":1,"str":{"pre":0,"str":"u"}}""",
            """{"il":1,"param":1}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"lam":{"binderInfo":"implicit","body":0,"name":1,"type":0}}""",
            """{"bvar":0,"ie":2}""",
            """{"bvar":10,"ie":3}""",
            """{"bvar":11,"ie":4}""",
            """{"bvar":30,"ie":5}""",
            """{"bvar":31,"ie":6}""",
            """{"bvar":65,"ie":7}""",
        };
        for (int i = 8; i < 256; i++)
        {
            int fn = i % 8 == 0 ? 1 : i - 1;
            int arg = i % 8;
            if (forwardReference && i == 200) arg = i;
            lines.Add($$$"""{"app":{"arg":{{{arg}}},"fn":{{{fn}}}},"ie":{{{i}}}}""");
        }
        byte[] input = Bytes(lines);
        Outcome general = AssertSame(input);
        if (forwardReference)
        {
            Assert.NotNull(general.Code);
            return;
        }
        ExprArena arena = Run(input, Options(plain: true)).File!.Exprs;
        for (uint i = 8; i < 256; i++)
        {
            var id = new ExprId(i);
            Assert.Equal(new ExprId(1), arena.AppHead(id));
            Assert.Equal(BinderInfo.Default, arena[id].Binder);
            Assert.Equal(ExprTraits.HasLevelParam, arena.Flags(id));
            Assert.Equal(general.File!.Exprs[id].Flags, arena[id].Flags);
        }
    }

    // Long application runs enter through a separate loop that advances the index tail by
    // its last two digits. Break them at every kind of boundary it stops at: hundreds and
    // thousands carries, a valid line in another layout, a forward reference, an interleaved
    // binder and children whose support is stored out of line.
    [Theory]
    [InlineData(0)]
    [InlineData(37)]
    [InlineData(99)]
    [InlineData(100)]
    [InlineData(999)]
    [InlineData(1000)]
    [InlineData(1234)]
    public void Long_application_runs_match_general_reader_across_carries_and_breaks(int breakAt)
    {
        var lines = new List<string>
        {
            Header,
            """{"in":1,"str":{"pre":0,"str":"a"}}""",
            """{"il":1,"succ":0}""",
            """{"bvar":0,"ie":0}""",
            """{"bvar":15,"ie":1}""",
        };
        for (int ie = 2; ie < 1500; ie++)
        {
            if (ie == breakAt && breakAt == 1234)
                lines.Add("{\"app\":{\"arg\":" + (ie + 1) + ",\"fn\":0},\"ie\":" + ie + "}");
            else if (ie == breakAt)
                lines.Add("{\"app\":{\"fn\":0,\"arg\":" + (ie - 1) + "},\"ie\":" + ie + "}");
            else if (ie % 97 == 0)
                lines.Add("{\"forallE\":{\"binderInfo\":\"default\",\"body\":" + (ie - 1) + ",\"name\":1,\"type\":0},\"ie\":" + ie + "}");
            else
                lines.Add("{\"app\":{\"arg\":" + (ie % 3 == 0 ? 1 : ie - 1) + ",\"fn\":" + (ie / 2) + "},\"ie\":" + ie + "}");
        }
        AssertSame(Bytes(lines));
        AssertSame(Bytes(lines), chunk: 4096);
    }

    [Theory]
    [MemberData(nameof(MalformedExtendedLines))]
    public void Malformed_extended_records_match_general_reader_at_carry_boundaries(string template)
    {
        foreach (int position in new[] { 98, 99, 100, 199, 200 })
        {
            var lines = new List<string>
            {
                Header,
                """{"in":1,"str":{"pre":0,"str":"a"}}""",
                """{"il":1,"succ":0}""",
                """{"bvar":0,"ie":0}""",
                """{"bvar":15,"ie":1}""",
            };
            for (int ie = 2; ie < position; ie++)
                lines.Add("{\"app\":{\"arg\":1,\"fn\":0},\"ie\":" + ie + "}");
            lines.Add(template.Replace("{0}", position.ToString()));
            for (int k = 1; k <= 5; k++)
                lines.Add("{\"app\":{\"arg\":0,\"fn\":0},\"ie\":" + (position + k) + "}");
            AssertSame(Bytes(lines));
        }
    }

    [Fact]
    public void Closed_and_polymorphic_sort_domains_check_soundly()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true };

        NameId u = names.FromParts("u");
        NameId fProp = names.FromParts("fProp");
        NameId fType = names.FromParts("fType");
        NameId fPoly = names.FromParts("fPoly");
        NameId aProp = names.FromParts("aProp");
        NameId aType = names.FromParts("aType");

        ExprId prop = arena.Sort(LevelArena.Zero);
        ExprId type0 = arena.Sort(levels.Succ(LevelArena.Zero));
        ExprId sortU = arena.Sort(levels.Param(u));

        // fProp : Prop -> Prop; fType : Type -> Prop; fPoly.{u} : Sort u -> Prop
        tc.AddDeclaration(ConstantKind.Axiom, fProp, [], arena.Forall(NameId.Anonymous, prop, prop), null);
        tc.AddDeclaration(ConstantKind.Axiom, fType, [], arena.Forall(NameId.Anonymous, type0, prop), null);
        tc.AddDeclaration(ConstantKind.Axiom, fPoly, [u], arena.Forall(NameId.Anonymous, sortU, prop), null);
        tc.AddDeclaration(ConstantKind.Axiom, aProp, [], prop, null);
        tc.AddDeclaration(ConstantKind.Axiom, aType, [], type0, null);

        ExprId cFProp = arena.Const(fProp, []);
        ExprId cFType = arena.Const(fType, []);
        ExprId cFPoly0 = arena.Const(fPoly, [LevelArena.Zero]);
        ExprId cFPoly1 = arena.Const(fPoly, [levels.Succ(LevelArena.Zero)]);
        ExprId cAProp = arena.Const(aProp, []);
        ExprId cAType = arena.Const(aType, []);

        // Matching sorts accept.
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("ok1"), [], prop, arena.App(cFProp, cAProp));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("ok2"), [], prop, arena.App(cFType, cAType));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("ok3"), [], prop, arena.App(cFPoly0, cAProp));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("ok4"), [], prop, arena.App(cFPoly1, cAType));

        // Mismatched sorts must reject (Prop vs Type in both directions, closed & polymorphic).
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("bad1"), [], prop, arena.App(cFProp, cAType)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("bad2"), [], prop, arena.App(cFType, cAProp)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("bad3"), [], prop, arena.App(cFPoly0, cAType)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("bad4"), [], prop, arena.App(cFPoly1, cAProp)));
    }
}
