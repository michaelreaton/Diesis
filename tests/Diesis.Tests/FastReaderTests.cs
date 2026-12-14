using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Equivalence and boundary tests for the inline 12-bit loose-bvar support mask in
/// <see cref="ExprArena"/>, non-interning bulk loading (<see cref="ExportReaderOptions.InternLoadedNodes"/>),
/// single-pass sequential scanning, and multi-worker chunk decoding
/// (<see cref="ExportReaderOptions.DecodeWorkers"/>).
/// </summary>
public sealed class FastReaderTests
{
    private const string Header = ReaderTests.Header;

    // ---- inline 12-bit support mask & overflow --------------------------

    [Fact]
    public void Inline_support_mask_matches_exact_bvar_positions_and_preserves_public_flags()
    {
        var lv = new LevelArena();
        var a = new ExprArena(lv);
        var names = new NameTable();
        NameId x = names.FromParts("x");
        ExprId sort0 = a.Sort(LevelArena.Zero);

        // Inline range: bvars 0..10 fit directly in Node.Flags bits 4..14 without allocating _supportBlocks.
        for (int i = 0; i <= 10; i++)
        {
            ExprId bv = a.BVar((uint)i);
            Assert.Equal(1u << i, a.SupportMask(bv));
            Assert.Equal(i == 0, a.UsesBVar0(bv));
            Assert.Equal(ExprTraits.None, a.Flags(bv));
        }

        // Combined inline mask: App(BVar(0), BVar(10)) has bits 0 and 10 set, and UsesBVar0 == true.
        ExprId app010 = a.App(a.BVar(0), a.BVar(10));
        Assert.Equal((1u << 0) | (1u << 10), a.SupportMask(app010));
        Assert.True(a.UsesBVar0(app010));
        Assert.Equal(ExprTraits.None, a.Flags(app010));

        // Binder shifts mask right by 1: Lam(_, Sort 0, App(BVar(0), BVar(10))) uses only BVar(9).
        ExprId lamShifted = a.Lam(x, sort0, app010);
        Assert.Equal(1u << 9, a.SupportMask(lamShifted));
        Assert.False(a.UsesBVar0(lamShifted));

        // Overflow range: bvars 11..30 spill into _supportBlocks (32-bit exact mask).
        ExprId bv15 = a.BVar(15);
        Assert.Equal(1u << 15, a.SupportMask(bv15));
        Assert.False(a.UsesBVar0(bv15));
        Assert.Equal(ExprTraits.None, a.Flags(bv15));

        ExprId app0And15 = a.App(a.BVar(0), bv15);
        Assert.Equal((1u << 0) | (1u << 15), a.SupportMask(app0And15));
        Assert.True(a.UsesBVar0(app0And15));

        // Wide range: bvar >= 31 sets SupportWideBit (bit 31) AND conservatively sets UsesBVar0 == true
        // so nested binders shifting bvar >= 31 down to 0 can never falsely drop an argument.
        ExprId bv35 = a.BVar(35);
        Assert.NotEqual(0u, a.SupportMask(bv35) & ExprArena.SupportWideBit);
        Assert.True(a.UsesBVar0(bv35));
        Assert.Equal(ExprTraits.None, a.Flags(bv35));

        // Shifting under a binder must keep SupportWideBit set and UsesBVar0 conservatively true.
        ExprId wrapped = a.Lam(x, sort0, bv35);
        Assert.NotEqual(0u, a.SupportMask(wrapped) & ExprArena.SupportWideBit);
        Assert.True(a.UsesBVar0(wrapped));
    }

    // ---- non-interning bulk load & structural equality ------------------

    [Fact]
    public void Bulk_load_without_interning_preserves_structural_equality_and_support_masks()
    {
        var lv = new LevelArena();
        var a = new ExprArena(lv);
        var names = new NameTable();
        NameId f = names.FromParts("f");
        NameId x = names.FromParts("x");

        a.BeginBulkLoad();
        ExprId c1 = a.AppendConstBulk(f, ReadOnlySpan<LevelId>.Empty);
        ExprId c2 = a.AppendConstBulk(f, ReadOnlySpan<LevelId>.Empty);
        ExprId bv0 = a.BVar(0);
        ExprId bv12 = a.BVar(12);
        ExprId app1 = a.AppendAppBulk(c1, bv0);
        ExprId app2 = a.AppendAppBulk(c2, bv0);
        ExprId appWide = a.AppendAppBulk(c1, bv12);
        ExprId lam1 = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, x, c1, app1);
        ExprId lam2 = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, x, c2, app2);
        a.EndBulkLoad();

        // Bulk-loaded duplicates occupy distinct ExprIds but compare structurally equal.
        Assert.NotEqual(c1, c2);
        Assert.True(a.SameLeaf(c1, c2));
        Assert.True(a.StructurallyEqual(app1, app2));
        Assert.True(a.StructurallyEqual(lam1, lam2));
        Assert.False(a.StructurallyEqual(app1, appWide));

        // Support masks computed during bulk load match normal arena invariants.
        Assert.Equal(1u, a.SupportMask(app1));
        Assert.True(a.UsesBVar0(app1));
        Assert.Equal(1u << 12, a.SupportMask(appWide));
        Assert.False(a.UsesBVar0(appWide));
        Assert.Equal(0u, a.SupportMask(lam1));
        Assert.False(a.UsesBVar0(lam1));
    }

    // ---- single-pass sequential & parallel chunk reader equivalence -----

    private static string BuildSampleExport(int extraApps)
    {
        var sb = new StringBuilder();
        sb.AppendLine(Header);
        sb.AppendLine("""{"in":1,"str":{"pre":0,"str":"T"}}""");
        sb.AppendLine("""{"in":2,"str":{"pre":0,"str":"f"}}""");
        sb.AppendLine("""{"in":3,"str":{"pre":0,"str":"x"}}""");
        sb.AppendLine("""{"in":4,"str":{"pre":0,"str":"d"}}""");
        sb.AppendLine("""{"in":5,"num":{"i":7,"pre":4}}""");
        sb.AppendLine("""{"il":1,"succ":0}""");
        sb.AppendLine("""{"ie":0,"sort":1}""");
        sb.AppendLine("""{"const":{"name":1,"us":[]},"ie":1}""");
        sb.AppendLine("""{"bvar":0,"ie":2}""");
        sb.AppendLine("""{"forallE":{"binderInfo":"default","body":1,"name":3,"type":1},"ie":3}""");
        sb.AppendLine("""{"ie":4,"lam":{"binderInfo":"implicit","body":2,"name":3,"type":1}}""");
        sb.AppendLine("""{"const":{"name":2,"us":[]},"ie":5}""");
        sb.AppendLine("""{"app":{"arg":2,"fn":5},"ie":6}""");
        int nextIe = 7;
        for (int i = 0; i < extraApps; i++)
        {
            sb.Append("{\"app\":{\"arg\":2,\"fn\":");
            sb.Append(nextIe - 1);
            sb.Append("},\"ie\":");
            sb.Append(nextIe);
            sb.AppendLine("}");
            nextIe++;
        }
        sb.AppendLine("""{"axiom":{"levelParams":[],"name":1,"type":0}}""");
        sb.AppendLine("""{"axiom":{"levelParams":[],"name":2,"type":3}}""");
        sb.AppendLine("""{"def":{"all":[5],"hints":"abbrev","levelParams":[],"name":5,"safety":"safe","type":3,"value":4}}""");
        return sb.ToString();
    }

    [Fact]
    public void Sequential_fast_path_and_parallel_chunk_decoder_match_general_json_reader()
    {
        // > 2 MiB so ReadDecodedParallel exercises multiple chunks across worker threads.
        string text = BuildSampleExport(extraApps: 75_000);
        byte[] bytes = Encoding.UTF8.GetBytes(text);

        ExportFile reference = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = false, DecodeAhead = false, InternLoadedNodes = true })
            .Read(new MemoryStream(bytes));

        ExportFile seqFast = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = false, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes));

        ExportFile parFast = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = true, DecodeWorkers = 4, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes));

        Assert.Equal(reference.Names.Count, seqFast.Names.Count);
        Assert.Equal(reference.Names.Count, parFast.Names.Count);
        Assert.Equal(reference.Levels.Count, seqFast.Levels.Count);
        Assert.Equal(reference.Levels.Count, parFast.Levels.Count);
        Assert.Equal(reference.Declarations.Count, seqFast.Declarations.Count);
        Assert.Equal(reference.Declarations.Count, parFast.Declarations.Count);

        // Verify both fast-loaded files type-check identically to the reference.
        foreach (ExportFile file in new[] { reference, seqFast, parFast })
        {
            var env = new Env();
            var tc = new TypeChecker(env, file.Exprs);
            foreach (ExportedDeclaration decl in file.Declarations)
            {
                switch (decl)
                {
                    case ExportedAxiom ax:
                        tc.AddDeclaration(ConstantKind.Axiom, ax.Name, ax.LevelParams, ax.Type, null);
                        break;
                    case ExportedDefinition def:
                        tc.AddDeclaration(ConstantKind.Definition, def.Name, def.LevelParams, def.Type, def.Value);
                        break;
                }
            }
            Assert.Equal(3, env.Count);
        }
    }

    [Theory]
    [InlineData("""{"app":{"arg":99,"fn":0},"ie":1}""", ExportErrorCode.ForwardReference)]
    [InlineData("""{"app":{"arg":0,"fn":0},"ie":0}""", ExportErrorCode.DuplicateIndex)]
    [InlineData("""{"ie":1,"lam":{"binderInfo":"bogus","body":0,"name":0,"type":0}}""", ExportErrorCode.InvalidEnumValue)]
    public void Sequential_fast_path_and_parallel_decoder_preserve_error_codes(string badLine, ExportErrorCode expectedCode)
    {
        string text = Header + "\n"
            + """{"ie":0,"sort":0}""" + "\n"
            + badLine + "\n";
        byte[] bytes = Encoding.UTF8.GetBytes(text);

        var exRef = Assert.Throws<ExportFormatException>(() => new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = false, DecodeAhead = false })
            .Read(new MemoryStream(bytes)));
        var exSeq = Assert.Throws<ExportFormatException>(() => new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = false, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes)));
        var exPar = Assert.Throws<ExportFormatException>(() => new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = true, DecodeWorkers = 2, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes)));

        Assert.Equal(expectedCode, exRef.Code);
        Assert.Equal(expectedCode, exSeq.Code);
        Assert.Equal(expectedCode, exPar.Code);
    }

    [Fact]
    public void Small_read_chunk_buffer_matches_default_buffer_on_sequential_and_parallel_readers()
    {
        // Exercise 64-byte initial chunks across hundreds of line boundaries and lines longer
        // than the initial chunk size (buffer doubling) on both sequential and parallel readers.
        string text = BuildSampleExport(extraApps: 2_000);
        byte[] bytes = Encoding.UTF8.GetBytes(text);

        ExportFile reference = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = false, DecodeAhead = false, InternLoadedNodes = true })
            .Read(new MemoryStream(bytes));

        ExportFile seqTiny = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = false, InternLoadedNodes = false, ReadChunkBytes = 64 })
            .Read(new MemoryStream(bytes));

        ExportFile parTiny = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = true, DecodeWorkers = 3, InternLoadedNodes = false, ReadChunkBytes = 64 })
            .Read(new MemoryStream(bytes));

        Assert.Equal(reference.Names.Count, seqTiny.Names.Count);
        Assert.Equal(reference.Names.Count, parTiny.Names.Count);
        Assert.Equal(reference.Exprs.Count, seqTiny.Exprs.Count);
        Assert.Equal(reference.Exprs.Count, parTiny.Exprs.Count);
        Assert.Equal(reference.Declarations.Count, seqTiny.Declarations.Count);
        Assert.Equal(reference.Declarations.Count, parTiny.Declarations.Count);
    }
}
