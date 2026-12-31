// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The rest of the writer's layout read directly: let terms, universe levels, names and
/// literals whose text is not ASCII, definitions with the opaque hint and inductive
/// declarations in both the 3.1 and the 3.2 layout. A line is taken only when the general
/// reader would read the same record from it; what is read, and every error, must be the same
/// on every reading path.
/// </summary>
public sealed class ReaderDirectRecordTests
{
    private const string Header = ReaderTests.Header;

    private const string Header32 = ReaderTests.Header32;

    // ---- the reading paths -------------------------------------------------

    // Each group shares an arena discipline: an interning arena numbers a repeated term as
    // its first occurrence, a bulk-loaded one appends it again, so terms are compared only
    // within a group. The first of each group is the general reader alone.
    private static readonly (string Name, Func<bool, ExportReaderOptions> Options)[][] Groups =
    [
        [
            ("general", seq => new ExportReaderOptions { ReadPlainRecords = false, RequireSequentialIndices = seq }),
            ("lines", seq => new ExportReaderOptions { RequireSequentialIndices = seq }),
            ("ahead-one", seq => new ExportReaderOptions { DecodeAhead = true, DecodeWorkers = 1, RequireSequentialIndices = seq }),
        ],
        [
            ("general-bulk", seq => new ExportReaderOptions { ReadPlainRecords = false, InternLoadedNodes = false, RequireSequentialIndices = seq }),
            ("bulk", seq => new ExportReaderOptions { InternLoadedNodes = false, RequireSequentialIndices = seq }),
            ("bulk-tiny", seq => new ExportReaderOptions { InternLoadedNodes = false, ReadChunkBytes = 64, RequireSequentialIndices = seq }),
            ("ahead", seq => new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = true, DecodeWorkers = 2, RequireSequentialIndices = seq }),
        ],
    ];

    private static byte[] Bytes(IEnumerable<byte[]> lines)
    {
        var all = new List<byte>();
        foreach (byte[] line in lines)
        {
            all.AddRange(line);
            all.Add((byte)'\n');
        }
        return [.. all];
    }

    private static byte[] U(string line) => Encoding.UTF8.GetBytes(line);

    private static string Outcome(byte[] bytes, ExportReaderOptions options, out ExportReader reader)
    {
        reader = new ExportReader(options);
        try
        {
            return Dump(reader.Read(new MemoryStream(bytes)));
        }
        catch (ExportFormatException ex)
        {
            return $"error {ex.Code} line {ex.Line}: {ex.Message}";
        }
    }

    /// <summary>
    /// The outcome on the general reader with any index order allowed, after checking that
    /// every path gives the outcome of the general reader on the same arena and index rules,
    /// and that an error is the same error everywhere.
    /// </summary>
    private static string SameEverywhere(byte[] bytes, out long direct)
    {
        direct = -1;
        string? first = null;
        foreach (bool seq in new[] { false, true })
        {
            var outcomes = new List<string>();
            foreach (var group in Groups)
            {
                string? expected = null;
                foreach ((string name, Func<bool, ExportReaderOptions> options) in group)
                {
                    string actual = Outcome(bytes, options(seq), out ExportReader reader);
                    if (name.StartsWith("general", StringComparison.Ordinal)) Assert.Equal(0, reader.DirectRecords);
                    if (name == "lines" && !seq) direct = reader.DirectRecords;
                    expected ??= actual;
                    first ??= actual;
                    Assert.True(expected == actual, $"{name} (sequential {seq}) differs:\n{expected}\n---\n{actual}");
                }
                outcomes.Add(expected!);
            }
            var errors = outcomes.Where(o => o.StartsWith("error", StringComparison.Ordinal)).Distinct().ToList();
            Assert.True(errors.Count == 0 || (errors.Count == 1 && outcomes.All(o => o == errors[0])),
                $"the groups disagree (sequential {seq}):\n{string.Join("\n---\n", outcomes)}");
        }
        return first!;
    }

    // ---- a full description of what was read ---------------------------------

    private static string Dump(ExportFile f)
    {
        var b = new StringBuilder();
        b.AppendLine($"meta {f.Metadata}");
        for (int i = 0; i < f.Names.Count; i++) b.AppendLine($"name {i} {f.Names.Format(new NameId(i))}");
        for (int i = 0; i < f.Levels.Count; i++) b.AppendLine($"level {i} {f.Levels.Format(new LevelId(i), f.Names)}");
        ExprArena x = f.Exprs;
        for (uint i = 0; i < (uint)x.Count; i++)
        {
            var e = Nth(i);
            b.Append($"expr {i} {x.Kind(e)} ");
            switch (x.Kind(e))
            {
                case ExprKind.App: b.Append($"{ExprArena.IndexOf(x.AppFn(e))} {ExprArena.IndexOf(x.AppArg(e))}"); break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    b.Append($"{x.Binder(e)} {x.BinderName(e).Value} {ExprArena.IndexOf(x.BindingDomain(e))} {ExprArena.IndexOf(x.BindingBody(e))}");
                    break;
                case ExprKind.LetE:
                    b.Append($"{x.BinderName(e).Value} {ExprArena.IndexOf(x.LetType(e))} {ExprArena.IndexOf(x.LetValue(e))} {ExprArena.IndexOf(x.LetBody(e))}");
                    break;
                case ExprKind.Const:
                    b.Append($"{x.ConstName(e).Value} [{string.Join(",", x.ConstLevels(e).ToArray().Select(l => l.Value))}]");
                    break;
                case ExprKind.Sort: b.Append(x.SortLevel(e).Value); break;
                case ExprKind.BVar: b.Append(x.BVarIndex(e)); break;
                case ExprKind.Proj: b.Append($"{x.ProjStruct(e).Value} {x.ProjIndex(e)} {ExprArena.IndexOf(x.ProjExpr(e))}"); break;
                case ExprKind.Lit:
                {
                    LiteralValue v = x.Literal(e);
                    b.Append($"{v.Kind} {(v.Str is null ? v.AsBigInteger().ToString() : "\"" + v.Str + "\"")}");
                    break;
                }
            }
            b.AppendLine();
        }

        static string N(NameId[] names) => "[" + string.Join(",", names.Select(n => n.Value)) + "]";
        foreach (ExportedDeclaration d in f.Declarations)
        {
            b.Append($"decl {d.GetType().Name} {d.Name.Value} {N(d.LevelParams)} ");
            switch (d)
            {
                case ExportedDefinition def:
                    b.Append($"{ExprArena.IndexOf(def.Type)} {ExprArena.IndexOf(def.Value)} {def.Hints} {def.Safety} {N(def.All)}");
                    break;
                case ExportedTheorem thm:
                    b.Append($"{ExprArena.IndexOf(thm.Type)} {ExprArena.IndexOf(thm.Value)} {N(thm.All)}");
                    break;
                case ExportedAxiom ax:
                    b.Append($"{ExprArena.IndexOf(ax.Type)} {ax.IsUnsafe}");
                    break;
                case ExportedInductive ind:
                    foreach (InductiveType t in ind.Types)
                        b.Append($"\n  type {t.Name.Value} {N(t.LevelParams)} {ExprArena.IndexOf(t.Type)} p{t.NumParams} i{t.NumIndices} "
                            + $"{N(t.All)} {N(t.Ctors)} n{t.NumNested} rec{t.IsRec} uns{t.IsUnsafe} refl{t.IsReflexive} {t.Features}");
                    foreach (ConstructorInfo c in ind.Ctors)
                        b.Append($"\n  ctor {c.Name.Value} {N(c.LevelParams)} {ExprArena.IndexOf(c.Type)} {c.Induct.Value} "
                            + $"c{c.Cidx} p{c.NumParams} f{c.NumFields} uns{c.IsUnsafe}");
                    foreach (RecursorInfo r in ind.Recs)
                        b.Append($"\n  rec {r.Name.Value} {N(r.LevelParams)} {ExprArena.IndexOf(r.Type)} {N(r.All)} p{r.NumParams} "
                            + $"i{r.NumIndices} mo{r.NumMotives} mi{r.NumMinors} k{r.K} uns{r.IsUnsafe} "
                            + string.Join(";", r.Rules.Select(rule => $"{rule.Ctor.Value}/{rule.NFields}/{ExprArena.IndexOf(rule.Rhs)}")));
                    break;
            }
            b.AppendLine();
        }
        return b.ToString();
    }

    // ---- a small export with every record these readers take -------------------

    // Names 1..12, levels 1..4, expressions 0..11. Every number in the inductive differs from
    // the others, so a field read into the wrong place changes the description.
    private static List<byte[]> Prefix(string header) =>
    [
        U(header),
        U("""{"in":1,"str":{"pre":0,"str":"Nat"}}"""),
        U("""{"in":2,"str":{"pre":0,"str":"u"}}"""),
        U("""{"in":3,"str":{"pre":0,"str":"α"}}"""),
        U("""{"in":4,"str":{"pre":1,"str":"mk"}}"""),
        U("""{"in":5,"str":{"pre":1,"str":"rec"}}"""),
        U("""{"in":6,"str":{"pre":0,"str":"v"}}"""),
        U("""{"in":7,"str":{"pre":3,"str":"β₁"}}"""),
        U("""{"in":8,"str":{"pre":1,"str":"zero"}}"""),
        U("""{"in":9,"str":{"pre":0,"str":"Odd"}}"""),
        U("""{"in":10,"str":{"pre":9,"str":"mk"}}"""),
        U("""{"in":11,"str":{"pre":9,"str":"rec"}}"""),
        U("""{"in":12,"str":{"pre":0,"str":"\u00e9"}}"""),
        U("""{"il":1,"param":2}"""),
        U("""{"il":2,"succ":1}"""),
        U("""{"il":3,"max":[1,2]}"""),
        U("""{"il":4,"imax":[2,1]}"""),
        U("""{"ie":0,"sort":3}"""),
        U("""{"ie":1,"sort":4}"""),
        U("""{"const":{"name":1,"us":[]},"ie":2}"""),
        U("""{"bvar":0,"ie":3}"""),
        U("""{"ie":4,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1}}"""),
        U("""{"ie":5,"letE":{"body":4,"name":3,"nondep":true,"type":0,"value":2}}"""),
        U("""{"ie":6,"strVal":"héllo ∀"}"""),
        U("""{"ie":7,"strVal":"plain"}"""),
        U("""{"ie":8,"natVal":"0"}"""),
        U("""{"ie":9,"natVal":"123456789012345678901234567890"}"""),
        U("""{"ie":10,"natVal":"0042"}"""),
        U("""{"forallE":{"binderInfo":"default","body":2,"name":6,"type":2},"ie":11}"""),
    ];

    // Lines of the prefix the new readers take: names 3 and 7, four levels, two lets and five
    // literals.
    private const int PrefixDirect = 13;

    private const string Opaque =
        """{"def":{"all":[6],"hints":"opaque","levelParams":[2],"name":6,"safety":"safe","type":1,"value":5}}""";

    private const string Inductive31 =
        """{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[2],"name":8,"numFields":3,"numParams":4,"type":11},{"cidx":1,"induct":1,"isUnsafe":false,"levelParams":[],"name":4,"numFields":5,"numParams":6,"type":2}],"recs":[{"all":[1,9],"isUnsafe":false,"k":true,"levelParams":[12,2],"name":5,"numIndices":7,"numMinors":8,"numMotives":9,"numParams":10,"rules":[{"ctor":8,"nfields":11,"rhs":3},{"ctor":4,"nfields":12,"rhs":9}],"type":0}],"types":[{"all":[1,9],"ctors":[8,4],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[2],"name":1,"numIndices":13,"numNested":14,"numParams":15,"type":1},{"all":[1,9],"ctors":[],"isRec":false,"isReflexive":true,"isUnsafe":false,"levelParams":[],"name":9,"numIndices":16,"numNested":17,"numParams":18,"type":7}]}}""";

    private const string Inductive32 =
        """{"inductive":{"ctors":[{"cidx":0,"induct":9,"isUnsafe":false,"levelParams":[2],"name":10,"numFields":3,"numParams":4,"type":11}],"recs":[{"all":[9],"isUnsafe":false,"k":false,"levelParams":[12,2],"name":11,"numIndices":7,"numMinors":8,"numMotives":9,"numParams":10,"rules":[{"ctor":10,"nfields":11,"rhs":3}],"type":0}],"types":[{"all":[9],"ctors":[10],"hasEta":true,"hasLargeElim":false,"hasProjections":true,"isImpredicative":false,"isK":true,"isRec":false,"isUnsafe":false,"levelParams":[2],"name":9,"numIndices":13,"numNested":14,"numParams":15,"type":1}]}}""";

    private static byte[] Export(string header, params string[] tail)
        => Bytes([.. Prefix(header), .. tail.Select(U)]);

    [Fact]
    public void Every_kind_reads_the_same_directly_and_is_taken_directly()
    {
        string outcome = SameEverywhere(Export(Header, Opaque, Inductive31), out long direct);
        Assert.DoesNotContain("error", outcome);
        Assert.Contains("Lit Str \"héllo ∀\"", outcome);
        Assert.Contains("Lit Nat 123456789012345678901234567890", outcome);
        Assert.Contains("Lit Nat 42", outcome);
        Assert.Contains("decl ExportedDefinition 6 [2] 1 5 ReducibilityHint { Kind = Opaque, Height = 0 } Safe [6]", outcome);
        // Two names that are not ASCII (the escaped one is the general reader's), four
        // levels, two lets, five literals and the inductive. The definition is counted with
        // the original direct readers.
        Assert.Equal(PrefixDirect + 1, direct);
    }

    [Fact]
    public void The_3_2_layout_reads_the_same_on_every_path()
    {
        string outcome = SameEverywhere(Export(Header32, Inductive32), out long direct);
        if (LeanProfile.Renovated)
        {
            Assert.DoesNotContain("error", outcome);
            Assert.Contains("InductiveFeatures", outcome);
            Assert.Equal(PrefixDirect + 1, direct);
        }
        else
        {
            Assert.StartsWith("error", outcome);
        }
    }

    [Fact]
    public void Each_layout_is_refused_or_read_as_the_general_reader_does_under_the_other_header()
    {
        // A 3.2 inductive under a 3.1 header, and a 3.1 inductive under a 3.2 header.
        string wrong = SameEverywhere(Export(Header, Inductive32), out _);
        Assert.StartsWith("error", wrong);
        SameEverywhere(Export(Header32, Inductive31), out _);
    }

    // ---- errors -----------------------------------------------------------------

    public static TheoryData<string> WrongLines()
    {
        var data = new TheoryData<string>();
        string[] lines =
        [
            // let: each reference undefined, two at once, the index taken, layouts the
            // general reader decides
            """{"ie":12,"letE":{"body":3,"name":70,"nondep":false,"type":2,"value":1}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":20,"value":1}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":10}}""",
            """{"ie":12,"letE":{"body":30,"name":7,"nondep":false,"type":2,"value":1}}""",
            """{"ie":12,"letE":{"body":30,"name":7,"nondep":false,"type":20,"value":10}}""",
            """{"ie":12,"letE":{"body":30,"name":70,"nondep":false,"type":2,"value":1}}""",
            """{"ie":11,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1}}""",
            """{"ie":11,"letE":{"body":30,"name":7,"nondep":false,"type":2,"value":1}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":0,"type":2,"value":1}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"type":2,"value":1}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1,"x":1}}""",
            """{"ie":12,"letE":{"body":03,"name":7,"nondep":false,"type":2,"value":1}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":2147483648}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":-1}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1}} """,
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1}}{"ie":13,"sort":0}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1}}}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1}""",
            """{"ie":12,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1},"sort":0}""",
            """{"ie":2147483648,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1}}""",
            """{"ie":40,"letE":{"body":3,"name":7,"nondep":false,"type":2,"value":1}}""",
            // levels
            """{"il":5,"succ":9}""",
            """{"il":5,"param":99}""",
            """{"il":5,"max":[1,9]}""",
            """{"il":5,"max":[9,1]}""",
            """{"il":5,"imax":[9,8]}""",
            """{"il":4,"succ":1}""",
            """{"il":4,"succ":9}""",
            """{"il":5,"max":[1,2,3]}""",
            """{"il":5,"imax":[1]}""",
            """{"il":5,"max":[]}""",
            """{"il":5,"succ":1,"param":2}""",
            """{"il":5,"succ":"1"}""",
            """{"il":9,"succ":1}""",
            // names
            """{"in":13,"str":{"pre":99,"str":"γ"}}""",
            """{"in":12,"str":{"pre":0,"str":"γ"}}""",
            """{"in":12,"str":{"pre":99,"str":"γ"}}""",
            """{"in":13,"str":{"pre":0,"str":"\u03b3"}}""",
            """{"in":13,"str":{"pre":0,"str":"γ\"q"}}""",
            """{"in":13,"str":{"pre":0,"str":"γ"},"x":1}""",
            """{"in":30,"str":{"pre":0,"str":"γ"}}""",
            // literals
            """{"ie":12,"strVal":"γ\n"}""",
            """{"ie":11,"strVal":"γ"}""",
            """{"ie":12,"strVal":"γ","x":1}""",
            """{"ie":12,"natVal":""}""",
            """{"ie":12,"natVal":"-1"}""",
            """{"ie":12,"natVal":" 1"}""",
            """{"ie":12,"natVal":"1 "}""",
            """{"ie":12,"natVal":1}""",
            """{"ie":11,"natVal":"1"}""",
            // the opaque hint
            Opaque.Replace("\"value\":5", "\"value\":50"),
            Opaque.Replace("\"name\":6", "\"name\":60"),
            Opaque.Replace("[2]", "[20]"),
            Opaque.Replace("\"safe\"", "\"unsafe\""),
            Opaque.Replace("\"opaque\"", "\"opaque \""),
            Opaque.Replace("\"opaque\"", "\"Opaque\""),
        ];
        foreach (string line in lines) data.Add(line);

        // Inductive: every reference undefined in turn, two at once, unsafety, layout.
        (string From, string To)[] edits =
        [
            ("\"levelParams\":[2],\"name\":8", "\"levelParams\":[20],\"name\":8"),
            ("\"name\":8,\"numFields\"", "\"name\":80,\"numFields\""),
            ("\"type\":11}", "\"type\":110}"),
            ("\"induct\":1,\"isUnsafe\":false,\"levelParams\":[2]", "\"induct\":100,\"isUnsafe\":false,\"levelParams\":[2]"),
            ("\"recs\":[{\"all\":[1,9]", "\"recs\":[{\"all\":[1,90]"),
            ("\"levelParams\":[12,2]", "\"levelParams\":[12,20]"),
            ("{\"ctor\":4,", "{\"ctor\":40,"),
            ("\"rhs\":9}", "\"rhs\":90}"),
            ("\"name\":5,", "\"name\":50,"),
            ("\"type\":0}", "\"type\":99}"),
            ("\"types\":[{\"all\":[1,9]", "\"types\":[{\"all\":[1,99]"),
            ("\"ctors\":[8,4]", "\"ctors\":[8,44]"),
            ("\"name\":9,\"numIndices\"", "\"name\":99,\"numIndices\""),
            ("\"type\":7}", "\"type\":77}"),
            // two undefined references: the first the general reader meets wins
            ("\"type\":11}", "\"type\":110}],\"recs\":[{\"all\":[1,9],\"isUnsafe\":false,\"k\":true,\"levelParams\":[20],\"name\":50,\"numIndices\":1,\"numMinors\":1,\"numMotives\":1,\"numParams\":1,\"rules\":[],\"type\":0}],\"x\":[{"),
            ("\"name\":8,\"numFields\":3,\"numParams\":4,\"type\":11", "\"name\":80,\"numFields\":3,\"numParams\":4,\"type\":110"),
            ("\"rhs\":3}", "\"rhs\":30}"),
            ("\"name\":5,\"numIndices\":7,\"numMinors\":8,\"numMotives\":9,\"numParams\":10,\"rules\":[{\"ctor\":8,\"nfields\":11,\"rhs\":3}",
                "\"name\":50,\"numIndices\":7,\"numMinors\":8,\"numMotives\":9,\"numParams\":10,\"rules\":[{\"ctor\":8,\"nfields\":11,\"rhs\":30}"),
            ("\"rules\":[{\"ctor\":8,\"nfields\":11,\"rhs\":3}", "\"rules\":[{\"ctor\":80,\"nfields\":11,\"rhs\":30}"),
            ("\"name\":5,\"numIndices\":7,\"numMinors\":8,\"numMotives\":9,\"numParams\":10,\"rules\":[{\"ctor\":8,\"nfields\":11,\"rhs\":3},{\"ctor\":4,\"nfields\":12,\"rhs\":9}],\"type\":0",
                "\"name\":50,\"numIndices\":7,\"numMinors\":8,\"numMotives\":9,\"numParams\":10,\"rules\":[{\"ctor\":8,\"nfields\":11,\"rhs\":3},{\"ctor\":4,\"nfields\":12,\"rhs\":9}],\"type\":90"),
            ("\"induct\":1,\"isUnsafe\":false,\"levelParams\":[2],\"name\":8", "\"induct\":100,\"isUnsafe\":false,\"levelParams\":[2],\"name\":80"),
            ("\"induct\":1,\"isUnsafe\":false,\"levelParams\":[2],\"name\":8", "\"induct\":100,\"isUnsafe\":false,\"levelParams\":[20],\"name\":8"),
            ("\"levelParams\":[2],\"name\":1,\"numIndices\":13", "\"levelParams\":[20],\"name\":100,\"numIndices\":13"),
            ("\"types\":[{\"all\":[1,9],\"ctors\":[8,4]", "\"types\":[{\"all\":[1,90],\"ctors\":[80,4]"),
            ("\"name\":1,\"numIndices\":13,\"numNested\":14,\"numParams\":15,\"type\":1}", "\"name\":100,\"numIndices\":13,\"numNested\":14,\"numParams\":15,\"type\":100}"),
            ("\"recs\":[{\"all\":[1,9],\"isUnsafe\":false,\"k\":true,\"levelParams\":[12,2]", "\"recs\":[{\"all\":[1,90],\"isUnsafe\":false,\"k\":true,\"levelParams\":[12,20]"),
            // unsafety before and after the references that follow it
            ("\"cidx\":0,\"induct\":1,\"isUnsafe\":false", "\"cidx\":0,\"induct\":1,\"isUnsafe\":true"),
            ("\"isUnsafe\":false,\"levelParams\":[2],\"name\":8", "\"isUnsafe\":true,\"levelParams\":[20],\"name\":8"),
            ("\"isUnsafe\":false,\"levelParams\":[2],\"name\":8,\"numFields\":3,\"numParams\":4,\"type\":11", "\"isUnsafe\":true,\"levelParams\":[2],\"name\":80,\"numFields\":3,\"numParams\":4,\"type\":11"),
            ("\"k\":true", "\"isUnsafe\":true,\"k\":true"),
            ("\"recs\":[{\"all\":[1,9],\"isUnsafe\":false", "\"recs\":[{\"all\":[1,9],\"isUnsafe\":true"),
            ("\"isReflexive\":false,\"isUnsafe\":false", "\"isReflexive\":false,\"isUnsafe\":true"),
            ("\"isReflexive\":true,\"isUnsafe\":false", "\"isReflexive\":true,\"isUnsafe\":true"),
            // layouts the general reader decides
            ("\"types\":[{", "\"types\":[],\"x\":[{"),
            (",\"types\":[{\"all\":[1,9],\"ctors\":[8,4]", ",\"types\":[{\"all\":[1,9],\"ctors\":[8,4],\"ctors\":[8,4]"),
            ("\"numNested\":14,", ""),
            ("\"cidx\":0", "\"cidx\":-1"),
            ("\"cidx\":0", "\"cidx\":00"),
            ("\"cidx\":0", "\"cidx\":2147483648"),
            ("\"k\":true", "\"k\":1"),
            ("\"isRec\":true,\"isReflexive\":false", "\"isReflexive\":false,\"isRec\":true"),
            ("\"isRec\":true", "\"isRec\":true,\"isK\":true"),
            ("{\"cidx\"", " {\"cidx\""),
            ("\"rules\":[{", "\"rules\":[ {"),
            ("}]}}", "}]} }"),
            ("}]}}", "}]}}x"),
            ("}]}}", "}]}"),
            ("}]}}", "}],\"recs\":[]}}"),
            ("{\"inductive\":", "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[]},\"def\":"),
            ("\"rules\":[{\"ctor\":8,\"nfields\":11,\"rhs\":3},", "\"rules\":["),
            ("\"rules\":[{\"ctor\":8,\"nfields\":11,\"rhs\":3},{\"ctor\":4,\"nfields\":12,\"rhs\":9}]", "\"rules\":[]"),
            ("\"rules\":[{\"ctor\":8,\"nfields\":11,\"rhs\":3},", "\"rules\":[{\"ctor\":8,\"nfields\":11,\"rhs\":3},,"),
            ("\"ctors\":[8,4]", "\"ctors\":[8,]"),
        ];
        foreach ((string from, string to) in edits)
        {
            Assert.Contains(from, Inductive31);
            data.Add(Inductive31.Replace(from, to));
        }
        return data;
    }

    [Theory]
    [MemberData(nameof(WrongLines))]
    public void A_line_is_refused_or_read_with_the_same_result_on_every_path(string line)
    {
        // Each line follows the whole prefix; many are refused, some are read by the general
        // reader after the direct reader declines. Either way the outcome must agree.
        SameEverywhere(Export(Header, line), out _);
        SameEverywhere(Export(Header, line, Inductive31), out _);
    }

    public static TheoryData<byte[]> WrongBytes => new()
    {
        new byte[] { 0xC3, 0x28 },
        new byte[] { 0xED, 0xA0, 0x80 },
        new byte[] { 0xC0, 0xAF },
        new byte[] { 0xF4, 0x90, 0x80, 0x80 },
        new byte[] { 0xE2, 0x88 },
        new byte[] { 0x01 },
        new byte[] { 0x7F },
        new byte[] { 0x5C, 0x6E },
        new byte[] { 0xEF, 0xBF, 0xBF },
    };

    [Theory]
    [MemberData(nameof(WrongBytes))]
    public void Text_that_is_not_plain_UTF_8_is_left_to_the_general_reader(byte[] inner)
    {
        foreach (string template in new[]
        {
            """{"in":13,"str":{"pre":0,"str":"aéX"}}""",
            """{"ie":12,"strVal":"aéX"}""",
        })
        {
            int at = template.IndexOf('X');
            byte[] line = [.. U(template[..at]), .. inner, .. U(template[(at + 1)..])];
            SameEverywhere(Bytes([.. Prefix(Header), line]), out _);
        }
    }

    [Fact]
    public void An_unsafe_inductive_is_admitted_when_unsafety_is_not_refused()
    {
        string line = Inductive31.Replace("\"cidx\":0,\"induct\":1,\"isUnsafe\":false", "\"cidx\":0,\"induct\":1,\"isUnsafe\":true");
        byte[] bytes = Export(Header, line);
        var general = new ExportReader(new ExportReaderOptions { ReadPlainRecords = false, RequireSequentialIndices = false, RejectUnsafe = false });
        var direct = new ExportReader(new ExportReaderOptions { RequireSequentialIndices = false, RejectUnsafe = false });
        string a = Dump(general.Read(new MemoryStream(bytes)));
        string b = Dump(direct.Read(new MemoryStream(bytes)));
        Assert.Equal(a, b);
        Assert.Contains("unsTrue", b);
        Assert.Equal(PrefixDirect + 1, direct.DirectRecords);
    }

    [Fact]
    public void Sparse_indices_are_entered_as_the_general_reader_enters_them()
    {
        // Indices left out and filled in later, out of order, for each kind of table.
        byte[] bytes = Bytes(
        [
            .. Prefix(Header),
            U("""{"in":20,"str":{"pre":0,"str":"ζ"}}"""),
            U("""{"il":9,"max":[4,3]}"""),
            U("""{"ie":30,"letE":{"body":3,"name":20,"nondep":false,"type":2,"value":1}}"""),
            U("""{"ie":12,"letE":{"body":30,"name":20,"nondep":false,"type":2,"value":1}}"""),
            U("""{"ie":31,"natVal":"7"}"""),
            U("""{"il":5,"succ":9}"""),
            U("""{"in":13,"str":{"pre":20,"str":"η"}}"""),
            U("""{"ie":13,"strVal":"θ"}"""),
            U("""{"ie":14,"sort":9}"""),
        ]);
        string outcome = SameEverywhere(bytes, out long direct);
        Assert.DoesNotContain("error", outcome);
        Assert.Equal(PrefixDirect + 8, direct);
    }
}
