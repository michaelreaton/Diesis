// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 24: a captured application or projection is keyed by the shape class of its
/// loaded syntax, so a copy of a term shifted under extra binders shares the judgment
/// and value of the original. These exports go through the bulk reader, which is the
/// only way to make loaded nodes, and are checked by the real driver.
/// </summary>
public abstract class Round24ShapeTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-shape-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    // Names: 1 A, 2 B, 3 g, 4 k, 5 x, 6 y, 7 z, 8 d.
    // A B : Type, g : A -> B -> B, k : B -> (B -> B) -> B.
    private static readonly string[] Prelude =
    [
        ProfileFixtures.Header,
        """{"in":1,"str":{"pre":0,"str":"A"}}""",
        """{"in":2,"str":{"pre":0,"str":"B"}}""",
        """{"in":3,"str":{"pre":0,"str":"g"}}""",
        """{"in":4,"str":{"pre":0,"str":"k"}}""",
        """{"in":5,"str":{"pre":0,"str":"x"}}""",
        """{"in":6,"str":{"pre":0,"str":"y"}}""",
        """{"in":7,"str":{"pre":0,"str":"z"}}""",
        """{"in":8,"str":{"pre":0,"str":"d"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":1}""",
        """{"const":{"name":1,"us":[]},"ie":1}""",
        """{"const":{"name":2,"us":[]},"ie":2}""",
        """{"forallE":{"binderInfo":"default","body":2,"name":6,"type":2},"ie":3}""",
        """{"forallE":{"binderInfo":"default","body":3,"name":5,"type":1},"ie":4}""",
        """{"const":{"name":3,"us":[]},"ie":5}""",
        """{"bvar":0,"ie":6}""",
        """{"bvar":1,"ie":7}""",
        """{"bvar":2,"ie":8}""",
        """{"app":{"arg":7,"fn":5},"ie":9}""",
        """{"app":{"arg":6,"fn":9},"ie":10}""",
        """{"app":{"arg":8,"fn":5},"ie":11}""",
    ];

    private static readonly string[] Tail =
    [
        """{"forallE":{"binderInfo":"default","body":2,"name":7,"type":3},"ie":13}""",
        """{"forallE":{"binderInfo":"default","body":13,"name":6,"type":2},"ie":14}""",
        """{"const":{"name":4,"us":[]},"ie":15}""",
        """{"app":{"arg":10,"fn":15},"ie":16}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":4}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":14}}""",
    ];

    // d : A -> B -> B := fun x y => k (g x y) (fun z => inner), where node 12 is
    // g #2 #1 (the same application shifted under z) or g #1 #2 (its arguments swapped).
    private string Export(string name, bool swapped)
    {
        string inner = swapped
            ? """{"app":{"arg":8,"fn":9},"ie":12}"""
            : """{"app":{"arg":7,"fn":11},"ie":12}""";
        string[] lines =
        [
            .. Prelude,
            inner,
            .. Tail,
            """{"ie":17,"lam":{"binderInfo":"default","body":12,"name":7,"type":2}}""",
            """{"app":{"arg":17,"fn":16},"ie":18}""",
            """{"ie":19,"lam":{"binderInfo":"default","body":18,"name":6,"type":2}}""",
            """{"ie":20,"lam":{"binderInfo":"default","body":19,"name":5,"type":1}}""",
            .. Filler(),
            """{"def":{"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"safe","type":4,"value":20}}""",
        ];
        string path = Path.Combine(_dir, name);
        File.WriteAllText(path, string.Join('\n', lines) + "\n");
        return path;
    }

    // The reader keeps whole blocks of 2^18 nodes as the loaded prefix. Only
    // loaded nodes take part in shapes, so fill the first block behind the term.
    private static string[] Filler()
    {
        var lines = new string[1 << 18];
        for (int i = 0; i < lines.Length; i++) lines[i] = "{\"bvar\":0,\"ie\":" + (21 + i) + "}";
        return lines;
    }

    private int Check(string path) => Cli.RunWithKernel(UseValueChecker, ["--check-export", path]).Exit;

    [Fact]
    public void A_shifted_copy_of_a_captured_application_is_accepted()
    {
        Assert.Equal(CheckExport.ExitAccepted, Check(Export("shifted.ndjson", swapped: false)));
    }

    [Fact]
    public void Swapped_variables_with_the_same_capture_values_are_rejected()
    {
        // g #1 #0 and g #0 #1 capture the same pair of values. Only the relation of
        // each child to the outermost index tells them apart, and g y x is ill-typed.
        Assert.Equal(CheckExport.ExitRejected, Check(Export("swapped.ndjson", swapped: true)));
    }

    // Writes an export line by line and numbers its names and terms.
    private sealed class Builder
    {
        private readonly System.Collections.Generic.List<string> _lines = [ProfileFixtures.Header, """{"il":1,"succ":0}"""];
        private readonly System.Collections.Generic.Dictionary<string, int> _ids = new();
        private int _names, _exprs;

        public int Name(string text)
        {
            _lines.Add($$$"""{"in":{{{++_names}}},"str":{"pre":0,"str":"{{{text}}}"}}""");
            return _names;
        }

        private int Expr(string body)
        {
            if (_ids.TryGetValue(body, out int id)) return id;
            id = _exprs++;
            _ids[body] = id;
            _lines.Add(body.Replace("@", id.ToString(System.Globalization.CultureInfo.InvariantCulture), StringComparison.Ordinal));
            return id;
        }

        public int Sort() => Expr("""{"ie":@,"sort":1}""");
        public int Const(int name) => Expr($$$"""{"const":{"name":{{{name}}},"us":[]},"ie":@}""");
        public int BVar(int index) => Expr($$$"""{"bvar":{{{index}}},"ie":@}""");
        public int App(int fn, int arg) => Expr($$$"""{"app":{"arg":{{{arg}}},"fn":{{{fn}}}},"ie":@}""");
        public int App(int fn, int a, int b) => App(App(fn, a), b);
        public int Pi(int name, int type, int body) => Expr($$$"""{"forallE":{"binderInfo":"default","body":{{{body}}},"name":{{{name}}},"type":{{{type}}}},"ie":@}""");
        public int Lam(int name, int type, int body) => Expr($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{body}}},"name":{{{name}}},"type":{{{type}}}}}""");
        public void Axiom(int name, int type) => _lines.Add($$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{name}}},"type":{{{type}}}}}""");

        public string Finish(string path, int defName, int type, int value)
        {
            for (int i = 0; i < 1 << 18; i++) _lines.Add("{\"bvar\":0,\"ie\":" + _exprs++ + "}");
            _lines.Add($$$"""{"def":{"all":[{{{defName}}}],"hints":"abbrev","levelParams":[],"name":{{{defName}}},"safety":"safe","type":{{{type}}},"value":{{{value}}}}}""");
            File.WriteAllText(path, string.Join('\n', _lines) + "\n");
            return path;
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Reusing_an_open_prefix_still_checks_the_last_argument(bool wrongLast)
    {
        // g : A -> B -> A -> B. Both calls share the loaded prefix g x y
        // and the same two captures. Only the final operand distinguishes them.
        var b = new Builder();
        int nA = b.Name("A"), nB = b.Name("B"), nG = b.Name("g"), nK = b.Name("k");
        int x = b.Name("x"), y = b.Name("y"), d = b.Name("d");
        int type = b.Sort(), a = b.Const(nA), bt = b.Const(nB);
        int gType = b.Pi(x, a, b.Pi(y, bt, b.Pi(x, a, bt)));
        int kType = b.Pi(y, bt, b.Pi(y, bt, bt));
        int prefix = b.App(b.Const(nG), b.BVar(1), b.BVar(0));
        int good = b.App(prefix, b.BVar(1));
        int other = b.App(prefix, b.BVar(wrongLast ? 0 : 1));
        int body = b.Lam(x, a, b.Lam(y, bt, b.App(b.Const(nK), good, other)));
        b.Axiom(nA, type);
        b.Axiom(nB, type);
        b.Axiom(nG, gType);
        b.Axiom(nK, kType);

        string path = b.Finish(Path.Combine(_dir, "prefix.ndjson"), d, b.Pi(x, a, b.Pi(y, bt, bt)), body);
        Assert.Equal(wrongLast ? CheckExport.ExitRejected : CheckExport.ExitAccepted, Check(path));
    }

    // d := fun x y => k t (fun z => t'), where t' is t shifted under z. t pairs a
    // 40-level DAG whose every level uses the one below twice with a balanced tree
    // over 256 distinct open leaves, so a shape request meets both shared children
    // and more children than its visit budget. With bad, the last leaf of t' swaps
    // the arguments of g, which only a full check of that leaf can see.
    private string WideExport(string file, bool bad)
    {
        var b = new Builder();
        int nA = b.Name("A"), nB = b.Name("B"), nG = b.Name("g"), nK = b.Name("k"), nP = b.Name("p");
        int nS = b.Name("s"), nB0 = b.Name("b0"), nX = b.Name("x"), nY = b.Name("y"), nZ = b.Name("z"), nD = b.Name("d");
        int type = b.Sort(), a = b.Const(nA), bt = b.Const(nB);
        int bb = b.Pi(nY, bt, bt);
        int gType = b.Pi(nX, a, bb), pType = b.Pi(nX, bt, bb), kType = b.Pi(nY, bt, b.Pi(nZ, bb, bt));
        int g = b.Const(nG), k = b.Const(nK), p = b.Const(nP), s = b.Const(nS), b0 = b.Const(nB0);

        int Term(int shift, bool swapLast)
        {
            int leaf = b.App(g, b.BVar(1 + shift), b.BVar(shift));
            int dag = leaf;
            for (int i = 0; i < 40; i++) dag = b.App(p, dag, dag);
            var level = new int[256];
            int closed = b0;
            for (int j = 0; j < level.Length; j++)
            {
                int l = swapLast && j == level.Length - 1 ? b.App(g, b.BVar(shift), b.BVar(1 + shift)) : leaf;
                level[j] = b.App(p, l, closed);
                closed = b.App(s, closed);
            }
            for (int n = level.Length; n > 1; n /= 2)
                for (int j = 0; j < n / 2; j++) level[j] = b.App(p, level[2 * j], level[2 * j + 1]);
            return b.App(p, dag, level[0]);
        }

        int t = Term(0, false);
        int shifted = Term(1, bad);
        int body = b.Lam(nX, a, b.Lam(nY, bt, b.App(k, t, b.Lam(nZ, bt, shifted))));
        b.Axiom(nA, type);
        b.Axiom(nB, type);
        b.Axiom(nG, gType);
        b.Axiom(nK, kType);
        b.Axiom(nP, pType);
        b.Axiom(nS, bb);
        b.Axiom(nB0, bt);
        return b.Finish(Path.Combine(_dir, file), nD, gType, body);
    }

    [Fact]
    public void Shared_and_wide_terms_stay_within_the_shape_budget()
    {
        var (exit, output, error) = Cli.RunWithKernel(UseValueChecker, ["--check-export", WideExport("wide.ndjson", bad: false)]);
        Assert.True(exit == CheckExport.ExitAccepted, output + error);
        Assert.Equal(CheckExport.ExitRejected, Check(WideExport("wide-bad.ndjson", bad: true)));
    }


    // A checker keeps shape classes for loaded node ids across declarations
    // and direct requests. Roll the arena back below its loaded prefix after a
    // declaration made g #2 #1 share the class of g #1 #0, rebuild the term with
    // g #1 #2 at the id g #2 #1 had, and infer it directly on the same checker.
    // The swapped application passes y where an A belongs and must be rejected.
    [Fact]
    public void A_direct_request_after_a_rollback_below_the_loaded_prefix_rereads_shapes()
    {
        var sb = new System.Text.StringBuilder();
        sb.Append(ProfileFixtures.Header).Append('\n');
        string[] names = ["A", "B", "g", "k", "x", "y", "z", "d"];
        for (int i = 0; i < names.Length; i++)
            sb.Append($$$"""{"in":{{{i + 1}}},"str":{"pre":0,"str":"{{{names[i]}}}"}}""").Append('\n');
        sb.Append("""{"il":1,"succ":0}""").Append('\n');
        string[] exprs =
        [
            """{"ie":0,"sort":1}""",
            """{"const":{"name":1,"us":[]},"ie":1}""",
            """{"const":{"name":2,"us":[]},"ie":2}""",
            """{"forallE":{"binderInfo":"default","body":2,"name":6,"type":2},"ie":3}""",
            """{"forallE":{"binderInfo":"default","body":3,"name":5,"type":1},"ie":4}""",
            """{"forallE":{"binderInfo":"default","body":2,"name":7,"type":3},"ie":5}""",
            """{"forallE":{"binderInfo":"default","body":5,"name":6,"type":2},"ie":6}""",
            """{"const":{"name":3,"us":[]},"ie":7}""",
            """{"const":{"name":4,"us":[]},"ie":8}""",
            """{"bvar":0,"ie":9}""",
            """{"bvar":1,"ie":10}""",
            """{"bvar":2,"ie":11}""",
            """{"app":{"arg":10,"fn":7},"ie":12}""",
            """{"app":{"arg":9,"fn":12},"ie":13}""",
            """{"app":{"arg":11,"fn":7},"ie":14}""",
            """{"app":{"arg":13,"fn":8},"ie":15}""",
            """{"app":{"arg":10,"fn":14},"ie":16}""",
            """{"ie":17,"lam":{"binderInfo":"default","body":16,"name":7,"type":2}}""",
            """{"app":{"arg":17,"fn":15},"ie":18}""",
            """{"ie":19,"lam":{"binderInfo":"default","body":18,"name":6,"type":2}}""",
            """{"ie":20,"lam":{"binderInfo":"default","body":19,"name":5,"type":1}}""",
        ];
        foreach (string line in exprs) sb.Append(line).Append('\n');
        for (int i = 0; i < 1 << 18; i++) sb.Append("{\"bvar\":0,\"ie\":").Append(21 + i).Append("}\n");
        ExportFile file = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new MemoryStream(System.Text.Encoding.UTF8.GetBytes(sb.ToString())));
        ExprArena arena = file.Exprs;
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker, ValueSessionBudget = 0 };
        var none = Array.Empty<NameId>();
        tc.AddDeclaration(ConstantKind.Axiom, file.Names.FromParts("A"), none, new ExprId(0), null);
        tc.AddDeclaration(ConstantKind.Axiom, file.Names.FromParts("B"), none, new ExprId(0), null);
        tc.AddDeclaration(ConstantKind.Axiom, file.Names.FromParts("g"), none, new ExprId(4), null);
        tc.AddDeclaration(ConstantKind.Axiom, file.Names.FromParts("k"), none, new ExprId(6), null);
        tc.AddDeclaration(ConstantKind.Definition, file.Names.FromParts("d"), none, new ExprId(4), new ExprId(20));

        arena.RollbackTo(new ExprArena.ArenaMark(16, 0, 1, 0));
        ExprId swapped = arena.App(new ExprId(12), new ExprId(11));
        Assert.Equal(16u, swapped.Value);
        NameId z = file.Names.FromParts("z"), y = file.Names.FromParts("y"), x = file.Names.FromParts("x");
        ExprId term = arena.Lam(x, new ExprId(1), arena.Lam(y, new ExprId(2),
            arena.App(new ExprId(15), arena.Lam(z, new ExprId(2), swapped))));
        Assert.Throws<TypeCheckException>(() => tc.Infer(term));
    }
}

public sealed class Round24ShapeTests(ValueKernelClassGuard guard) : Round24ShapeTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class Round24ShapeTests_TermKernel(ValueKernelClassGuard guard) : Round24ShapeTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
