// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// An application of three or more captured variables shares its judgment with an equal
/// application under another number of binders. The key that finds the earlier judgment reads
/// the head, the last two arguments and the outermost variable. Every wrong copy below differs
/// from a term that was accepted just before it only in the first argument, so both have the
/// same key and only the comparison of the two terms can tell them apart.
/// </summary>
public abstract class Round30InstanceReuseTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-instance-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    private sealed class Export
    {
        private readonly List<string> _lines = [ProfileFixtures.Header, """{"il":1,"succ":0}"""];
        private readonly Dictionary<string, int> _ids = [];
        private readonly Dictionary<string, int> _names = [];
        private readonly List<string> _declarations = [];
        private int _exprs;

        public int Name(string text)
        {
            if (_names.TryGetValue(text, out int id)) return id;
            _names[text] = id = _names.Count + 1;
            _lines.Add($$$"""{"in":{{{id}}},"str":{"pre":0,"str":"{{{text}}}"}}""");
            return id;
        }

        private int Expr(string body)
        {
            if (_ids.TryGetValue(body, out int id)) return id;
            _ids[body] = id = _exprs++;
            _lines.Add(body.Replace("@", id.ToString(CultureInfo.InvariantCulture), StringComparison.Ordinal));
            return id;
        }

        public int Sort() => Expr("""{"ie":@,"sort":1}""");
        public int Const(string name) => Expr($$$"""{"const":{"name":{{{Name(name)}}},"us":[]},"ie":@}""");
        public int V(int index) => Expr($$$"""{"bvar":{{{index}}},"ie":@}""");
        public int App(int fn, params int[] args)
        {
            foreach (int arg in args) fn = Expr($$$"""{"app":{"arg":{{{arg}}},"fn":{{{fn}}}},"ie":@}""");
            return fn;
        }
        public int Pi(int type, int body) => Expr($$$"""{"forallE":{"binderInfo":"default","body":{{{body}}},"name":{{{Name("x")}}},"type":{{{type}}}},"ie":@}""");
        public int Lam(int type, int body) => Expr($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{body}}},"name":{{{Name("x")}}},"type":{{{type}}}}}""");
        public int Arrow(params int[] types)
        {
            int type = types[^1];
            for (int i = types.Length - 2; i >= 0; i--) type = Pi(types[i], type);
            return type;
        }
        public void Axiom(string name, int type)
            => _declarations.Add($$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{Name(name)}}},"type":{{{type}}}}}""");
        public void Define(string name, int type, int value)
        {
            int id = Name(name);
            _declarations.Add($$$"""{"def":{"all":[{{{id}}}],"hints":"abbrev","levelParams":[],"name":{{{id}}},"safety":"safe","type":{{{type}}},"value":{{{value}}}}}""");
        }

        public string Finish(string path)
        {
            // The reader keeps whole blocks of 2^18 nodes as the loaded prefix,
            // and only loaded applications share judgments this way.
            for (int i = 0; i < 1 << 18; i++) _lines.Add("{\"bvar\":0,\"ie\":" + _exprs++ + "}");
            _lines.AddRange(_declarations);
            File.WriteAllText(path, string.Join('\n', _lines) + "\n");
            return path;
        }
    }

    // t is f first y z, where first reads x, y and z in some way. The second copy
    // sits below one more binder, or in a declaration of its own.
    private int Check(string wrong, bool separate)
    {
        var e = new Export();
        int type = e.Sort(), a = e.Const("A"), b = e.Const("B"), c = e.Const("C");
        int g = e.Const("g"), h = e.Const("h"), f = e.Const("f"), k = e.Const("k"), m = e.Const("m"), a0 = e.Const("a0"), b0 = e.Const("b0");
        foreach (string name in new[] { "A", "B", "C" }) e.Axiom(name, type);
        e.Axiom("a0", a);
        e.Axiom("b0", b);
        e.Axiom("g", e.Arrow(a, b, c, a));
        e.Axiom("h", e.Arrow(a, b, c, b));
        e.Axiom("m", e.Arrow(e.Arrow(a, a), a, a));
        e.Axiom("f", e.Arrow(a, a, b, c, c));
        e.Axiom("k", e.Arrow(c, e.Arrow(b, c), c));

        int Term(int shift, string kind)
        {
            int x = e.V(2 + shift), y = e.V(1 + shift), z = e.V(shift);
            int inner = kind switch
            {
                "" => e.App(g, x, y, z),
                "swapped variables" => e.App(g, y, x, z),
                "other variable" => e.App(g, x, z, z),
                "other head" => e.App(h, x, y, z),
                "other constant" => e.App(g, b0, y, z),
                "missing argument" => e.App(g, x, y),
                "bare variable" => y,
                "closed term" => b0,
                _ => throw new ArgumentOutOfRangeException(nameof(kind)),
            };
            // fun w : A => g w y z, under m, reads its own binder.
            int own = e.App(m, e.Lam(a, e.App(g, e.V(0), e.V(2 + shift), e.V(1 + shift))), inner);
            return e.App(f, own, x, y, z);
        }

        int domain = e.Arrow(a, b, c, c);
        int good = Term(0, "");
        if (separate)
        {
            e.Define("d1", domain, e.Lam(a, e.Lam(b, e.Lam(c, good))));
            // The same three locals are met again one binder further in.
            e.Define("d2", e.Arrow(a, b, c, b, c), e.Lam(a, e.Lam(b, e.Lam(c, e.Lam(b, Term(1, wrong))))));
        }
        else
        {
            e.Define("d", domain, e.Lam(a, e.Lam(b, e.Lam(c, e.App(k, good, e.Lam(b, Term(1, wrong)))))));
        }
        string path = e.Finish(Path.Combine(_dir, "e.ndjson"));
        return Cli.RunWithKernel(UseValueChecker, ["--check-export", path]).Exit;
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_equal_copy_below_another_binder_is_accepted(bool separate)
        => Assert.Equal(CheckExport.ExitAccepted, Check("", separate));

    [Theory]
    [InlineData("swapped variables", false)]
    [InlineData("other variable", false)]
    [InlineData("other head", false)]
    [InlineData("other constant", false)]
    [InlineData("missing argument", false)]
    [InlineData("bare variable", false)]
    [InlineData("closed term", false)]
    [InlineData("swapped variables", true)]
    [InlineData("other head", true)]
    [InlineData("bare variable", true)]
    public void A_wrong_copy_with_the_same_key_is_rejected(string wrong, bool separate)
        => Assert.Equal(CheckExport.ExitRejected, Check(wrong, separate));

    // p's argument is a lambda whose body returns the outer variable or its own. Their
    // types differ, and an index alone cannot tell a bound variable from a captured one.
    [Theory]
    [InlineData(1, true)]
    [InlineData(0, false)]
    public void A_bound_variable_is_not_a_captured_one(int body, bool accepted)
    {
        var e = new Export();
        int type = e.Sort(), a = e.Const("A"), b = e.Const("B"), c = e.Const("C");
        foreach (string name in new[] { "A", "B", "C" }) e.Axiom(name, type);
        e.Axiom("p", e.Arrow(e.Arrow(b, a), a, b, c, c));
        e.Axiom("k", e.Arrow(c, c, c));
        int p = e.Const("p"), k = e.Const("k");
        // fun x y z => k (p (fun _ : B => x) x y z) (p (fun w : B => ?) x y z)
        int good = e.App(p, e.Lam(b, e.V(3)), e.V(2), e.V(1), e.V(0));
        int other = e.App(p, e.Lam(b, e.V(body == 1 ? 3 : 0)), e.V(2), e.V(1), e.V(0));
        // Separate the ids of two equal terms by one binder.
        int shifted = e.App(p, e.Lam(b, e.V(body == 1 ? 4 : 0)), e.V(3), e.V(2), e.V(1));
        e.Axiom("q", e.Arrow(e.Arrow(b, c), c));
        int under = e.App(e.Const("q"), e.Lam(b, shifted));
        e.Define("d", e.Arrow(a, b, c, c), e.Lam(a, e.Lam(b, e.Lam(c, e.App(k, good, e.App(k, under, other))))));
        string path = e.Finish(Path.Combine(_dir, "b.ndjson"));
        Assert.Equal(accepted ? CheckExport.ExitAccepted : CheckExport.ExitRejected,
            Cli.RunWithKernel(UseValueChecker, ["--check-export", path]).Exit);
    }
}

public sealed class Round30InstanceReuseTests(ValueKernelClassGuard guard) : Round30InstanceReuseTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

public sealed class Round30InstanceReuseValueTests(ValueKernelClassGuard guard) : Round30InstanceReuseTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}
