// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Text.Json;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Files that give a built-in's name a declaration other than Lean's, run through the driver.
/// </summary>
/// <remarks>
/// <para>
/// The kernel types a numeral at <c>Nat</c>, computes <c>Nat.add 2 2</c> as <c>4</c> without
/// unfolding it, and so on for each built-in. Before the built-ins were checked, it did this for
/// whatever declaration the file gave the name, and each file here was accepted: a numeral proved
/// a proposition, or <c>P (Nat.add 2 2)</c> proved <c>P 4</c> with an <c>add</c> that returns its
/// first argument. Now each is rejected at the declaration that is not the built-in.
/// </para>
/// <para>
/// The negative cases are written here, after the cases of the same kind in Tenet's negative
/// corpus (<c>literal-type</c>, <c>primitive-body</c>); none of that corpus's text is copied. The
/// declarations that are not edited are Lean 4.36's own, from
/// <c>tests/fixtures/lean-4.36-builtins.ndjson.gz</c> (see <see cref="LeanCorePrelude"/>).
/// </para>
/// </remarks>
public abstract class BuiltinExportTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private static string Header => ProfileFixtures.Header;

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-builtins-").FullName;

    protected override void DisposeCore()
    {
        Directory.Delete(_dir, recursive: true);
    }

    private (int Exit, string Out) Check(string text, string command = "--check-export")
    {
        string path = Path.Combine(_dir, "export.ndjson");
        File.WriteAllText(path, text);
        (int exit, string output, _) = Cli.RunWithKernel(UseValueChecker, command, path);
        return (exit, output);
    }

    private static string Lines(params string[] lines) => string.Join('\n', lines) + "\n";

    private static void AssertFirstFailure(string output, string declaration, string reason)
    {
        Match first = Regex.Match(output, @"!! FIRST FAILURE: (\S+) ");
        Assert.True(first.Success, "no declaration failed");
        Assert.Equal(declaration, first.Groups[1].Value);
        Assert.Matches(new Regex($@"^\s+{Regex.Escape(declaration)}\s+.*{Regex.Escape(reason)}", RegexOptions.Multiline), output);
    }

    // ---- literals ---------------------------------------------------------

    /// <summary>
    /// <c>axiom P : Prop</c>, <c>def Nat : Prop := P</c>, <c>def boom : P := 3</c>.
    /// </summary>
    /// <remarks>
    /// The numeral was typed at whatever constant was named <c>Nat</c>, here <c>P</c> by
    /// unfolding, so <c>3</c> proved <c>P</c>. Now <c>Nat</c> is rejected as not the built-in,
    /// and with no <c>Nat</c> admitted a numeral has no type.
    /// </remarks>
    [Fact]
    public void A_numeral_is_not_typed_at_a_Nat_that_is_not_the_built_in()
    {
        string text = Lines(
            Header,
            """{"in":1,"str":{"pre":0,"str":"P"}}""",
            """{"in":2,"str":{"pre":0,"str":"Nat"}}""",
            """{"in":3,"str":{"pre":0,"str":"boom"}}""",
            """{"ie":0,"sort":0}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"ie":2,"natVal":"3"}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}""",
            """{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":1,"value":2}}""");

        (int exit, string output) = Check(text);

        Assert.Equal(CheckExport.ExitRejected, exit);
        AssertFirstFailure(output, "Nat", "is reserved for a built-in");
        Assert.Matches(new Regex(@"^\s+boom\s+A numeral has a type only once Nat has been admitted", RegexOptions.Multiline), output);
    }

    /// <summary>
    /// <c>axiom P : Prop</c>, <c>def String : Prop := P</c>, <c>def boom : P := "x"</c>.
    /// </summary>
    /// <remarks>
    /// A string literal was typed at whatever constant was named <c>String</c>. <c>String</c>
    /// itself is not reserved, as nothing is computed with it: a string literal has a type only
    /// once <c>Nat</c>, <c>Char.ofNat</c> and <c>String.ofList</c> have been admitted as the
    /// built-ins, and then its type is the one <c>String.ofList</c> returns.
    /// </remarks>
    [Fact]
    public void A_string_literal_is_not_typed_at_a_String_that_is_not_the_built_in()
    {
        string text = Lines(
            Header,
            """{"in":1,"str":{"pre":0,"str":"P"}}""",
            """{"in":2,"str":{"pre":0,"str":"String"}}""",
            """{"in":3,"str":{"pre":0,"str":"boom"}}""",
            """{"ie":0,"sort":0}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"ie":2,"strVal":"x"}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}""",
            """{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":1,"value":2}}""");

        (int exit, string output) = Check(text);

        Assert.Equal(CheckExport.ExitRejected, exit);
        AssertFirstFailure(output, "boom", "A string literal has a type only once");
    }

    // ---- Lean's own declarations ---------------------------------------------

    /// <summary>Lean 4.36's declarations of all 24 built-ins are admitted as the built-ins.</summary>
    [Fact]
    public void Lean_s_own_built_ins_are_admitted()
    {
        (int exit, string output) = Check(LeanCorePrelude.Text());

        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Matches(new Regex(@"^Built-ins\s+24\s+of 24 admitted", RegexOptions.Multiline), output);
    }

    /// <summary>
    /// Lean 4.34's declarations of the 22 built-ins a Lean 4.34 project uses are admitted as the
    /// built-ins, although its <c>Decidable</c> is not Lean 4.36's.
    /// </summary>
    /// <remarks>
    /// <c>Nat.div</c>, <c>Nat.mod</c> and <c>Nat.bitwise</c> branch on <c>Nat.decLe</c> and
    /// <c>Nat.decEq</c>. Checking those branches by the shape Lean 4.36 gives a decision,
    /// <c>Decidable.intro b _</c>, rejected Lean 4.34's own, and with them two of the six
    /// libraries; they are now checked by the branch each conditional takes.
    /// <para>
    /// The file is of a release candidate, which only the Arena's command reads. For the others it gets the first line of a release.
    /// </para>
    /// </remarks>
    [Fact]
    public void Lean_4_34_s_own_built_ins_are_admitted()
    {
        string text = LeanCorePrelude.Lean434Text();
        if (LeanProfile.Renovated)
        {
            (int exit, string output) = Check(text);
            Assert.Equal(CheckExport.ExitDeclined, exit);
            Assert.Contains("BadHeader", output, StringComparison.Ordinal);
            return;
        }

        if (LeanProfile.Version != "4.36.0")
        {
            AssertAdmitted(Check(text));
            return;
        }

        // It names no built-ins in its report.
        Assert.Equal(CheckExport.ExitAccepted, Check(text, "--arena-export").Exit);
        foreach (string release in new[] { "4.34.0", "4.34.1" })
            AssertAdmitted(Check(ProfileFixtures.HeaderOf(release) + text[text.IndexOf('\n', StringComparison.Ordinal)..]));

        static void AssertAdmitted((int Exit, string Out) run)
        {
            Assert.Equal(CheckExport.ExitAccepted, run.Exit);
            Assert.Matches(new Regex(@"^Built-ins\s+22\s+of 24 admitted", RegexOptions.Multiline), run.Out);
        }
    }

    /// <summary>
    /// <c>Nat.add x y := x</c>, then <c>h : P (Nat.add 2 2)</c> offered as a proof of <c>P 4</c>.
    /// </summary>
    /// <remarks>
    /// Computing <c>Nat.add 2 2</c> as <c>4</c> is sound only for Lean's <c>Nat.add</c>; with
    /// this body it is <c>2</c>. Now the body is checked against <c>add x (succ y) ≡ succ (add x y)</c>
    /// first, and the declaration is rejected.
    /// </remarks>
    [Fact]
    public void An_addition_with_another_body_cannot_prove_two_plus_two_is_four()
    {
        // Lean's Nat, and nothing after it, so that every later failure is listed.
        var file = new ExportEdit(ExportEdit.Through(LeanCorePrelude.Text(), "Nat"));
        file.Append(e =>
        {
            int nat = e.Const("Nat");
            int add = e.NewName("add", under: "Nat");
            int addValue = e.Lam("x", nat, e.Lam("y", nat, e.BVar(1)));
            e.Declare($$$"""{"def":{"all":[{{{add}}}],"hints":{"regular":1},"levelParams":[],"name":{{{add}}},"safety":"safe","type":{{{e.Pi("x", nat, e.Pi("y", nat, nat))}}},"value":{{{addValue}}}}}""");
            int p = e.NewName("P"), h = e.NewName("h"), bad = e.NewName("bad");
            int prop = e.Expr("""{"sort":0}""");
            e.Declare($$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{p}}},"type":{{{e.Pi("n", nat, prop)}}}}}""");
            int two = e.Expr("""{"natVal":"2"}"""), four = e.Expr("""{"natVal":"4"}""");
            int pConst = e.Expr($$$"""{"const":{"name":{{{p}}},"us":[]}}""");
            int sum = e.App(e.App(e.Expr($$$"""{"const":{"name":{{{add}}},"us":[]}}"""), two), two);
            e.Declare($$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{h}}},"type":{{{e.App(pConst, sum)}}}}}""");
            int hConst = e.Expr($$$"""{"const":{"name":{{{h}}},"us":[]}}""");
            e.Declare($$$"""{"thm":{"all":[{{{bad}}}],"levelParams":[],"name":{{{bad}}},"type":{{{e.App(pConst, four)}}},"value":{{{hConst}}}}}""");
        });

        (int exit, string output) = Check(file.Text);

        Assert.Equal(CheckExport.ExitRejected, exit);
        AssertFirstFailure(output, "Nat.add", "is reserved for a built-in");
        Assert.Matches(new Regex(@"^\s+bad\s+", RegexOptions.Multiline), output);
    }

    /// <summary>
    /// A built-in given another body of the same type, taken from a built-in declared before it,
    /// is rejected, though the file is otherwise Lean's and well typed.
    /// </summary>
    [Theory]
    [InlineData("Nat.sub", "Nat.add")]
    [InlineData("Nat.mul", "Nat.add")]
    [InlineData("Nat.pow", "Nat.mul")]
    [InlineData("Nat.beq", "Nat.ble")]
    [InlineData("Nat.mod", "Nat.sub")]
    [InlineData("Nat.div", "Nat.mod")]
    [InlineData("Nat.gcd", "Nat.mod")]
    [InlineData("Nat.shiftRight", "Nat.div")]
    [InlineData("Nat.shiftLeft", "Nat.mul")]
    [InlineData("Nat.lor", "Nat.land")]
    [InlineData("Nat.xor", "Nat.lor")]
    public void A_built_in_with_the_body_of_another_is_rejected(string builtin, string donor)
    {
        var file = new ExportEdit(LeanCorePrelude.Text());
        file.SetValue(builtin, e => e.ValueOf(donor));

        (int exit, string output) = Check(file.Text);

        Assert.Equal(CheckExport.ExitRejected, exit);
        AssertFirstFailure(output, builtin, "is reserved for a built-in");
    }

    /// <summary>Built-ins given a body of the right type that is not theirs.</summary>
    [Theory]
    [InlineData("Nat.pred")]
    [InlineData("Nat.add")]
    [InlineData("Nat.ble")]
    [InlineData("Nat.bitwise")]
    public void A_built_in_with_a_body_of_the_right_type_is_rejected(string builtin)
    {
        var file = new ExportEdit(LeanCorePrelude.Text());
        file.SetValue(builtin, e =>
        {
            int nat = e.Const("Nat");
            return builtin switch
            {
                // fun n => n
                "Nat.pred" => e.Lam("n", nat, e.BVar(0)),
                // fun x y => x
                "Nat.add" => e.Lam("x", nat, e.Lam("y", nat, e.BVar(1))),
                // fun _ _ => true
                "Nat.ble" => e.Lam("x", nat, e.Lam("y", nat, e.Const("Bool.true"))),
                // fun _ x _ => x
                _ => e.Lam("f", e.ValueTypeOf("Nat.bitwise", binder: 0),
                    e.Lam("x", nat, e.Lam("y", nat, e.BVar(1)))),
            };
        });

        (int exit, string output) = Check(file.Text);

        Assert.Equal(CheckExport.ExitRejected, exit);
        AssertFirstFailure(output, builtin, "is reserved for a built-in");
    }

    /// <summary>
    /// An export to edit: a declaration's value replaced, or declarations added at the end, with
    /// the records they need written just before them.
    /// </summary>
    private sealed class ExportEdit
    {
        private readonly List<string> _lines;
        private readonly Dictionary<string, int> _names = [];
        private readonly Dictionary<int, JsonElement> _exprs = [];
        private readonly Dictionary<string, JsonElement> _declarations = [];
        private int _nextName, _nextExpr;
        private List<string> _pending = [];

        public ExportEdit(string text)
        {
            _lines = [.. text.TrimEnd('\n').Split('\n')];
            var nameText = new Dictionary<int, string> { [0] = "" };
            foreach (string line in _lines)
            {
                JsonElement record = JsonElement.Parse(line);
                if (record.TryGetProperty("in", out JsonElement nameId))
                {
                    int id = nameId.GetInt32();
                    bool isString = record.TryGetProperty("str", out JsonElement part);
                    if (!isString) part = record.GetProperty("num");
                    string prefix = nameText[part.GetProperty("pre").GetInt32()];
                    string component = isString
                        ? part.GetProperty("str").GetString()!
                        : part.GetProperty("i").GetRawText();
                    string full = (prefix.Length == 0 ? "" : prefix + ".") + component;
                    nameText[id] = full;
                    _names[full] = id;
                    _nextName = Math.Max(_nextName, id + 1);
                }
                else if (record.TryGetProperty("ie", out JsonElement exprId))
                {
                    _exprs[exprId.GetInt32()] = record.Clone();
                    _nextExpr = Math.Max(_nextExpr, exprId.GetInt32() + 1);
                }
                else if (!record.TryGetProperty("il", out _) && !record.TryGetProperty("meta", out _))
                {
                    foreach (JsonProperty kind in record.EnumerateObject())
                        if (kind.Value.TryGetProperty("name", out JsonElement declName))
                            _declarations[nameText[declName.GetInt32()]] = kind.Value.Clone();
                }
            }
        }

        public string Text => string.Join('\n', _lines) + "\n";

        /// <summary>Replaces the value of <paramref name="declaration"/> with the term built.</summary>
        public void SetValue(string declaration, Func<ExportEdit, int> value)
        {
            int at = _lines.FindIndex(line => line.StartsWith("{\"def\":", StringComparison.Ordinal)
                && JsonElement.Parse(line).GetProperty("def").GetProperty("name").GetInt32() == _names[declaration]);
            Assert.True(at >= 0, $"{declaration} is not a definition in the file");
            int newValue = value(this);
            string line = _lines[at];
            int valueId = JsonElement.Parse(line).GetProperty("def").GetProperty("value").GetInt32();
            _lines[at] = line.Replace($"\"value\":{valueId}}}", $"\"value\":{newValue}}}", StringComparison.Ordinal);
            Assert.NotEqual(line, _lines[at]);
            _lines.InsertRange(at, _pending);
            _pending = [];
        }

        /// <summary>Adds the declarations built, with their records, at the end of the file.</summary>
        public void Append(Action<ExportEdit> build)
        {
            build(this);
            _lines.AddRange(_pending);
            _pending = [];
        }

        public int ValueOf(string declaration) => _declarations[declaration].GetProperty("value").GetInt32();

        /// <summary>The type of the <paramref name="binder"/>-th binder of a declaration's type.</summary>
        public int ValueTypeOf(string declaration, int binder)
        {
            int e = _declarations[declaration].GetProperty("type").GetInt32();
            for (int i = 0; i < binder; i++) e = _exprs[e].GetProperty("forallE").GetProperty("body").GetInt32();
            return _exprs[e].GetProperty("forallE").GetProperty("type").GetInt32();
        }

        public int NewName(string component, string? under = null)
        {
            int id = _nextName++;
            int prefix = under is null ? 0 : _names[under];
            _pending.Add($$$"""{"in":{{{id}}},"str":{"pre":{{{prefix}}},"str":"{{{component}}}"}}""");
            return id;
        }

        /// <summary>The records of <paramref name="text"/> up to the one that declares <paramref name="declaration"/>.</summary>
        public static string Through(string text, string declaration)
        {
            var edit = new ExportEdit(text);
            int name = edit._names[declaration];
            int at = edit._lines.FindIndex(line =>
            {
                JsonElement record = JsonElement.Parse(line);
                foreach (JsonProperty kind in record.EnumerateObject())
                {
                    if (kind.Value.ValueKind != JsonValueKind.Object) continue;
                    if (kind.Value.TryGetProperty("name", out JsonElement n) && n.GetInt32() == name
                        && !record.TryGetProperty("ie", out _))
                        return true;
                    if (kind.Name == "inductive")
                        foreach (JsonElement type in kind.Value.GetProperty("types").EnumerateArray())
                            if (type.GetProperty("name").GetInt32() == name) return true;
                }
                return false;
            });
            Assert.True(at >= 0, $"{declaration} is not declared in the file");
            return string.Join('\n', edit._lines.GetRange(0, at + 1)) + "\n";
        }

        private int Name(string component) => _names.TryGetValue(component, out int id) ? id : _names[component] = NewName(component);

        /// <summary>Adds an expression record, given its body without the index.</summary>
        public int Expr(string body)
        {
            int id = _nextExpr++;
            _pending.Add("{" + body.Trim()[1..^1] + $",\"ie\":{id.ToString(CultureInfo.InvariantCulture)}}}");
            return id;
        }

        public void Declare(string record) => _pending.Add(record);

        public int Const(string name) => Expr($$$"""{"const":{"name":{{{_names[name]}}},"us":[]}}""");
        public int BVar(int index) => Expr($$$"""{"bvar":{{{index}}}}""");
        public int App(int fn, int arg) => Expr($$$"""{"app":{"arg":{{{arg}}},"fn":{{{fn}}}}}""");

        public int Lam(string binder, int type, int body)
            => Expr($$$"""{"lam":{"binderInfo":"default","body":{{{body}}},"name":{{{Name(binder)}}},"type":{{{type}}}}}""");

        public int Pi(string binder, int type, int body)
            => Expr($$$"""{"forallE":{"binderInfo":"default","body":{{{body}}},"name":{{{Name(binder)}}},"type":{{{type}}}}}""");
    }
}

public sealed class BuiltinExportTests(ValueKernelClassGuard guard) : BuiltinExportTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class BuiltinExportTests_TermKernel(ValueKernelClassGuard guard) : BuiltinExportTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
