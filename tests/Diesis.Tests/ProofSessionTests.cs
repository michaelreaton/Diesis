// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli.Session;
using Diesis.Cli;
using Diesis.Kernel;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A library that stays awake (<see cref="ProofSession"/>): each question gets the answer a
/// whole file gets, and nothing of a question reaches the next one.
/// </summary>
public sealed class ProofSessionTests : IDisposable
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-session-").FullName;

    // Small files, and several threads from the start of each.
    public ProofSessionTests() => CheckExport.FirstThreadStepsForTesting = 0;

    public void Dispose()
    {
        CheckExport.FirstThreadStepsForTesting = null;
        Directory.Delete(_dir, recursive: true);
    }

    private ProofSession Open(string export, CheckOptions? options = null)
    {
        string path = Path.Combine(_dir, Guid.NewGuid().ToString("N") + ".ndjson");
        File.WriteAllText(path, export);
        return ProofSession.Open(path, options);
    }

    // The package has no way in for tests, so that its reference assembly shows none.
    internal static CheckedBase Engine(ProofSession session)
        => (CheckedBase)typeof(ProofSession).GetField("_base", BindingFlags.NonPublic | BindingFlags.Instance)!.GetValue(session)!;

    private static MemoryStream Bytes(string text) => new MemoryStream(Encoding.UTF8.GetBytes(text));

    private static ProofSession OnGate(CheckOptions? options = null)
    {
        ProofSession session = ProofSession.Open(ExportText.FixturePath("gate-a.ndjson"), options);
        Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);
        return session;
    }

    private static CheckResult Accepted(ProofSession session, ExportBuilder question)
    {
        CheckResult result = session.Check(question.Stream);
        Assert.True(result.Verdict == CheckVerdict.Accepted, $"{result.Verdict} {result.FailedDeclaration}: {result.Reason}");
        return result;
    }

    private static CheckResult Rejected(ProofSession session, ExportBuilder question, string at)
    {
        CheckResult result = session.Check(question.Stream);
        Assert.True(result.Verdict == CheckVerdict.Rejected, $"{result.Verdict}: {result.Reason}");
        Assert.Equal(at, result.FailedDeclaration);
        Assert.NotEmpty(result.Reason);
        Assert.Empty(result.Declarations);
        Assert.Empty(result.Axioms);
        return result;
    }

    /// <summary><c>theorem name : (value : type) = value := rfl</c>, with constants for both.</summary>
    private static ExportBuilder Same(string name, string type, string left, string right)
    {
        var b = new ExportBuilder();
        return b.Theorem(name, b.Equal(b.Const(type), b.Const(left), b.Const(right)), b.Refl(b.Const(type), b.Const(left)));
    }

    // ---- what a question may do and what the answer says ----------------------------------------

    [Fact]
    public void A_theorem_over_the_base_is_checked_and_described()
    {
        ProofSession session = OnGate();
        Assert.True(session.Count > 30);

        CheckResult result = Accepted(session, Same("zero_is_zero", "Nat", "Nat.zero", "Nat.zero"));

        DeclarationInfo mine = Assert.Single(result.Declarations).Value;
        Assert.Equal(("zero_is_zero", DeclarationKind.Theorem, true), (mine.Name, mine.Kind, mine.IsProved));
        Assert.Empty(mine.Axioms);
        Assert.Empty(result.Axioms);
        Assert.Null(result.FailedDeclaration);
    }

    [Fact]
    public void A_question_is_answered_by_one_kernel_and_the_answer_says_so()
    {
        ProofSession session = OnGate();
        Assert.NotEmpty(session.Base.SecondOpinion);

        CheckResult accepted = Accepted(session, Same("zero_is_zero", "Nat", "Nat.zero", "Nat.zero"));
        CheckResult rejected = Rejected(session, Same("zero_is_one", "Nat", "Nat.zero", "Nat.succ"), "zero_is_one");

        Assert.All([accepted, rejected], answer =>
        {
            Assert.False(answer.CheckedTwice);
            Assert.Equal("The second kernel is not asked about a question to a session.", answer.SecondOpinion);
        });
    }

    [Fact]
    public void What_rests_on_an_axiom_of_the_base_says_so_and_is_not_proved()
    {
        ProofSession session = OnGate();
        var direct = new ExportBuilder();
        int statement = direct.Equal(direct.Const("Nat"), direct.Const("Nat.zero"), direct.Const("Nat.zero"));
        direct.Theorem("mine", session.Describe("t_myax")["t_myax"].Kind == DeclarationKind.Theorem ? statement : 0, direct.Const("t_myax"));

        // t_myax states (0 : Nat) = 0 with a literal, which is Nat.zero = Nat.zero to the kernel.
        CheckResult result = Accepted(session, direct);

        AxiomInfo axiom = Assert.Single(result.Declarations["mine"].Axioms);
        Assert.Equal(("myAx", false), (axiom.Name, axiom.IsStandard));
        Assert.False(result.Declarations["mine"].IsProved);
        Assert.Equal("myAx", Assert.Single(result.Axioms).Name);
        Assert.Equal(session.Base.Axioms.Single(a => a.Name == "myAx").Statement, axiom.Statement);
    }

    [Fact]
    public void A_base_with_an_unfinished_proof_marks_everything_that_rests_on_it()
    {
        // axiom sorryAx : False-like, as Lean writes it: (α : Sort u) → Bool → α. Here without the Bool.
        var b = new ExportBuilder();
        int u = b.Parameter("u");
        b.Axiom("sorryAx", b.Pi(b.Sort(u), b.Var(0)), "u");
        b.Axiom("P", b.Sort(0));
        b.Theorem("below", b.Const("P"), b.App(b.Const("sorryAx", 0), b.Const("P")));
        ProofSession session = Open(b.Text);
        Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);

        var q = new ExportBuilder();
        q.Theorem("above", q.Const("P"), q.Const("below"));
        q.Theorem("self", q.Pi(q.Const("P"), q.Const("P")), q.Lam(q.Const("P"), q.Var(0)));
        CheckResult result = Accepted(session, q);

        Assert.Equal(["P", "sorryAx"], result.Declarations["above"].Axioms.Select(a => a.Name));
        Assert.False(result.Declarations["above"].IsProved);
        Assert.Equal(["P"], result.Declarations["self"].Axioms.Select(a => a.Name));
        Assert.Equal(["P", "sorryAx"], result.Axioms.Select(a => a.Name));
        Assert.Equal(["P", "sorryAx"], session.Describe("below")["below"].Axioms.Select(a => a.Name));
    }

    [Fact]
    public void An_axiom_of_the_question_is_reported_and_a_standard_name_does_not_make_it_standard()
    {
        ProofSession session = Open(new ExportBuilder().Text);
        Assert.Equal((CheckVerdict.Accepted, 0), (session.Base.Verdict, session.Count));
        var q = new ExportBuilder();
        q.Axiom("propext", q.Pi(q.Sort(0), q.Var(0)));
        q.Theorem("all", q.Pi(q.Sort(0), q.Var(0)), q.Const("propext"));

        CheckResult result = Accepted(session, q);

        Assert.False(Assert.Single(result.Axioms).IsStandard);
        Assert.False(result.Declarations["all"].IsProved);
        Assert.False(result.Declarations["propext"].IsProved);
    }

    [Fact]
    public void Constants_of_the_base_are_described_as_a_whole_check_describes_them()
    {
        string[] names = ["t_none", "Nat.rec", "Quot.sound", "pick", "t_choice", "Iff.intro"];
        ProofSession session = OnGate(new CheckOptions { Names = names });

        IReadOnlyDictionary<string, DeclarationInfo> found = session.Describe([.. names, "nothing", "t_none.more"]);
        CheckResult along = session.Check(Same("mine", "Nat", "Nat.zero", "Nat.zero").Stream, new QuestionOptions { Names = names });

        Assert.Equal(names.Order(), found.Keys.Order());
        Assert.Equal(names.Length + 1, along.Declarations.Count);
        foreach (string name in names)
            foreach (DeclarationInfo info in (DeclarationInfo[])[found[name], along.Declarations[name]])
                AssertSame(session.Base.Declarations[name], info);
    }

    private static void AssertSame(DeclarationInfo expected, DeclarationInfo actual)
    {
        Assert.Equal((expected.Name, expected.Kind, expected.Statement, expected.IsProved), (actual.Name, actual.Kind, actual.Statement, actual.IsProved));
        Assert.Equal(expected.Axioms.Select(a => (a.Name, a.Statement, a.IsStandard)), actual.Axioms.Select(a => (a.Name, a.Statement, a.IsStandard)));
    }

    // ---- a question leaves nothing behind -------------------------------------------------------

    [Fact]
    public void What_a_question_declared_is_gone_for_the_next()
    {
        ProofSession session = OnGate();
        Accepted(session, Same("lemma", "Nat", "Nat.zero", "Nat.zero"));
        var use = new ExportBuilder();
        use.Theorem("use", use.Equal(use.Const("Nat"), use.Const("Nat.zero"), use.Const("Nat.zero")), use.Const("lemma"));

        Assert.Contains("lemma", Rejected(session, use, "use").Reason, StringComparison.Ordinal);
        Assert.Empty(session.Describe("lemma"));
    }

    [Fact]
    public void What_stood_before_the_rejected_declaration_is_gone_too()
    {
        ProofSession session = OnGate();
        ExportBuilder both = Same("good", "Nat", "Nat.zero", "Nat.zero");
        both.Theorem("bad", both.Equal(both.Const("Nat"), both.Const("Nat.zero"), both.Const("Nat.zero")), both.Const("Nat.zero"));
        Rejected(session, both, "bad");

        var use = new ExportBuilder();
        use.Theorem("use", use.Equal(use.Const("Nat"), use.Const("Nat.zero"), use.Const("Nat.zero")), use.Const("good"));
        Rejected(session, use, "use");
        Assert.Empty(session.Describe("good", "bad"));
        Accepted(session, Same("good", "Nat", "Nat.zero", "Nat.zero"));
        Accepted(session, Same("bad", "Nat", "Nat.zero", "Nat.zero"));
    }

    /// <summary>
    /// The same question twice, and between the two <c>c</c> has become another number. In both
    /// the terms get the same numbers, so a judgment that stayed would answer the second.
    /// </summary>
    [Fact]
    public void A_name_with_another_value_gets_another_answer()
    {
        ProofSession session = OnGate();
        ExportBuilder Question(bool zero)
        {
            var q = new ExportBuilder();
            int nat = q.Const("Nat"), none = q.Const("Nat.zero"), one = q.App(q.Const("Nat.succ"), none);
            q.Definition("c", nat, zero ? none : one);
            return q.Theorem("same", q.Equal(nat, q.Const("c"), none), q.Refl(nat, none));
        }

        for (int i = 0; i < 3; i++)
        {
            Accepted(session, Question(zero: true));
            Rejected(session, Question(zero: false), "same");
        }
    }

    [Fact]
    public void A_name_that_can_no_longer_be_unfolded_is_not_unfolded()
    {
        ProofSession session = OnGate();
        ExportBuilder Question(int kind)
        {
            var q = new ExportBuilder();
            int nat = q.Const("Nat"), none = q.Const("Nat.zero");
            if (kind == 0) q.Definition("c", nat, none);
            else if (kind == 1) q.Opaque("c", nat, none);
            else q.Axiom("c", nat);
            return q.Theorem("same", q.Equal(nat, q.Const("c"), none), q.Refl(nat, none));
        }

        foreach (int kind in (int[])[0, 1, 0, 2, 0])
            if (kind == 0) Accepted(session, Question(kind));
            else Rejected(session, Question(kind), "same");
    }

    /// <summary>
    /// A type with one constructor without arguments has one element, by definition. A type of
    /// the same name with two constructors has not.
    /// </summary>
    [Fact]
    public void A_type_with_the_name_of_an_earlier_one_has_its_own_rules()
    {
        ProofSession session = OnGate();
        ExportBuilder Question(params string[] constructors)
        {
            var q = new ExportBuilder();
            q.Enumeration("U", constructors);
            int type = q.Const("U");
            // ∀ x y : U, x = y
            return q.Theorem("all_same",
                q.Pi(type, q.Pi(type, q.Equal(type, q.Var(1), q.Var(0)))),
                q.Lam(type, q.Lam(type, q.Refl(type, q.Var(1)))));
        }

        for (int i = 0; i < 3; i++)
        {
            Accepted(session, Question("a"));
            Rejected(session, Question("a", "b"), "all_same");
        }
    }

    /// <summary>The recursor of a type computes by its own rules and not by those of an earlier type.</summary>
    [Fact]
    public void A_recursor_computes_by_the_rules_of_its_own_type()
    {
        ProofSession session = OnGate();
        ExportBuilder Question(string[] order, bool first)
        {
            var q = new ExportBuilder();
            q.Enumeration("E", order);
            int nat = q.Const("Nat"), none = q.Const("Nat.zero"), one = q.App(q.Const("Nat.succ"), none);
            // E.rec (fun _ => Nat) 0 1 E.a = 0 or 1
            int value = q.App(q.Const("E.rec", q.One), q.Lam(q.Const("E"), nat), none, one, q.Const("E.a"));
            int expected = first ? none : one;
            return q.Theorem("computes", q.Equal(nat, value, expected), q.Refl(nat, expected));
        }

        string[] ab = ["a", "b"], ba = ["b", "a"];
        for (int i = 0; i < 2; i++)
        {
            Accepted(session, Question(ab, first: true));
            Rejected(session, Question(ba, first: true), "computes");
            Accepted(session, Question(ba, first: false));
            Rejected(session, Question(ab, first: false), "computes");
        }
    }

    [Fact]
    public void A_family_refused_for_its_recursor_leaves_no_part_of_itself()
    {
        ProofSession session = OnGate();
        Rejected(session, new ExportBuilder().Enumeration("F", ["a", "b"], wrongRule: true), "F");

        foreach (string part in (string[])["F", "F.a", "F.b", "F.rec"])
        {
            Assert.Empty(session.Describe(part));
            var use = new ExportBuilder();
            int type = part == "F.rec" ? use.Const(part, use.One) : use.Const(part);
            Assert.Contains(part, Rejected(session, use.Definition("use", use.Sort(use.One), type), "use").Reason, StringComparison.Ordinal);
        }
        CheckResult right = Accepted(session, new ExportBuilder().Enumeration("F", ["a", "b"]));
        Assert.Equal(["F", "F.a", "F.b", "F.rec"], right.Declarations.Keys.Order(StringComparer.Ordinal));
        Accepted(session, new ExportBuilder().Enumeration("F", ["b"]));
        Accepted(session, new ExportBuilder().Enumeration("F", []));
        Assert.Empty(session.Describe("F"));
    }

    /// <summary>Lean's own axioms are assumed as any other is. What rests on them alone counts as proved.</summary>
    [Fact]
    public void No_axiom_counts_as_a_proof()
    {
        ProofSession session = OnGate();
        string[] axioms = ["propext", "Classical.choice", "Quot.sound"];
        IReadOnlyDictionary<string, DeclarationInfo> known = session.Describe([.. axioms, "t_choice", "rfl"]);
        foreach (string axiom in axioms)
        {
            Assert.Equal([axiom], known[axiom].Axioms.Select(static a => a.Name));
            Assert.True(known[axiom].Axioms[0].IsStandard);
            Assert.False(known[axiom].IsProved, axiom);
            // The server has its own answer to this and asks it of theorems alone. It has to be the same.
            Assert.False(new SessionConstant(axiom, ConstantKind.Axiom, default, [new SessionAxiom(axiom, default, IsStandard: true)], null).IsProved, axiom);
            Assert.True(new SessionConstant("t", ConstantKind.Theorem, default, [new SessionAxiom(axiom, default, IsStandard: true)], null).IsProved, axiom);
        }
        Assert.True(known["t_choice"].IsProved);
        Assert.False(known["rfl"].IsProved, "a definition is no proof either");
    }

    // ---- names -----------------------------------------------------------------------------------

    [Fact]
    public void A_name_of_the_base_cannot_be_declared_again()
    {
        ProofSession session = OnGate();
        // Of every kind of constant: axiom, definition, theorem, type, constructor, recursor, quotient.
        foreach (string name in (string[])["myAx", "rfl", "t_none", "Nat", "Nat.zero", "Nat.rec", "Quot", "Quot.lift", "Iff.intro", "Eq"])
        {
            DeclarationInfo before = session.Describe(name)[name];
            var theorem = new ExportBuilder();
            // None of them says this in the base, where t_none is True.intro itself: that would be the same declaration again.
            theorem.Theorem(name, theorem.Pi(theorem.Const("True"), theorem.Const("True")), theorem.Lam(theorem.Const("True"), theorem.Var(0)));
            Rejected(session, theorem, name);
            var axiom = new ExportBuilder();
            Rejected(session, axiom.Axiom(name, axiom.Pi(axiom.Const("True"), axiom.Const("True"))), name);
            var definition = new ExportBuilder();
            Rejected(session, definition.Definition(name, definition.Const("Nat"), definition.Const("Nat.zero")), name);
            Assert.Equal(CheckVerdict.Rejected, session.Check(new ExportBuilder().Enumeration(name, ["one"]).Stream).Verdict);
            AssertSame(before, session.Describe(name)[name]);
        }

        // A type of the question whose constructor or recursor is a constant of the base.
        foreach (string prefix in (string[])["Nat", "Iff"])
        {
            Assert.Equal(CheckVerdict.Rejected, session.Check(new ExportBuilder().Enumeration(prefix, ["zero", "intro"]).Stream).Verdict);
        }
        Accepted(session, Same("still", "Nat", "Nat.zero", "Nat.zero"));
    }

    private static ExportBuilder Colors()
    {
        var b = new ExportBuilder();
        b.Enumeration("Color", ["red", "blue"]);
        b.Axiom("ax", b.Const("Color"));
        b.Definition("pick", b.Const("Color"), b.Const("ax"));
        b.Opaque("hidden", b.Const("Color"), b.Const("pick"));
        return b;
    }

    [Fact]
    public void A_question_may_repeat_declarations_of_the_base_word_for_word()
    {
        ProofSession session = Open(Colors().Text);
        Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);
        ExportBuilder more = Colors();
        more.Definition("mine", more.Const("Color"), more.Const("hidden"));
        CheckResult result = Accepted(session, more);
        Assert.Equal(8, result.Declarations.Count);
        Assert.Equal("ax", Assert.Single(result.Declarations["mine"].Axioms).Name);
        AssertSame(session.Describe("hidden")["hidden"], result.Declarations["hidden"]);
        Accepted(session, Colors());

        ExportBuilder twice = Colors();
        twice.Axiom("ax", twice.Const("Color"));
        Rejected(session, twice, "ax");
    }

    /// <summary>What the base has under a name is that and nothing else, also where a whole file could state either.</summary>
    [Theory]
    [InlineData("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[]", "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[1]")]
    [InlineData("\"hints\":\"abbrev\"", "\"hints\":\"opaque\"")]
    [InlineData("\"hints\":\"abbrev\"", "\"hints\":{\"regular\":1}")]
    [InlineData("\"cidx\":1", "\"cidx\":0")]
    [InlineData("\"numFields\":0", "\"numFields\":1")]
    [InlineData("\"numIndices\":0,\"numNested\"", "\"numIndices\":1,\"numNested\"")]
    [InlineData("\"numMinors\":2", "\"numMinors\":1")]
    [InlineData("\"numMotives\":1", "\"numMotives\":2")]
    [InlineData("\"nfields\":0", "\"nfields\":1")]
    [InlineData("\"k\":false", "\"k\":true")]
    [InlineData("\"isRec\":false", "\"isRec\":true")]
    [InlineData("{\"opaque\":", "{\"thm\":")]
    public void What_differs_from_the_base_in_anything_is_refused(string stated, string other)
    {
        string right = Colors().Text;
        int at = right.IndexOf(stated, StringComparison.Ordinal);
        Assert.True(at > 0, right);
        string changed = right[..at] + other + right[(at + stated.Length)..];
        if (other == "{\"thm\":") changed = changed.Replace("\"isUnsafe\":false,\"levelParams\":[],\"name\":" + Number("hidden"), "\"levelParams\":[],\"name\":" + Number("hidden"), StringComparison.Ordinal);
        CheckResult result = Open(right).Check(Bytes(changed));
        Assert.True(result.Verdict == CheckVerdict.Rejected, $"{result.Verdict}: {result.Reason}\n{changed}");

        static string Number(string name) => Colors().Name(name).ToString(System.Globalization.CultureInfo.InvariantCulture);
    }

    [Fact]
    public void A_term_that_differs_from_the_base_is_refused_in_every_place()
    {
        ProofSession session = Open(Colors().Text);
        var other = new ExportBuilder();
        Rejected(session, other.Definition("pick", other.Const("Color"), other.Const("Color.red")), "pick");
        other = new ExportBuilder();
        Rejected(session, other.Opaque("hidden", other.Const("Color"), other.Const("ax")), "hidden");
        other = new ExportBuilder();
        Rejected(session, other.Axiom("ax", other.Sort(0)), "ax");
        Rejected(session, new ExportBuilder().Enumeration("Color", ["blue", "red"]), "Color");
        Rejected(session, new ExportBuilder().Enumeration("Color", ["red"]), "Color");
        Rejected(session, new ExportBuilder().Enumeration("Color", ["red", "blue", "green"]), "Color");
        Rejected(session, new ExportBuilder().Enumeration("Color", ["red", "blue"], wrongRule: true), "Color");
    }

    /// <summary>A theorem of the base with another statement or another proof is another declaration, also where the kernel would accept it.</summary>
    [Fact]
    public void A_theorem_of_the_base_is_repeated_with_its_own_statement_and_proof()
    {
        static ExportBuilder Library()
        {
            var b = new ExportBuilder();
            b.Axiom("P", b.Sort(0)).Definition("Q", b.Sort(0), b.Const("P")).Axiom("p", b.Const("P")).Axiom("q", b.Const("P"));
            return b.Theorem("holds", b.Const("P"), b.Const("p"));
        }
        ProofSession session = Open(Library().Text);
        Accepted(session, Library());
        foreach ((string statement, string proof) in ((string, string)[])[("Q", "p"), ("P", "q")])
        {
            var other = new ExportBuilder();
            Rejected(session, other.Theorem("holds", other.Const(statement), other.Const(proof)), "holds");
            // Under a name of its own each of them holds.
            other = new ExportBuilder();
            Accepted(session, other.Theorem("other", other.Const(statement), other.Const(proof)));
        }
    }

    [Theory]
    [InlineData("recs")]
    [InlineData("rules")]
    [InlineData("ctors")]
    public void A_type_of_the_base_is_repeated_with_all_its_parts(string part)
    {
        string right = Colors().Text, line = right.Split('\n').Single(static l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal));
        System.Text.Json.Nodes.JsonNode family = System.Text.Json.Nodes.JsonNode.Parse(line)!;
        System.Text.Json.Nodes.JsonNode parts = family["inductive"]!;
        System.Text.Json.Nodes.JsonArray list = (part == "rules" ? parts["recs"]![0]!["rules"] : parts[part])!.AsArray();
        list.RemoveAt(list.Count - 1);
        CheckResult result = Open(right).Check(Bytes(right.Replace(line, family.ToJsonString(), StringComparison.Ordinal)));
        Assert.True(result.Verdict == CheckVerdict.Rejected, $"{result.Verdict}: {result.Reason}");
        Assert.Equal("Color", result.FailedDeclaration);
    }

    [Fact]
    public void A_limit_of_steps_holds_for_its_question_alone()
    {
        ProofSession session = OnGate();
        Accepted(session, Same("still", "Nat", "Nat.zero", "Nat.zero"));
        CheckResult limited = session.Check(Same("still", "Nat", "Nat.zero", "Nat.zero").Stream, new QuestionOptions { StepLimit = 1 });
        Assert.Equal((CheckVerdict.Declined, "still"), (limited.Verdict, limited.FailedDeclaration));
        Accepted(session, Same("still", "Nat", "Nat.zero", "Nat.zero"));
    }

    [Fact]
    public void A_name_cannot_be_declared_twice_in_one_question_but_in_two()
    {
        ProofSession session = OnGate();
        ExportBuilder twice = Same("same", "Nat", "Nat.zero", "Nat.zero");
        twice.Theorem("same", twice.Const("True"), twice.Const("True.intro"));
        Rejected(session, twice, "same");

        string first = Accepted(session, Same("same", "Nat", "Nat.zero", "Nat.zero")).Declarations["same"].Statement;
        var other = new ExportBuilder();
        other.Theorem("same", other.Const("True"), other.Const("True.intro"));
        Assert.NotEqual(first, Accepted(session, other).Declarations["same"].Statement);
    }

    [Fact]
    public void Nothing_is_used_before_it_is_declared()
    {
        ProofSession session = OnGate();
        var q = new ExportBuilder();
        q.Theorem("first", q.Const("True"), q.Const("second"));
        q.Theorem("second", q.Const("True"), q.Const("first"));
        Assert.Contains("second", Rejected(session, q, "first").Reason, StringComparison.Ordinal);

        var self = new ExportBuilder();
        self.Theorem("self", self.Const("True"), self.Const("self"));
        Rejected(session, self, "self");
    }

    [Fact]
    public void A_universe_name_belongs_to_the_declaration_that_lists_it()
    {
        ProofSession session = OnGate();
        ExportBuilder Question(string listed, string used, string name = "id")
        {
            var q = new ExportBuilder();
            int sort = q.Sort(q.Parameter(used));
            return q.Definition(name, q.Pi(sort, q.Pi(q.Var(0), q.Var(1))), q.Lam(sort, q.Lam(q.Var(0), q.Var(0))), listed);
        }

        // u is a name of the base, w and x are new.
        foreach (string mine in (string[])["u", "w"])
        {
            Accepted(session, Question(mine, mine));
            Rejected(session, Question("x", mine), "id");
            Rejected(session, Question("x", mine), "id");
        }

        // The number of levels a constant takes is that of its own declaration, of this question.
        var none = new ExportBuilder();
        int type = none.Pi(none.Const("Nat"), none.Const("Nat"));
        none.Definition("id", type, none.Lam(none.Const("Nat"), none.Var(0)));
        none.Definition("use", type, none.Const("id"));
        Accepted(session, none);
        ExportBuilder one = Question("u", "u");
        one.Definition("use", one.Pi(one.Const("Nat"), one.Const("Nat")), one.App(one.Const("id"), one.Const("Nat")));
        Rejected(session, one, "use");
        ExportBuilder right = Question("u", "u");
        right.Definition("use", right.Pi(right.Const("Nat"), right.Const("Nat")), right.App(right.Const("id", right.One), right.Const("Nat")));
        Accepted(session, right);

        ExportBuilder repeated = new();
        repeated.Definition("twice", repeated.Sort(repeated.One), repeated.Const("Nat"), "w", "w");
        Rejected(session, repeated, "twice");
    }

    [Fact]
    public void Names_are_compared_by_their_components()
    {
        ProofSession session = OnGate();
        // Nat.zero as one component «Nat.zero» is another name, and is not declared.
        string text = new ExportBuilder().Text;
        string question = text + """
            {"in":1,"str":{"pre":0,"str":"Nat.zero"}}
            {"in":2,"str":{"pre":0,"str":"x"}}
            {"in":3,"str":{"pre":0,"str":"Nat"}}
            {"ie":0,"const":{"name":3,"us":[]}}
            {"ie":1,"const":{"name":1,"us":[]}}
            {"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}

            """;
        CheckResult result = session.Check(Bytes(question));
        Assert.Equal((CheckVerdict.Rejected, "x"), (result.Verdict, result.FailedDeclaration));
        Assert.Contains("«Nat.zero»", result.Reason, StringComparison.Ordinal);

        // Nat.1 with the number 1 and with the text "1".
        string both = text + """
            {"in":1,"str":{"pre":0,"str":"Nat"}}
            {"in":2,"num":{"i":1,"pre":1}}
            {"in":3,"str":{"pre":1,"str":"1"}}
            {"ie":0,"const":{"name":1,"us":[]}}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}

            """;
        result = session.Check(Bytes(both));
        Assert.Equal(CheckVerdict.Accepted, result.Verdict);
        Assert.Equal(2, result.Declarations.Count);
    }

    // ---- what ends a question early ---------------------------------------------------------------

    [Fact]
    public void A_question_can_be_cancelled_in_the_middle_of_a_declaration_and_the_session_goes_on()
    {
        ProofSession session = Open(LongProof(theorems: false).Text);
        Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);
        CheckedBase kept = Engine(session);
        using var stop = new CancellationTokenSource();
        kept.BeforeDeclarationForTesting = name =>
        {
            if (name == "slow") stop.CancelAfter(100);
        };

        Assert.Equal(stop.Token, Assert.ThrowsAny<OperationCanceledException>(
            () => session.Check(LongProof(theorems: true).Stream, new QuestionOptions { CancellationToken = stop.Token })).CancellationToken);
        kept.BeforeDeclarationForTesting = null;

        Assert.Empty(session.Describe("slow", "before"));
        CheckResult limited = session.Check(LongProof(theorems: true).Stream, new QuestionOptions { StepLimit = 5000 });
        Assert.Equal((CheckVerdict.Declined, "slow"), (limited.Verdict, limited.FailedDeclaration));
        Assert.Empty(limited.Declarations);
        var use = new ExportBuilder();
        Rejected(session, use.Definition("use", use.Const("T"), use.Const("before")), "use");
        var fine = new ExportBuilder();
        Accepted(session, fine.Definition("before", fine.Const("T"), fine.Const("t")));
        Assert.ThrowsAny<OperationCanceledException>(
            () => session.Check(fine.Stream, new QuestionOptions { CancellationToken = new CancellationToken(true) }));
    }

    // As in LibraryTests: slow compares 2^40 applications of c. The towers are the base, slow is the question.
    private static ExportBuilder LongProof(bool theorems)
    {
        var b = new ExportBuilder();
        int sort = b.Sort(b.One), big = b.Const("T"), function = b.Pi(big, big), t = b.Const("t");
        if (!theorems)
        {
            b.Axiom("T", sort).Axiom("t", big).Axiom("c", function).Axiom("P", b.Pi(big, sort));
            foreach (string name in (string[])["f", "g"])
            {
                b.Definition(name + "0", function, name == "f" ? b.Const("c") : b.Lam(big, b.App(b.Const("c"), b.Var(0))));
                for (int i = 1; i <= 40; i++)
                    b.Definition(name + i, function, b.Lam(big, b.App(b.Const(name + (i - 1)), b.App(b.Const(name + (i - 1)), b.Var(0)))));
            }
            return b.Axiom("p", b.App(b.Const("P"), b.App(b.Const("f40"), t)));
        }
        b.Definition("before", big, t);
        return b.Definition("slow", b.App(b.Const("P"), b.App(b.Const("g40"), t)), b.Const("p"));
    }

    [Fact]
    public void A_fault_in_the_checker_is_no_verdict_and_the_session_goes_on()
    {
        ProofSession session = OnGate();
        CheckedBase kept = Engine(session);
        ExportBuilder both = Same("first", "Nat", "Nat.zero", "Nat.zero");
        both.Theorem("second", both.Const("True"), both.Const("True.intro"));
        foreach (Exception planted in (Exception[])[new InvalidOperationException("planted"), new KeyNotFoundException(), new InvalidCastException()])
        {
            kept.BeforeDeclarationForTesting = name =>
            {
                if (name == "second") throw planted;
            };
            Assert.Throws<CheckerFaultException>(() => session.Check(both.Stream));
            kept.BeforeDeclarationForTesting = null;
            Assert.Empty(session.Describe("first"));
            Assert.Equal(2, Accepted(session, both).Declarations.Count);
        }

        kept.BeforeDeclarationForTesting = _ => throw new InsufficientMemoryException();
        Assert.Equal(CheckVerdict.Declined, session.Check(both.Stream).Verdict);
        kept.BeforeDeclarationForTesting = null;
        Accepted(session, both);
    }

    [Theory]
    [InlineData(0)]
    [InlineData(3)]
    public void A_variable_without_a_binder_is_rejected_and_gets_no_name(int variable)
    {
        ProofSession session = OnGate();
        var b = new ExportBuilder();
        b.Definition("open", b.Const("Nat"), b.Var(variable));
        CheckResult answer = session.Check(b.Stream);
        Assert.Equal(CheckVerdict.Rejected, answer.Verdict);
        string reason = answer.Reason;
        Assert.True(!reason.Contains("variable ", StringComparison.Ordinal) || reason.Contains($"variable #{variable} ", StringComparison.Ordinal), reason);
    }

    [Fact]
    public void What_is_no_export_or_for_another_Lean_is_answered_as_a_whole_file_is()
    {
        ProofSession session = OnGate();
        string good = Same("mine", "Nat", "Nat.zero", "Nat.zero").Text;
        string[] lines = good.TrimEnd('\n').Split('\n');
        (string Text, CheckVerdict Verdict)[] inputs =
        [
            ("", CheckVerdict.Declined), ("{", CheckVerdict.Rejected), (good + "{", CheckVerdict.Rejected),
            (string.Join('\n', lines[1..]), CheckVerdict.Declined),
            (good.Replace("\"" + LeanProfile.Version + "\"", "\"4.1.0\"", StringComparison.Ordinal), CheckVerdict.Declined),
            (good.Replace("\"thm\"", "\"lemma\"", StringComparison.Ordinal), CheckVerdict.Rejected),
        ];
        foreach ((string text, CheckVerdict verdict) in inputs)
        {
            CheckResult result = session.Check(Bytes(text));
            Assert.True(verdict == result.Verdict, $"{text} is {result.Verdict}: {result.Reason}");
            string path = Path.Combine(_dir, "whole.ndjson");
            File.WriteAllText(path, text);
            Assert.Equal(ProofChecker.Check(path).Verdict, result.Verdict);
            Assert.Empty(result.Declarations);
        }

        // A header and nothing else declares nothing, and the answer says so.
        CheckResult empty = session.Check(new ExportBuilder().Stream);
        Assert.Equal(CheckVerdict.Accepted, empty.Verdict);
        Assert.Empty(empty.Declarations);
    }

    [Fact]
    public void Wrong_arguments_and_files_that_are_not_there_throw()
    {
        ProofSession session = OnGate();
        Assert.Throws<FileNotFoundException>(() => session.Check(Path.Combine(_dir, "none.ndjson")));
        Assert.Throws<ArgumentNullException>(() => session.Check((Stream)null!));
        Assert.Throws<ArgumentNullException>(() => session.Check((string)null!));
        Assert.Throws<ArgumentOutOfRangeException>(() => session.Check(new ExportBuilder().Stream, new QuestionOptions { StepLimit = 0 }));
        Assert.Throws<ArgumentException>(() => session.Check(new ExportBuilder().Stream, new QuestionOptions { Names = ["a..b"] }));
        Assert.Throws<ArgumentException>(() => session.Describe("a..b"));
        Assert.Throws<ArgumentException>(() => ProofSession.Open(ExportText.FixturePath("gate-a.ndjson"), new CheckOptions { MemoryLimitBytes = long.MaxValue }));
        Assert.Throws<FileNotFoundException>(() => ProofSession.Open(Path.Combine(_dir, "none.ndjson")));
    }

    [Fact]
    public void Nothing_can_be_asked_of_a_base_that_was_not_accepted()
    {
        var bad = new ExportBuilder();
        bad.Axiom("P", bad.Sort(0)).Theorem("no", bad.Const("P"), bad.Const("P"));

        ProofSession session = Open(bad.Text);

        Assert.Equal((CheckVerdict.Rejected, "no", 0), (session.Base.Verdict, session.Base.FailedDeclaration, session.Count));
        Assert.Throws<InvalidOperationException>(() => session.Check(new ExportBuilder().Stream));
        Assert.Throws<InvalidOperationException>(() => session.Describe("P"));
    }

    [Fact]
    public void A_very_deep_term_is_checked()
    {
        ProofSession session = OnGate();
        var q = new ExportBuilder();
        int nat = q.Const("Nat"), succ = q.Const("Nat.succ"), value = q.Const("Nat.zero");
        for (int i = 0; i < 60_000; i++) value = q.App(succ, value);
        q.Definition("deep", nat, value);
        Accepted(session, q.Theorem("same", q.Equal(nat, q.Const("deep"), q.Nat("60000")), q.Refl(nat, value)));
    }

    // ---- many at once -------------------------------------------------------------------------------

    [Fact]
    public async Task Questions_at_the_same_time_get_the_answers_they_get_alone()
    {
        ProofSession session = OnGate(new CheckOptions { Threads = 3 });
        // Six questions that declare the same names differently, half of them wrong.
        ExportBuilder[] questions = [.. Enumerable.Range(0, 6).Select(i =>
        {
            var q = new ExportBuilder();
            q.Enumeration("U", i % 3 == 0 ? ["a"] : i % 3 == 1 ? ["a", "b"] : ["b", "a", "c"]);
            int type = q.Const("U"), a = q.Const("U.a"), other = i < 3 ? a : q.Const(i == 3 ? "U.a" : "U.b");
            q.Definition("c", type, a);
            return q.Theorem("same", q.Equal(type, q.Const("c"), other), q.Refl(type, other));
        })];
        string Say(CheckResult r) => string.Create(CultureInfo.InvariantCulture,
            $"{r.Verdict} {r.FailedDeclaration} {r.Reason} {string.Join(' ', r.Declarations.Values.OrderBy(d => d.Name, StringComparer.Ordinal).Select(d => d.Name + d.Statement))}");
        string[] alone = [.. questions.Select(q => Say(session.Check(q.Stream)))];
        Assert.Equal(4, alone.Count(a => a.StartsWith("Accepted", StringComparison.Ordinal)));
        Assert.Equal(3, alone.Distinct().Count(a => a.StartsWith("Accepted", StringComparison.Ordinal))); // the first and the fourth are one question

        await Task.WhenAll(Enumerable.Range(0, 8).Select(t => Task.Run(() =>
        {
            for (int i = 0; i < 60; i++)
            {
                int which = (i * 7 + t) % questions.Length;
                Assert.Equal(alone[which], Say(session.Check(questions[which].Stream)));
                if (i % 9 == t) Assert.Empty(session.Describe("U", "U.a", "same"));
            }
        })));
    }
}
