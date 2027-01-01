// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using Diesis.Rules;
using Xunit;

namespace Diesis.Largo.Tests;

/// <summary>The bytes of a text. <c>Texts.lean</c> says what the file has.</summary>
public sealed class TextTests : IDisposable
{
    private readonly string _path = Path.GetTempFileName();

    public void Dispose() => File.Delete(_path);

    private Checker Check(string text, string other, bool rules, Verdict expected)
    {
        string file = File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "texts.ndjson")), before = $"\"strVal\":\"{text}\"";
        Assert.Contains(before, file, StringComparison.Ordinal);
        File.WriteAllText(_path, file.Replace(before, $"\"strVal\":\"{other}\"", StringComparison.Ordinal));
        var checker = new Checker(AppContext.BaseDirectory) { UseRules = rules };
        Assert.Equal((expected, 284), (checker.Check(_path), checker.Declarations));
        return checker;
    }

    [Theory]
    [InlineData("aé€😀", "aé€😁")]
    [InlineData("aé€😀", "aé€")]
    [InlineData("", "a")]
    [InlineData("é", "è")]
    [InlineData("$", "$$")]
    public void AnotherTextHasOtherBytes(string text, string other)
    {
        foreach (bool rules in new[] { true, false })
        {
            Check(text, text, rules, Verdict.Accepted);
            Check(text, other, rules, Verdict.Rejected);
        }
    }

    /// <summary>Only declarations with a name that con-leche looks at itself are left to the interpreter.</summary>
    [Fact]
    public void TheRulesAnswerForDeclarationsWithTexts()
    {
        Answers answers = Check("", "", true, Verdict.Accepted).Answers!;
        Assert.Equal(["the interpreter refuses the declaration with these answers"], answers.Refused.Keys);
    }

    [Fact]
    public void ATextOpensOnlyToItsOwnBytes()
    {
        Answers answers = Check("", "", true, Verdict.Accepted).Answers!;
        Diesis.Rules.Rules rules = answers.Core;
        var trees = new Trees(rules);
        int none = trees.Tree(0), zero = trees.Tree(1, trees.Tree(0), none);
        int Name(params string[] parts) => parts.Aggregate(trees.Tree(0), (before, part) => trees.Tree(1, before, trees.Text(part)));
        int Constant(int levels, params string[] parts) => trees.Tree(3, Name(parts), levels);
        int Apply(params int[] terms) => terms.Aggregate((function, argument) => trees.Tree(4, function, argument));
        int Text(string text) => trees.Tree(8, trees.Tree(1, trees.Text(text)));
        int Part(string structure, int field, int of) => answers.PairOf(Projection(structure, field, of));
        int Projection(string structure, int field, int of) => trees.Tree(9, Name(structure), trees.Number(field), of);
        int Bytes(params int[] bytes)
        {
            int type = Constant(none, "UInt8"), list = Apply(Constant(zero, "List", "nil"), type);
            foreach (int number in bytes.Reverse()) list = Apply(Constant(zero, "List", "cons"), type, Apply(Constant(none, "UInt8", "ofNat"), trees.Tree(8, trees.Tree(0, trees.Number(number)))), list);
            return answers.PairOf(Apply(Constant(zero, "Array", "mk"), type, list));
        }
        int Term(int pair) => rules.PairAt(pair).Term;
        int Open(int field, int list) => rules.TextOpens(0, Term(field), 0, field, list);

        int field = Part("ByteArray", 0, Projection("String", 0, Text("é"))), list = Bytes(195, 169);
        Fact fact = rules.Fact(Open(field, list));
        Assert.Equal((Says.Reduces, Term(field), Term(list)), (fact.Kind, fact.Left, fact.Right));

        foreach (int[] wrong in (int[][])[[], [195], [169, 195], [195, 168], [195, 169, 0], [195, 425]]) Assert.Equal(0, Open(field, Bytes(wrong)));
        foreach (int other in new[]
                 {
                     Part("ByteArray", 0, Projection("String", 0, Text("è"))), Part("ByteArray", 0, Projection("String", 1, Text("é"))), Part("ByteArray", 1, Projection("String", 0, Text("é"))),
                     Part("String", 0, Projection("String", 0, Text("é"))), Part("ByteArray", 0, Projection("ByteArray", 0, Text("é"))), Part("ByteArray", 0, Text("é")), Part("String", 0, Text("é")), list, 0, -1, int.MaxValue,
                 })
        {
            Assert.Equal(0, Open(other, list));
            // The pair is right, and the term is another one.
            Assert.Equal(0, rules.TextOpens(0, Term(other), 0, field, list));
        }
        foreach (int other in new[] { field, 0, -1, int.MaxValue }) Assert.Equal(0, Open(field, other));
        // A step before this one has to end here, and one inside has to begin there.
        int opens = Open(field, list);
        Assert.Equal(0, rules.TextOpens(opens, Term(field), 0, field, list));
        Assert.Equal(0, rules.TextOpens(0, Term(field), opens, field, list));

        // "let b := list; term" reduces to the term.
        int values = rules.AddValues(rules.AddNoValues(), Term(list));
        int Let(int term) => rules.AddLet(Term(list), Term(list), term);
        int Reduces(int let) => rules.LetValue(0, let, values, 0);
        int before = Let(Term(field)), first = Reduces(before);
        fact = rules.Fact(rules.TextOpens(first, Term(field), 0, field, list));
        Assert.Equal((Says.Reduces, before, Term(list)), (fact.Kind, fact.Left, fact.Right));
        // The projection is out of something that reduces to the first field of the text.
        Node node = rules.Term(Term(field));
        int inside = Let(node.Third), outside = rules.AddProjection(node.First, 0, inside), reduces = Reduces(inside);
        fact = rules.Fact(rules.TextOpens(0, outside, reduces, field, list));
        Assert.Equal((Says.Reduces, outside, Term(list)), (fact.Kind, fact.Left, fact.Right));
        // Both at once.
        before = Let(outside);
        first = Reduces(before);
        fact = rules.Fact(rules.TextOpens(first, outside, reduces, field, list));
        Assert.Equal((Says.Reduces, before, Term(list)), (fact.Kind, fact.Left, fact.Right));

        // It reduces to the field of another text, or it is not said to what.
        int another = Let(rules.Term(Term(Part("ByteArray", 0, Projection("String", 0, Text("è"))))).Third), outsideAnother = rules.AddProjection(node.First, 0, another);
        Assert.NotEqual(0, Reduces(another));
        foreach (int wrong in new[] { 0, first, Reduces(another), -1, int.MaxValue }) Assert.Equal(0, rules.TextOpens(0, outside, wrong, field, list));
        Assert.Equal(0, rules.TextOpens(0, outsideAnother, Reduces(another), field, list));
        foreach (int wrong in new[] { reduces, Reduces(another), -1, int.MaxValue }) Assert.Equal(0, rules.TextOpens(wrong, outside, reduces, field, list));
    }

    /// <summary>Whatever else has a text inside does not open, and the search goes on without this step.</summary>
    [Fact]
    public void TheSearchOpensOnlyTheBytesOfAText()
    {
        Answers answers = Check("", "", true, Verdict.Accepted).Answers!;
        var trees = new Trees(answers.Core);
        int none = trees.Tree(0);
        int Term(params (string Structure, int Field)[] projections)
        {
            int term = trees.Tree(8, trees.Tree(1, trees.Text("é")));
            foreach ((string structure, int field) in projections) term = trees.Tree(9, trees.Tree(1, none, trees.Text(structure)), trees.Number(field), term);
            return answers.Core.PairAt(answers.PairOf(term)).Term;
        }
        int Reduce(int term) => new Search(answers.Steps).ReduceFully(term);
        int bytes = Term(("String", 0), ("ByteArray", 0));
        Assert.Equal((Says.Reduces, bytes), (answers.Core.Fact(Reduce(bytes)).Kind, answers.Core.Fact(Reduce(bytes)).Left));
        foreach (int other in new[] { Term(("String", 0), ("Subtype", 0)), Term(("Subtype", 0), ("ByteArray", 0)), Term(("String", 0), ("String", 0)), Term(("ByteArray", 0), ("ByteArray", 0)), Term(("String", 1), ("ByteArray", 0)), Term(("String", 0), ("ByteArray", 1)), Term(("String", 0)) }) Assert.Equal(0, Reduce(other));
    }

    /// <summary>Where the search has stopped is said only of the declaration at which it did.</summary>
    [Fact]
    public void TheTraceSaysNothingAboutAnEarlierRefusal()
    {
        var rules = new Diesis.Rules.Rules();
        var trees = new Trees(rules);
        rules.UsePins(trees.List([]));
        using var trace = new StringWriter();
        var answers = new Answers(rules, new Trees(rules) { GivesParts = true }) { Trace = trace };
        int none = trees.Tree(0), proposition = trees.Tree(2, none);
        // The first value is a free variable, which has no place in a file, and the second one has another type.
        foreach ((string name, int value) in new[] { ("first", trees.Tree(1, none)), ("second", proposition) })
        {
            Assert.False(answers.TryDeclare(trees.Tree(2, trees.Tree(0, trees.Tree(1, none, trees.Text(name)), none, proposition), value)));
        }
        string[] lines = trace.ToString().Split(trace.NewLine);
        Assert.Equal(3, lines.Length);
        Assert.Matches(@"^  \.first: a free variable, terms \d+ facts \d+ .*TryDeclare", lines[0]);
        Assert.Matches(@"^  \.second: the value has another type, terms \d+ facts \d+ $", lines[1]);
    }

    [Fact]
    public void ATextOpensToNothingBeforeTextsAreDeclared()
    {
        var rules = new Diesis.Rules.Rules();
        var trees = new Trees(rules);
        rules.UsePins(trees.List([]));
        var answers = new Answers(rules, new Trees(rules) { GivesParts = true });
        int none = trees.Tree(0), zero = trees.Number(0), text = trees.Text("");
        int Name(string name) => trees.Tree(1, none, trees.Text(name));
        int field = answers.PairOf(trees.Tree(9, Name("ByteArray"), zero, trees.Tree(9, Name("String"), zero, trees.Tree(8, trees.Tree(1, text)))));
        int levels = trees.Tree(1, none, none), type = trees.Tree(3, Name("UInt8"), none);
        int list = trees.Tree(4, trees.Tree(3, trees.Tree(1, Name("List"), trees.Text("nil")), levels), type);
        int data = answers.PairOf(trees.Tree(4, trees.Tree(4, trees.Tree(3, trees.Tree(1, Name("Array"), trees.Text("mk")), levels), type), list));
        Assert.NotEqual(0, rules.PairAt(field).Term);
        Assert.Equal(0, rules.TextOpens(0, rules.PairAt(field).Term, 0, field, data));
    }
}
