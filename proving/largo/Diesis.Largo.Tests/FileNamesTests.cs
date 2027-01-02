// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Text.Json.Nodes;
using Xunit;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo.Tests;

/// <summary>
/// Files that con-leche accepts, and what Lean says about them: <c>leanchecker --from-export</c> of Lean 4.37.1 was asked about each one.
/// What Lean refuses is rejected here as well. What Lean accepts although a line says something odd is accepted.
/// </summary>
public sealed class FileNamesTests : IDisposable
{
    private readonly string _folder = Directory.CreateTempSubdirectory().FullName;

    public void Dispose() => Directory.Delete(_folder, true);

    private (Verdict Verdict, string Reason) Check(params string[] lines)
    {
        string path = Path.Combine(_folder, "file.ndjson");
        File.WriteAllLines(path, lines);
        var checker = new Checker(AppContext.BaseDirectory);
        return (checker.Check(path), checker.Reason);
    }

    private static string[] Lines(string file) => File.ReadAllLines(Path.Combine(AppContext.BaseDirectory, file));

    private static int NumberOf(string[] lines, string name)
    {
        int number = 0;
        foreach (string part in name.Split('.')) number = JsonNode.Parse(lines.Single(l => l.Contains($"\"str\":{{\"pre\":{number},\"str\":\"{part}\"}}")))!["in"]!.GetValue<int>();
        return number;
    }

    private static int Block(string[] lines, string constructor)
    {
        int number = NumberOf(lines, constructor);
        return Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal) && l.Contains($"\"name\":{number},"));
    }

    /// <summary>Both are declarations that con-leche puts in front of a file that does not have them, so its check finds them. Lean finds nothing, and says for example: while replaying declaration 'rfl'.</summary>
    [Theory]
    [InlineData("Nat.zero", "Nat")]
    [InlineData("Eq.refl", "Eq")]
    public void WhatAFileUsesItDeclares(string constructor, string name)
    {
        string[] lines = Lines("sample.ndjson");
        Assert.Equal(Verdict.Accepted, Check(lines).Verdict);
        int block = Block(lines, constructor);
        string[] without = [.. lines[..block], .. lines[(block + 1)..]];
        (Verdict verdict, string reason) = Check(without);
        Assert.Equal(Verdict.Rejected, verdict);
        Assert.Matches($@"^the file uses {name}(\.\w+)* and does not declare it$", reason);

        // At the end it is there. con-leche brings it forward, and Lean looks for it as well.
        Assert.Equal(Verdict.Accepted, Check([.. without, lines[block]]).Verdict);
    }

    /// <summary>Lean says: Duplicate declaration: sorryAx. None of them is stored, so no check notices the second one.</summary>
    [Fact]
    public void AnUnusedSorryIsDeclaredOnlyOnce()
    {
        string[] lines =
        [
            """{"meta":{}}""",
            """{"in":1,"str":{"pre":0,"str":"sorryAx"}}""",
            """{"ie":0,"sort":0}""",
            """{"il":1,"succ":0}""",
            """{"ie":1,"sort":1}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
        ];
        Assert.Equal(Verdict.Accepted, Check(lines).Verdict);
        Assert.Equal((Verdict.Rejected, "sorryAx is declared twice"), Check([.. lines, lines[^1]]));
        Assert.Equal((Verdict.Rejected, "sorryAx is declared twice"), Check([.. lines, lines[^1].Replace("\"type\":0", "\"type\":1")]));
    }

    /// <summary>A name can stand in a type, in a value, in a rule and in a projection, and a number names the type <c>Nat</c>.</summary>
    [Theory]
    [InlineData("type")]
    [InlineData("value")]
    [InlineData("inside")]
    [InlineData("projection")]
    [InlineData("inside a projection")]
    [InlineData("number")]
    [InlineData("rule")]
    [InlineData("quotient")]
    public void EveryPartOfADeclarationIsLookedAt(string where)
    {
        var trees = new Trees(new Core());
        int none = trees.Tree(0);
        int sort = trees.Tree(2, none);
        int Name(string text) => trees.Tree(1, none, trees.Text(text));
        int Constant(string text, int type) => trees.Tree(0, Name(text), trees.List([]), type);
        int used = trees.Tree(3, Name("Nat"), trees.List([]));
        int term = where switch
        {
            "inside" => trees.Tree(7, sort, trees.Tree(5, sort, trees.Tree(4, sort, trees.Tree(6, used, sort))), sort),
            "projection" => trees.Tree(9, Name("Nat"), Trees.SmallNumber(0), sort),
            "inside a projection" => trees.Tree(9, Name("Third"), Trees.SmallNumber(0), used),
            "number" => trees.Tree(8, trees.Tree(0, Trees.SmallNumber(7))),
            _ => used,
        };
        int user = where switch
        {
            "type" => trees.Tree(1, Constant("User", term), sort, none),
            "rule" => trees.Tree(4, trees.List([trees.Tree(5, Constant("User", sort), none, none, none, trees.List([trees.Tree(0, none, none, none, term)]))]), none),
            "quotient" => trees.Tree(5, none, Constant("User", term)),
            _ => trees.Tree(2, Constant("User", sort), term),
        };
        int nat = trees.Tree(1, Constant("Nat", sort), sort, none);
        int other = trees.Tree(1, Constant("Other", sort), sort, none);
        int text = trees.Tree(2, Constant("Text", sort), trees.Tree(8, trees.Tree(1, trees.Text("seven"))));
        var names = new FileNames(trees);

        Assert.Null(names.Fault([user, nat], [nat, user]));
        Assert.Null(names.Fault([user, nat], [other, nat, user]));
        Assert.Equal("the file uses Nat and does not declare it", names.Fault([user], [nat, user]));
        Assert.Equal("the file uses Nat and does not declare it", names.Fault([other, text, user], [nat, other, text, user]));
        Assert.Null(names.Fault([other, text], [nat, other, text]));
    }

    /// <summary>
    /// The counts of a recursor are looked at one by one, whether the block says that it has nested types or not: Lean says Invalid recursor.
    /// con-leche only looks at their sum if it does. Lean finds out itself how many nested types and indices there are, and does not read what the type says.
    /// </summary>
    [Theory]
    [InlineData("sample.ndjson", "Nat.zero", Verdict.Accepted, "types 0 numNested", 1)]
    [InlineData("sample.ndjson", "Nat.zero", Verdict.Rejected, "types 0 numNested", 1, "recs 0 numMotives", 2, "recs 0 numMinors", 1)]
    [InlineData("sample.ndjson", "Nat.zero", Verdict.Rejected, "types 0 numNested", 1, "recs 0 numParams", 1, "recs 0 numMinors", 1)]
    [InlineData("sample.ndjson", "Nat.zero", Verdict.Accepted, "types 0 numIndices", 999)]
    [InlineData("sample.ndjson", "Sample.Tree.leaf", Verdict.Rejected, "types 0 numNested", 1, "recs 0 numMotives", 2, "recs 0 numMinors", 1)]
    [InlineData("nested.ndjson", "Nested.Plant.seed", Verdict.Accepted, "types 0 numNested", 2)]
    [InlineData("nested.ndjson", "Nested.Plant.seed", Verdict.Rejected, "recs 1 numMotives", 1, "recs 1 numMinors", 4)]
    [InlineData("nested.ndjson", "Nested.Plant.seed", Verdict.Rejected, "recs 0 numParams", 1, "recs 0 numMinors", 2)]
    public void TheCountsOfARecursorAreRight(string file, string constructor, Verdict expected, params object[] changes)
    {
        string[] lines = Lines(file);
        Assert.Equal(Verdict.Accepted, Check(lines).Verdict);
        int block = Block(lines, constructor);
        JsonNode line = JsonNode.Parse(lines[block])!;
        for (int i = 0; i < changes.Length; i += 2)
        {
            string[] place = ((string)changes[i]).Split(' ');
            JsonNode part = line["inductive"]![place[0]]![int.Parse(place[1])]!;
            Assert.NotEqual((int)changes[i + 1], part[place[2]]!.GetValue<int>());
            part[place[2]] = (int)changes[i + 1];
        }
        lines[block] = line.ToJsonString();

        (Verdict verdict, string reason) = Check(lines);
        Assert.Equal(expected, verdict);
        Assert.Equal(expected == Verdict.Accepted ? "" : $"line {block + 1}: a recursor has other counts than its block", reason);
    }

    /// <summary>
    /// Lean does not look at a recursor that says it is unsafe (<c>leanchecker</c> passes over it), so what it says about its counts is no reason to reject the file.
    /// Largo then asks what con-leche asks, whether the sum is right. And the mark excuses only the recursor that has it.
    /// </summary>
    [Theory]
    [InlineData(1, 1, 1, 4, Verdict.Accepted, "")]
    [InlineData(1, 1, 2, 4, Verdict.Rejected, "declaration ")]
    [InlineData(0, 1, 1, 4, Verdict.Rejected, "line ")]
    public void OnlyTheSumOfTheCountsIsAskedOfARecursorThatSaysItIsUnsafe(int marked, int changed, int motives, int minors, Verdict expected, string where)
    {
        string[] lines = Lines("nested.ndjson");
        int block = Block(lines, "Nested.Plant.seed");
        JsonNode line = JsonNode.Parse(lines[block])!;
        JsonNode recursors = line["inductive"]!["recs"]!;
        Assert.Equal((2, 2, 3), (recursors.AsArray().Count, (int)recursors[changed]!["numMotives"]!, (int)recursors[changed]!["numMinors"]!));
        recursors[marked]!["isUnsafe"] = true;
        recursors[changed]!["numMotives"] = motives;
        recursors[changed]!["numMinors"] = minors;
        lines[block] = line.ToJsonString();

        (Verdict verdict, string reason) = Check(lines);
        Assert.Equal(expected, verdict);
        Assert.StartsWith(where, reason, StringComparison.Ordinal);
    }

    /// <summary>Lean says: Name not found 77. Nothing uses the name of a variable, so con-leche does not ask. The second way of writing a line is for the general reader.</summary>
    [Theory]
    [InlineData("""{"ie":2,"lam":{"binderInfo":"default","body":0,"name":$,"type":1}}""")]
    [InlineData("""{"forallE":{"binderInfo":"default","body":0,"name":$,"type":1},"ie":2}""")]
    [InlineData("""{"ie":2,"letE":{"body":0,"name":$,"nondep":false,"type":1,"value":0}}""")]
    public void TheNameOfAVariableIsThere(string line)
    {
        string[] lines =
        [
            """{"meta":{}}""",
            """{"in":1,"str":{"pre":0,"str":"one"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":0}""",
            """{"ie":1,"sort":1}""",
            """{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}""",
        ];
        foreach (string one in new[] { line, line.Replace(":{", ": {") })
        {
            Assert.Equal(Verdict.Accepted, Check([.. lines, one.Replace("$", "0")]).Verdict);
            Assert.Equal(Verdict.Accepted, Check([.. lines, one.Replace("$", "1")]).Verdict);
            Assert.Equal((Verdict.Rejected, "line 7: nothing has the index 77"), Check([.. lines, one.Replace("$", "77")]));
        }
    }

    /// <summary>The same for the list of what was declared together. An empty one is right for Lean.</summary>
    [Theory]
    [InlineData("""{"def":{"all":[$],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}""", Verdict.Accepted)]
    [InlineData("""{"opaque":{"all":[$],"isUnsafe":false,"levelParams":[],"name":1,"type":1,"value":0}}""", Verdict.Accepted)]
    [InlineData("""{"thm":{"all":[$],"levelParams":[],"name":1,"type":2,"value":3}}""", Verdict.Accepted)]
    [InlineData("""{"def":{"all":[$],"hints":"abbrev","levelParams":[],"name":1,"safety":"unsafe","type":1,"value":0}}""", Verdict.Declined)]
    public void WhatWasDeclaredTogetherIsThere(string line, Verdict expected)
    {
        string[] lines =
        [
            """{"meta":{}}""",
            """{"in":1,"str":{"pre":0,"str":"one"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":0}""",
            """{"ie":1,"sort":1}""",
            """{"bvar":0,"ie":4}""",
            """{"bvar":1,"ie":7}""",
            """{"forallE":{"binderInfo":"default","body":7,"name":0,"type":4},"ie":5}""",
            """{"forallE":{"binderInfo":"default","body":5,"name":0,"type":0},"ie":2}""",
            """{"ie":6,"lam":{"binderInfo":"default","body":4,"name":0,"type":4}}""",
            """{"ie":3,"lam":{"binderInfo":"default","body":6,"name":0,"type":0}}""",
        ];
        foreach (string names in new[] { "", "1", "0,1" }) Assert.Equal(expected, Check([.. lines, line.Replace("$", names)]).Verdict);
        Assert.Equal((Verdict.Rejected, "line 12: nothing has the index 77"), Check([.. lines, line.Replace("$", "1,77")]));
    }

    /// <summary>Lean knows three words, and says about others: Unknown safety parameter. Only with two of them a file says that a definition is not safe, which is not supported.</summary>
    [Theory]
    [InlineData("safe", Verdict.Accepted)]
    [InlineData("unsafe", Verdict.Declined)]
    [InlineData("partial", Verdict.Declined)]
    [InlineData("Safe", Verdict.Rejected)]
    [InlineData("", Verdict.Rejected)]
    public void OnlyThreeWordsSayHowSafeADefinitionIs(string safety, Verdict expected) =>
        Assert.Equal(expected, Check(
            """{"meta":{}}""",
            """{"in":1,"str":{"pre":0,"str":"one"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":0}""",
            """{"ie":1,"sort":1}""",
            $$$"""{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"{{{safety}}}","type":1,"value":0}}""").Verdict);

    /// <summary>A safe declaration may not use an unsafe type, and so none of its constructors and recursors. Here it is a value that has the wrong type as well, so nothing but the name is asked.</summary>
    [Theory]
    [InlineData("Sample.Tree")]
    [InlineData("Sample.Tree.leaf")]
    [InlineData("Sample.Tree.node")]
    [InlineData("Sample.Tree.rec")]
    public void NothingOfAnUnsafeTypeMayBeUsed(string used)
    {
        string[] lines = Lines("sample.ndjson");
        int block = Block(lines, "Sample.Tree.leaf");
        JsonNode line = JsonNode.Parse(lines[block])!;
        foreach (string list in new[] { "types", "ctors", "recs" }) foreach (JsonNode? one in line["inductive"]![list]!.AsArray()) one!["isUnsafe"] = true;
        lines = [.. lines[..block], line.ToJsonString()];
        Assert.Equal(Verdict.Declined, Check(lines).Verdict);
        Assert.Equal(Verdict.Rejected, Check([.. lines,
            """{"in":9999,"str":{"pre":0,"str":"user"}}""",
            $$$"""{"const":{"name":{{{NumberOf(lines, used)}}},"us":[]},"ie":9999}""",
            """{"def":{"all":[9999],"hints":"abbrev","levelParams":[],"name":9999,"safety":"safe","type":9999,"value":9999}}"""]).Verdict);
    }

    /// <summary>Lean does not read these. So a file that has them is as right for it as one that has not, and con-leche says the same.</summary>
    [Theory]
    [InlineData("ctors 0 isUnsafe", "true")]
    [InlineData("recs 0 isUnsafe", "true")]
    [InlineData("types 0 isRec", "false")]
    [InlineData("types 0 isReflexive", "true")]
    public void WhatLeanFindsOutItselfMayBeWrong(string place, string value)
    {
        string[] lines = Lines("sample.ndjson");
        int block = Block(lines, "Sample.Tree.leaf");
        JsonNode line = JsonNode.Parse(lines[block])!;
        string[] parts = place.Split(' ');
        JsonNode part = line["inductive"]![parts[0]]![int.Parse(parts[1])]!;
        Assert.NotEqual(value, part[parts[2]]!.ToJsonString());
        part[parts[2]] = JsonNode.Parse(value);
        lines[block] = line.ToJsonString();
        Assert.Equal(Verdict.Accepted, Check(lines).Verdict);
    }
}
