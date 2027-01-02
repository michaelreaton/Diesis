// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Text;
using System.Text.Json.Nodes;
using System.Threading;
using Diesis.Rules;
using Xunit;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo.Tests;

/// <summary>The whole way from a file to a verdict. <c>sample.ndjson</c> was made from <c>Sample.lean</c>.</summary>
public sealed class CheckerTests : IDisposable
{
    private readonly string _folder = Directory.CreateTempSubdirectory().FullName;

    public void Dispose() => Directory.Delete(_folder, true);

    [Fact]
    public void AcceptsAFileOfLean()
    {
        (Verdict verdict, Checker checker) = Check(Sample());
        Assert.Equal(("", Verdict.Accepted), (checker.Reason, verdict));
        // Five basic declarations come before every file, and the file has two of them itself.
        Assert.Equal((34, 37), (checker.Declarations, checker.Accepted));
    }

    [Fact]
    public void WhatLevelsMakeOfTheTypesOfConstantsStays()
    {
        (Verdict verdict, Checker checker) = Check(Sample());
        Assert.Equal(Verdict.Accepted, verdict);
        Assert.InRange(checker.Answers!.KeptLevelFacts, 1, int.MaxValue);
    }

    /// <summary>The kernel of Lean refuses a power or a shift if its second number does not fit into 32 bits, or if the result would be too large. So a true theorem about one is rejected, too.</summary>
    [Theory]
    [InlineData("power", "7", "13", "96889010407", Verdict.Accepted)]
    [InlineData("power", "7", "13", "96889010408", Verdict.Rejected)]
    [InlineData("power", "1", "4294967295", "1", Verdict.Accepted)]
    [InlineData("power", "1", "4294967296", "1", Verdict.Rejected)]
    [InlineData("power", "0", "4294967295", "0", Verdict.Accepted)]
    [InlineData("power", "0", "4294967296", "0", Verdict.Rejected)]
    [InlineData("power", "0", "0", "1", Verdict.Accepted)]
    [InlineData("power", "2", "4294967295", "0", Verdict.Rejected)]
    [InlineData("shift", "5", "11", "10240", Verdict.Accepted)]
    [InlineData("shift", "5", "11", "10241", Verdict.Rejected)]
    [InlineData("shift", "0", "4294967296", "0", Verdict.Accepted)]
    [InlineData("shift", "1", "4294967296", "0", Verdict.Rejected)]
    public void APowerAndAShiftAreAsLargeAsInLean(string theorem, string first, string second, string result, Verdict expected)
    {
        string[] numbers = theorem == "power" ? ["7", "13", "96889010407"] : ["5", "11", "10240"], others = [first, second, result];
        string text = File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "powers.ndjson")), path = Path.Combine(_folder, "file.ndjson");
        for (int i = 0; i < 3; i++) text = text.Replace($"\"natVal\":\"{numbers[i]}\"", $"\"natVal\":\"{others[i]}\"");
        File.WriteAllText(path, text);
        Assert.Equal(expected, new Checker(AppContext.BaseDirectory).Check(path));
        Assert.Equal(expected, new Checker(AppContext.BaseDirectory) { UseRules = false }.Check(path));
    }

    [Fact]
    public void AProgramInAFileChangesNothing()
    {
        // The program is in the assembly. This is what an older version would have read.
        int[] numbers = Machines.Numbers("Code");
        int[] changed = [.. numbers];
        changed[ProgramTests.ComparisonWithItself] = numbers[ProgramTests.ComparisonWithItself - 1];
        foreach (int[] program in new[] { changed, numbers[..^2] })
        {
            File.Copy(Path.Combine(AppContext.BaseDirectory, "prelude.trees"), Path.Combine(_folder, "prelude.trees"), true);
            File.WriteAllText(Path.Combine(_folder, "program.words"), string.Join(' ', program));
            string path = Path.Combine(_folder, "file.ndjson");
            File.WriteAllLines(path, ProgramTests.WrongTheorem);
            Assert.Equal(Verdict.Rejected, new Checker(_folder).Check(path));
        }
    }

    [Fact]
    public void AFileThatIsTooLargeIsDeclinedAndNotRejected()
    {
        // The machine throws the same exception for "full" as for "wrong", so the reader must stop before.
        string path = Path.Combine(_folder, "file.ndjson");
        File.WriteAllLines(path, Sample());
        var machine = new Core();
        int cells = machine.Cells();
        Assert.Equal(34, ExportFile.Read(new Trees(machine), path).Count);
        int needed = machine.Cells() - cells;
        machine = new Core();
        Assert.Equal(34, ExportFile.Read(new Trees(machine, cells + needed), path).Count);
        Assert.Throws<DeclinedException>(() => ExportFile.Read(new Trees(new Core(), cells + needed / 2), path));
        Assert.Equal(Verdict.Declined, new Checker(AppContext.BaseDirectory) { MostCells = cells + needed }.Check(path));
    }

    [Fact]
    public void AnUnusedSorryIsCountedAndNotStored()
    {
        // As con-leche: one that nothing uses is accepted, and it is never stored. A second one is refused, as Lean does (FileNamesTests).
        (Verdict verdict, Checker checker) = Check([.. s_sorry, Sorry]);
        Assert.Equal((Verdict.Accepted, 1), (verdict, checker.Declarations));
    }

    [Fact]
    public void AUsedSorryIsDeclinedOnlyIfItWasDeclaredBefore()
    {
        Assert.Equal(Verdict.Declined, Check([.. s_sorry, Sorry, UseOfSorry]).Verdict);
        Assert.Equal(Verdict.Rejected, Check([.. s_sorry, UseOfSorry]).Verdict);
        Assert.Equal(Verdict.Rejected, Check([.. s_sorry, UseOfSorry, Sorry]).Verdict);
    }

    [Fact]
    public void AFileWithoutDeclarationsSaysSo()
    {
        (Verdict verdict, Checker checker) = Check([Sample()[0]]);
        Assert.Equal((Verdict.Accepted, 0, "The file has no declaration."), (verdict, checker.Declarations, checker.Reason));
    }

    /// <summary>It may have been cut off, and then "accepted" would say too much.</summary>
    [Fact]
    public void AnEmptyFileIsDeclined()
    {
        (Verdict verdict, Checker checker) = CheckText("");
        Assert.Equal((Verdict.Declined, 0, "The file is empty."), (verdict, checker.Declarations, checker.Reason));
        Assert.Null(checker.Acceptance);
    }

    [Theory]
    [InlineData("ctors", "isUnsafe", "\"null\"")]
    [InlineData("ctors", "isUnsafe", "null")]
    [InlineData("recs", "isUnsafe", "\"null\"")]
    [InlineData("types", "isUnsafe", "\"null\"")]
    [InlineData("types", "isRec", "1")]
    [InlineData("types", "isReflexive", "\"false\"")]
    [InlineData("types", "numIndices", "\"0\"")]
    public void RejectsAFlagThatIsNoFlag(string part, string flag, string value)
    {
        string[] lines = Sample();
        int first = Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal));
        JsonNode line = JsonNode.Parse(lines[first])!;
        Assert.Equal(Verdict.Accepted, Check([.. lines[..first], line.ToJsonString()]).Verdict);
        line["inductive"]![part]![0]![flag] = JsonNode.Parse(value);
        (Verdict verdict, Checker checker) = Check([.. lines[..first], line.ToJsonString()]);
        Assert.Equal(Verdict.Rejected, verdict);
        Assert.StartsWith($"line {first + 1}:", checker.Reason);
    }

    [Theory]
    // The statement 2 + 2 = 4 gets the proof of p ∧ q → q ∧ p, and the other way round.
    [InlineData("Sample.two_and_two", "Sample.both")]
    [InlineData("Sample.both", "Sample.mirror_mirror")]
    public void RejectsATheoremWithTheProofOfAnotherOne(string theorem, string other)
    {
        string[] lines = Sample();
        int one = Theorem(lines, theorem);
        string proof = lines[Theorem(lines, other)].Split("\"value\":")[1];
        // At the end, where every term has been read.
        string wrong = lines[one].Split("\"value\":")[0] + "\"value\":" + proof;
        Assert.NotEqual(lines[one], wrong);
        lines[one] = "";
        Assert.Equal(Verdict.Rejected, Check([.. lines.Where(l => l != ""), wrong]).Verdict);
    }

    [Fact]
    public void RejectsAConstantThatIsNotThere()
    {
        string[] lines = Sample();
        int first = Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal) && l.Contains("\"numParams\":0"));
        Assert.Equal(Verdict.Rejected, Check([.. lines[..first], .. lines[(first + 1)..]]).Verdict);
    }

    /// <summary>The projection in <c>And.right</c> goes to a field that is not there, or names another structure, something that is no structure, or a structure without this field. The check only says that it has no entry for it, and the checker finds out what that means.</summary>
    [Theory]
    [InlineData("\"idx\":2", "And")]
    [InlineData("\"idx\":1073741824", "And")]
    [InlineData("\"idx\":1", "PProd")]
    [InlineData("\"idx\":0", "Eq")]
    [InlineData("\"idx\":0", "And.intro")]
    [InlineData("\"idx\":0", "Sample.mirror")]
    public void RejectsAProjectionThatIsNotThere(string index, string structure)
    {
        string[] lines = Sample();
        int theorem = Theorem(lines, "And.right");
        int place = Array.FindLastIndex(lines, theorem, l => l.Contains("\"proj\"", StringComparison.Ordinal));
        JsonNode line = JsonNode.Parse(lines[place])!;
        line["proj"]!["idx"] = JsonNode.Parse("{" + index + "}")!["idx"]!.DeepClone();
        line["proj"]!["typeName"] = NumberOfName(lines, structure);
        lines[place] = line.ToJsonString();
        (Verdict verdict, Checker checker) = Check(lines);
        Assert.Equal(Verdict.Rejected, verdict);
        Assert.StartsWith("a projection in declaration ", checker.Reason);
    }

    /// <summary>An unknown constant is rejected, and a text before the declarations for texts, or a declared <c>sorryAx</c>, is declined. If a block has more than one, the first one that the check comes to decides. The answers are those of con-leche's program.</summary>
    [Theory]
    [InlineData("types 0 ghost", Verdict.Rejected)]
    [InlineData("types 0 text", Verdict.Declined)]
    [InlineData("types 0 sorry", Verdict.Declined)]
    [InlineData("ctors 0 ghost", Verdict.Rejected)]
    [InlineData("ctors 0 text", Verdict.Declined)]
    [InlineData("ctors 0 sorry", Verdict.Declined)]
    [InlineData("ctors 1 ghost", Verdict.Rejected)]
    [InlineData("ctors 1 text", Verdict.Declined)]
    [InlineData("ctors 1 sorry", Verdict.Declined)]
    [InlineData("recs 0 ghost", Verdict.Rejected)]
    [InlineData("recs 0 text", Verdict.Rejected)]
    [InlineData("recs 0 sorry", Verdict.Rejected)]
    [InlineData("rules 1 ghost", Verdict.Rejected)]
    [InlineData("rules 1 text", Verdict.Rejected)]
    [InlineData("rules 1 sorry", Verdict.Declined)]
    [InlineData("ctors 0 ghost, ctors 1 sorry", Verdict.Rejected)]
    [InlineData("ctors 0 sorry, ctors 1 ghost", Verdict.Declined)]
    [InlineData("ctors 0 text, ctors 1 ghost", Verdict.Declined)]
    [InlineData("ctors 1 text, recs 0 ghost", Verdict.Declined)]
    public void TheFirstUnknownConstantOfABlockDecides(string places, Verdict expected)
    {
        string[] lines = Sample();
        int block = Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal));
        JsonNode line = JsonNode.Parse(lines[block])!;
        List<string> added =
        [
            """{"in":9001,"str":{"pre":0,"str":"Ghost"}}""",
            """{"in":9002,"str":{"pre":0,"str":"sorryAx"}}""",
            """{"ie":9000,"sort":0}""",
            """{"const":{"name":9001,"us":[]},"ie":9001}""",
            """{"const":{"name":9002,"us":[]},"ie":9002}""",
            """{"ie":9003,"strVal":"a text"}""",
            """{"bvar":0,"ie":9004}""",
            """{"forallE":{"binderInfo":"default","body":9004,"name":0,"type":9000},"ie":9005}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":9002,"type":9005}}""",
        ];
        int next = 9006;
        foreach (string[] place in places.Split(", ").Select(p => p.Split(' ')))
        {
            int unknown = place[2] switch { "ghost" => 9001, "sorry" => 9002, _ => 9003 };
            int index = int.Parse(place[1]);
            JsonNode inductive = line["inductive"]!;
            (JsonNode holder, string key) = place[0] == "rules" ? (inductive["recs"]![0]!["rules"]![index]!, "rhs") : (inductive[place[0]]![index]!, "type");
            // The constant goes into the type of the first variable, or in front of a term without one.
            JsonNode term = JsonNode.Parse(lines.Single(l => l.Contains($"\"ie\":{holder[key]}") && JsonNode.Parse(l)!["ie"]?.GetValue<int>() == holder[key]!.GetValue<int>()))!;
            string? binder = term["forallE"] is not null ? "forallE" : term["lam"] is not null ? "lam" : null;
            int inner = binder is null ? holder[key]!.GetValue<int>() : term[binder]!["type"]!.GetValue<int>();
            added.Add($$$"""{"ie":{{{next}}},"letE":{"body":{{{inner}}},"name":0,"nondep":false,"type":9000,"value":{{{unknown}}} } }""");
            if (binder is not null)
            {
                term[binder]!["type"] = next++;
                term["ie"] = next;
                added.Add(term.ToJsonString());
            }
            holder[key] = next++;
        }
        Assert.Equal(expected, Check([.. lines[..block], .. added, line.ToJsonString()]).Verdict);
    }

    /// <summary>The names of the three usual axioms and of three that Lean had up to 4.34, and what they say. Under such a name nothing else may be assumed.</summary>
    [Fact]
    public void AcceptsSixAxiomsInTheirOwnFormAndInNoOther()
    {
        string[] lines = File.ReadAllLines(Path.Combine(AppContext.BaseDirectory, "axioms.ndjson"));
        Assert.Equal(Verdict.Accepted, Check(lines).Verdict);
        int[] axioms = [.. Enumerable.Range(0, lines.Length).Where(i => lines[i].StartsWith("{\"axiom\"", StringComparison.Ordinal))];
        Assert.Equal(6, axioms.Length);
        foreach (int i in axioms)
        {
            // A proposition or a type that stands before it, and says something else.
            JsonNode changed = JsonNode.Parse(lines[i])!;
            changed["axiom"]!["type"] = (int)changed["axiom"]!["type"]! - 1;
            string[] file = [.. lines];
            file[i] = changed.ToJsonString();
            Assert.NotEqual(Verdict.Accepted, Check(file).Verdict);
            // The same under a name that it does not know.
            file[i] = lines[i];
            JsonNode name = JsonNode.Parse(lines[i])!["axiom"]!["name"]!;
            int at = Array.FindIndex(lines, line => line.StartsWith($"{{\"in\":{name},", StringComparison.Ordinal));
            file[at] = lines[at].Replace("\"str\":\"", "\"str\":\"my", StringComparison.Ordinal);
            Assert.Equal(Verdict.Declined, Check(file).Verdict);
        }
    }

    [Fact]
    public void DeclinesAnAxiomThatItDoesNotKnow() =>
        // ∀ (p : Prop), p
        Assert.Equal(Verdict.Declined, Check([
            Sample()[0],
            """{"in":1,"str":{"pre":0,"str":"everything"}}""",
            """{"ie":0,"sort":0}""",
            """{"bvar":0,"ie":1}""",
            """{"forallE":{"binderInfo":"default","body":1,"name":1,"type":0},"ie":2}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":2}}"""]).Verdict);

    [Theory]
    [InlineData("""{"ie":0,"sort":7}""")]
    [InlineData("""{"ie":0,"sort":0,"more":0}""")]
    [InlineData("""{"in":0,"str":{"pre":0,"str":"twice"}}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"pre":0,"str":"twice"}}""")]
    [InlineData("""{"meta":{}}""")]
    [InlineData("""{"in":1,"str":{"pre":0}}""")]
    [InlineData("""{"ie":0,"natVal":"-1"}""")]
    [InlineData("""{"ie":0,"natVal":"5\u0000"}""")]
    [InlineData("""{"ie":0,"natVal":" 5"}""")]
    [InlineData("{\"ie\":0,\"sort\":0}\0")]
    [InlineData("no object")]
    public void RejectsALineThatIsNotInTheFormat(string line)
    {
        (Verdict verdict, Checker checker) = Check([Sample()[0], line]);
        Assert.Equal(Verdict.Rejected, verdict);
        Assert.StartsWith("line 2:", checker.Reason);
    }

    [Fact]
    public void RejectsBytesThatAreNoText()
    {
        string path = Path.Combine(_folder, "bytes.ndjson");
        byte[] name = [.. Encoding.UTF8.GetBytes("{\"in\":1,\"str\":{\"pre\":0,\"str\":\""), 0xFF, .. Encoding.UTF8.GetBytes("\"}}\n")];
        File.WriteAllBytes(path, [.. Encoding.UTF8.GetBytes(Sample()[0] + "\n"), .. name]);
        Assert.Equal(Verdict.Rejected, new Checker(AppContext.BaseDirectory).Check(path));
    }

    /// <summary>What was remembered is only for speed.</summary>
    [Fact]
    public void ForgettingChangesNoAnswer()
    {
        string path = Path.Combine(AppContext.BaseDirectory, "sample.ndjson");
        var free = new Checker(AppContext.BaseDirectory);
        var forgetful = new Checker(AppContext.BaseDirectory) { MostAnswers = 0 };
        Assert.Equal((Verdict.Accepted, Verdict.Accepted), (free.Check(path), forgetful.Check(path)));
        // Every value is there once, so the same values take the same room.
        Assert.Equal((free.Declarations, free.Accepted, free.Cells), (forgetful.Declarations, forgetful.Accepted, forgetful.Cells));
    }

    [Fact]
    public void ACheckThatStopsEarlySaysSo()
    {
        var checker = new Checker(AppContext.BaseDirectory) { MostDeclarations = 7 };
        Assert.Equal((Verdict.Declined, 7), (checker.Check(Path.Combine(AppContext.BaseDirectory, "sample.ndjson")), checker.Accepted));
        Assert.Null(checker.Acceptance);
    }

    [Theory]
    [InlineData("1", Verdict.Accepted)]
    [InlineData("-7", Verdict.Accepted)]
    [InlineData("2.5", Verdict.Rejected)]
    [InlineData("1e3", Verdict.Rejected)]
    public void TheHeaderHasOnlyIntegers(string number, Verdict expected) =>
        Assert.Equal(expected, Check(["{\"meta\":{\"extra\":[" + number + "]}}"]).Verdict);

    [Theory]
    [InlineData("-0", Verdict.Accepted)]
    [InlineData("-1", Verdict.Rejected)]
    [InlineData("0.0", Verdict.Rejected)]
    public void MinusZeroIsZero(string number, Verdict expected) =>
        Assert.Equal(expected, Check([Sample()[0], "{\"ie\":0,\"sort\":" + number + "}"]).Verdict);

    private const string Sorry = """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":2}}""";
    private const string UseOfSorry = """{"thm":{"levelParams":[],"name":2,"type":2,"value":3}}""";

    /// <summary>The names <c>sorryAx</c> and <c>u</c>, the type <c>∀ (p : Prop), p</c> and the constant <c>sorryAx</c>.</summary>
    private static readonly string[] s_sorry =
    [
        Sample()[0],
        """{"in":1,"str":{"pre":0,"str":"sorryAx"}}""",
        """{"in":2,"str":{"pre":0,"str":"u"}}""",
        """{"ie":0,"sort":0}""",
        """{"bvar":0,"ie":1}""",
        """{"forallE":{"binderInfo":"default","body":1,"name":0,"type":0},"ie":2}""",
        """{"const":{"name":1,"us":[]},"ie":3}""",
    ];

    private static string[] Sample() => File.ReadAllLines(Path.Combine(AppContext.BaseDirectory, "sample.ndjson"));

    /// <summary>The line of this theorem.</summary>
    private static int Theorem(string[] lines, string name)
    {
        int number = NumberOfName(lines, name);
        return Array.FindIndex(lines, l => l.StartsWith("{\"thm\"", StringComparison.Ordinal) && l.Contains($"\"name\":{number},"));
    }

    /// <summary>The number that the file gives this name.</summary>
    private static int NumberOfName(string[] lines, string name)
    {
        int number = 0;
        foreach (string part in name.Split('.')) number = JsonNode.Parse(lines.Single(l => l.Contains($"\"str\":{{\"pre\":{number},\"str\":\"{part}\"}}")))!["in"]!.GetValue<int>();
        return number;
    }

    [Theory]
    [InlineData("""{"meta":{"\ud800":0}}""")]
    [InlineData("""{"meta":{"\udc00":0}}""")]
    [InlineData("""{"meta":{"":"\ud800"}}""")]
    [InlineData("""{"meta":{"":["\udc00"]}}""")]
    public void EveryTextOfTheHeaderIsAText(string header) => Assert.Equal(Verdict.Rejected, CheckText(header).Verdict);

    [Theory]
    [InlineData("{\"meta\":{}}\r ", Verdict.Accepted)]
    [InlineData("{\r\"meta\":{}}", Verdict.Accepted)]
    [InlineData("\r{\"meta\":{}}", Verdict.Accepted)]
    [InlineData("{\"meta\":{}}\r\n{\"ie\":0,\"sort\":0}\r\n", Verdict.Accepted)]
    [InlineData("{\"meta\":{}}\r{\"ie\":0,\"sort\":0}", Verdict.Rejected)]
    [InlineData("{\"meta\":{}}\n\n", Verdict.Rejected)]
    [InlineData("\n", Verdict.Rejected)]
    [InlineData("", Verdict.Declined)]
    public void OnlyALineFeedEndsALine(string text, Verdict expected) => Assert.Equal(expected, CheckText(text).Verdict);

    [Theory]
    [InlineData(65)]
    [InlineData(100_000)]
    public void AHeaderMayBeDeep(int depth) =>
        Assert.Equal(Verdict.Accepted, CheckText("{\"meta\":{\"\":" + new string('[', depth) + new string(']', depth) + "}}").Verdict);

    [Fact]
    public void ALineMayBeLong() =>
        Assert.Equal(Verdict.Accepted, CheckText("{\"meta\":{\"\":\"" + new string('x', 300_000) + "\"}}\n{\"ie\":0,\"sort\":0}").Verdict);

    /// <summary>The list of a definition has to name what is there, as Lean asks. A list of the whole block is no part of the format, and Lean does not read it. Both have to be numbers.</summary>
    [Theory]
    [InlineData("def", "[1]", Verdict.Accepted)]
    [InlineData("def", "[2]", Verdict.Rejected)]
    [InlineData("def", "[\"2\"]", Verdict.Rejected)]
    [InlineData("inductive", "[99]", Verdict.Accepted)]
    [InlineData("inductive", "99", Verdict.Rejected)]
    public void AListOfNamesIsLookedUpWhereLeanDoesSo(string kind, string all, Verdict expected)
    {
        string[] lines = Sample();
        lines = lines[..(Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal)) + 1)];
        if (kind == "def") lines = [.. s_types, """{"def":{"levelParams":[],"name":1,"type":1,"safety":"safe","value":0}}"""];
        JsonNode line = JsonNode.Parse(lines[^1])!;
        line[kind]!["all"] = JsonNode.Parse(all);
        lines[^1] = line.ToJsonString();
        Assert.Equal(expected, Check(lines).Verdict);
    }

    /// <summary>A declaration that is not safe is not supported. But a safe one that uses it is wrong, wherever it stands.</summary>
    [Theory]
    [InlineData("partial", 2, Verdict.Rejected)]
    [InlineData("unsafe", 2, Verdict.Rejected)]
    [InlineData("unsafe", 0, Verdict.Declined)]
    [InlineData("safe", 2, Verdict.Rejected)]
    public void ASafeDeclarationMayNotUseAnUnsafeOne(string safety, int value, Verdict expected)
    {
        string[] lines =
        [
            .. s_types,
            """{"in":2,"str":{"pre":0,"str":"User"}}""",
            """{"const":{"name":1,"us":[]},"ie":2}""",
            $$$"""{"def":{"levelParams":[],"name":1,"type":1,"safety":"{{{safety}}}","value":2}}""",
        ];
        string user = $$$"""{"def":{"levelParams":[],"name":2,"type":1,"safety":"safe","value":{{{value}}}}}""";
        Assert.Equal(expected, Check([.. lines, user]).Verdict);
        Assert.Equal(expected, Check([.. lines[..^1], user, lines[^1]]).Verdict);
    }

    /// <summary>A number has the type <c>Nat</c> and a text the type <c>String</c>, also where nobody writes the name.</summary>
    [Theory]
    [InlineData("Nat", """{"ie":3,"natVal":"0"}""", Verdict.Rejected)]
    [InlineData("Nat", """{"ie":3,"strVal":"a"}""", Verdict.Declined)]
    [InlineData("String", """{"ie":3,"strVal":"a"}""", Verdict.Rejected)]
    [InlineData("String", """{"ie":3,"natVal":"0"}""", Verdict.Declined)]
    [InlineData("Other", """{"ie":3,"natVal":"0"}""", Verdict.Declined)]
    public void ALiteralUsesItsType(string name, string literal, Verdict expected)
    {
        string[] lines =
        [
            .. s_types,
            $$$"""{"in":2,"str":{"pre":0,"str":"{{{name}}}"}}""",
            literal,
            """{"def":{"levelParams":[],"name":2,"type":1,"safety":"unsafe","value":0}}""",
            """{"def":{"levelParams":[],"name":1,"type":1,"safety":"safe","value":3}}""",
        ];
        Assert.Equal(expected, Check(lines).Verdict);
    }

    /// <summary>Lean's quotient types bring all four names. The check declines an axiom with such a name, and with the quotient types in the same file it is wrong.</summary>
    [Fact]
    public void RejectsAnAxiomWithANameOfTheQuotientTypes()
    {
        string[] lines =
        [
            .. s_types,
            """{"in":2,"str":{"pre":0,"str":"Quot"}}""",
            """{"in":3,"str":{"pre":2,"str":"mk"}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}""",
        ];
        Assert.Equal(Verdict.Declined, Check(lines).Verdict);
        Assert.Equal(Verdict.Rejected, Check([.. lines, """{"quot":{"kind":"type","levelParams":[],"name":2,"type":0}}"""]).Verdict);
    }

    /// <summary>What con-leche looks up before it asks whether the declaration is safe makes the file wrong, and what it looks up later does not.</summary>
    [Theory]
    [InlineData("""{"axiom":{"levelParams":[],"name":1,"type":0,"isUnsafe":true}}""", Verdict.Declined)]
    [InlineData("""{"axiom":{"levelParams":[],"name":1,"type":99,"isUnsafe":true}}""", Verdict.Rejected)]
    [InlineData("""{"axiom":{"levelParams":[],"name":99,"type":0,"isUnsafe":true}}""", Verdict.Rejected)]
    [InlineData("""{"opaque":{"levelParams":[],"name":1,"type":99,"value":0,"isUnsafe":true}}""", Verdict.Rejected)]
    [InlineData("""{"opaque":{"levelParams":[],"name":1,"type":1,"value":99,"isUnsafe":true}}""", Verdict.Declined)]
    [InlineData("""{"opaque":{"levelParams":[],"name":1,"type":1,"value":"0","isUnsafe":true}}""", Verdict.Rejected)]
    [InlineData("""{"def":{"levelParams":[],"name":1,"type":99,"safety":"partial","value":0}}""", Verdict.Rejected)]
    [InlineData("""{"def":{"levelParams":[],"name":1,"type":1,"safety":"partial","value":99}}""", Verdict.Declined)]
    [InlineData("""{"def":{"levelParams":[],"name":1,"type":1,"safety":"partial","value":-1}}""", Verdict.Rejected)]
    public void AnUnsafeDeclarationMustBeWellFormed(string line, Verdict expected) => Assert.Equal(expected, Check([.. s_types, line]).Verdict);

    /// <summary>The name <c>u</c>, and the terms <c>Prop</c> and <c>Type</c>.</summary>
    private static readonly string[] s_types =
    [
        """{"meta":{}}""",
        """{"in":1,"str":{"pre":0,"str":"u"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":0}""",
        """{"ie":1,"sort":1}""",
    ];

    /// <summary>Lean has 32 bits for how late a definition is unfolded, and uses all of them.</summary>
    [Theory]
    [InlineData("2147483648")]
    [InlineData("4294967295")]
    [InlineData("99999999999999999999")]
    public void ADefinitionMayBeUnfoldedVeryLate(string height)
    {
        (Verdict verdict, Checker checker) = Check([
            .. s_types,
            """{"in":2,"str":{"pre":0,"str":"User"}}""",
            """{"const":{"name":1,"us":[]},"ie":2}""",
            """{"def":{"hints":{"regular":""" + height + """},"levelParams":[],"name":1,"type":1,"safety":"safe","value":0}}""",
            """{"def":{"hints":{"regular":1},"levelParams":[],"name":2,"type":1,"safety":"safe","value":2}}"""]);
        Assert.Equal((Verdict.Accepted, 2), (verdict, checker.Answers!.Answered));
    }

    /// <summary>The interpreter has a stack of its own and accepts such a type. The search can't look at it, and goes on with what comes after it.</summary>
    [Fact]
    public void ATypeThatIsTooDeepForTheSearchCostsItOneDeclaration()
    {
        const int Depth = 10_000;
        string Binder(int index, string kind, int type, int body) => $$"""{"{{kind}}":{"binderInfo":"default","body":{{body}},"name":0,"type":{{type}}},"ie":{{index}}}""";
        List<string> lines =
        [
            Sample()[0], """{"in":1,"str":{"pre":0,"str":"deep"}}""", """{"in":2,"str":{"pre":0,"str":"first"}}""", """{"in":3,"str":{"pre":0,"str":"second"}}""",
            """{"ie":0,"sort":0}""", """{"bvar":0,"ie":1}""", Binder(2, "forallE", 0, 1), """{"bvar":1,"ie":3}""", Binder(4, "forallE", 1, 3), Binder(5, "forallE", 0, 4), Binder(6, "lam", 1, 1), Binder(7, "lam", 0, 6),
        ];
        // "Prop → Prop → ... → Prop", and a function of this type.
        (int type, int value, int index) = (0, 2, 8);
        for (int i = 0; i < Depth; i++)
        {
            lines.Add(Binder(index, "forallE", 0, type));
            lines.Add(Binder(index + 1, "lam", 0, value));
            (type, value, index) = (index, index + 1, index + 2);
        }
        lines.Add($$$"""{"def":{"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":{{{type}}},"value":{{{value}}}}}""");
        foreach (int name in new[] { 2, 3 }) lines.Add($$$"""{"thm":{"levelParams":[],"name":{{{name}}},"type":5,"value":7}}""");

        Checker? checker = null;
        Verdict verdict = Verdict.Declined;
        // Half a megabyte is little enough that the type is too deep whatever the compiler makes of the methods.
        var thread = new Thread(() => (verdict, checker) = Check([.. lines]), 1 << 19);
        thread.Start();
        thread.Join();
        Assert.Equal((Verdict.Accepted, 3, 2, 1), (verdict, checker!.Declarations, checker.Answers!.Answered, checker.Answers.Refused["too deep"]));
    }

    /// <summary>What the search can't read of a constant goes as a whole, and it goes on with the rest: with the other constants that were declared at the same time, and with the next declarations.</summary>
    /// <param name="stack">With half a megabyte the type of the field is too deep.</param>
    /// <param name="mostTerms">With a thousand it has too many terms.</param>
    [Theory]
    [InlineData(1 << 19, Steps.MostTerms)]
    [InlineData(1 << 26, 1_000)]
    public void AStructureThatTheSearchCannotReadStopsNoOtherDeclaration(int stack, int mostTerms)
    {
        string path = Path.Combine(_folder, "structure.ndjson");
        File.WriteAllLines(path, FileWithAStructure(0, 10_000));
        var checker = new Checker(AppContext.BaseDirectory) { MostTerms = mostTerms };
        Verdict verdict = Verdict.Declined;
        var thread = new Thread(() => verdict = checker.Check(path), stack);
        thread.Start();
        thread.Join();
        Assert.Equal((Verdict.Accepted, 4, 2, 0), (verdict, checker.Declarations, checker.Answers!.Answered, checker.Answers.Refused.Count));
        // There are about a hundred others. The four hundred of the first part of the field have gone, too.
        Assert.InRange(checker.Answers.Steps.TermCount, 50, 400);
        // Only the constructor and the recursor have the type of the field in them.
        var trees = new Trees(checker.Answers.Core);
        int none = trees.Tree(0), family = trees.Tree(3, trees.Tree(1, none, trees.Text("Deep")), none);
        int name = checker.Answers.Core.Term(checker.Answers.Core.PairAt(checker.Answers.PairOf(family)).Term).First;
        Assert.Equal(ConstantKind.Family, checker.Answers.Steps.Constants[name]?.Kind);
    }

    /// <summary>Then the search has no room for a single declaration, and the interpreter checks them all.</summary>
    [Theory]
    [InlineData(0, true)]
    [InlineData(0, false)]
    [InlineData(1, true)]
    [InlineData(2, true)]
    public void AVerySmallLimitOnTermsStopsNoCheck(int mostTerms, bool useRules)
    {
        string path = Path.Combine(_folder, "structure.ndjson");
        File.WriteAllLines(path, FileWithAStructure(0, 0));
        var checker = new Checker(AppContext.BaseDirectory) { MostTerms = mostTerms, UseRules = useRules };
        Assert.Equal(Verdict.Accepted, checker.Check(path));
        Assert.Equal((4, 0), (checker.Declarations, checker.Answers!.Answered));
    }

    /// <summary>The rules make a term for each result, also if there is one with this number.</summary>
    [Theory]
    [InlineData(6, 7, false)]
    [InlineData(6, 7, true)]
    [InlineData(1L << 40, 7, false)]
    [InlineData(1L << 40, 7, true)]
    public void TheResultOfACalculationCountsAsATerm(long left, long right, bool isThere)
    {
        const int Most = 1_000;
        foreach (int room in new[] { 1, 0 })
        {
            var checker = new Checker(AppContext.BaseDirectory) { MostTerms = Most };
            Assert.Equal(Verdict.Accepted, checker.Check(Path.Combine(AppContext.BaseDirectory, "powers.ndjson")));
            Steps steps = checker.Answers!.Steps;
            int term = ProductOf(checker.Answers, left, right);
            BigInteger result = (BigInteger)left * right;
            if (isThere) steps.Number(result);
            steps.Keep();
            for (int i = 0; steps.NewTermCount < Most - room; i++) steps.Bound(1_000 + i);
            var search = new Search(steps);
            if (room > 0) Assert.Equal(result, checker.Answers.Core.NumberOf(steps.Right(search.ReduceFully(term))));
            else Assert.Equal("too many terms", Assert.Throws<NoAnswerException>(() => search.ReduceFully(term)).Message);
        }
    }

    /// <summary>The term for the product of two numbers.</summary>
    private static int ProductOf(Answers answers, BigInteger left, BigInteger right)
    {
        var trees = new Trees(answers.Core);
        int none = trees.Tree(0), multiply = trees.Tree(3, trees.Tree(1, trees.Tree(1, none, trees.Text("Nat")), trees.Text("mul")), none);
        int Literal(BigInteger number) => trees.Tree(8, trees.Tree(0, trees.Number(number)));
        return answers.Core.PairAt(answers.PairOf(trees.Tree(4, trees.Tree(4, multiply, Literal(left)), Literal(right)))).Term;
    }

    /// <summary>The number of a name can be the number of a term, too. Then a fact about a constructor looks like a substitution in all but its kind.</summary>
    [Fact]
    public void AFactAboutAConstructorIsNotTakenForASubstitution()
    {
        // The theorems have the same terms, and each has a name of its own. So the names of the structure have larger numbers than all terms that stay.
        (Verdict verdict, Checker checker) = Check(FileWithAStructure(400, 0));
        Assert.Equal((Verdict.Accepted, 404, 402), (verdict, checker.Declarations, checker.Answers!.Answered));
        (Core rules, Steps steps) = (checker.Answers.Core, checker.Answers.Steps);
        var trees = new Trees(rules);
        int none = trees.Tree(0), deep = trees.Tree(1, none, trees.Text("Deep"));
        int Constant(int name) => rules.PairAt(checker.Answers.PairOf(trees.Tree(3, name, none))).Term;
        int constant = Constant(deep), family = rules.Term(constant).First, constructor = rules.Term(Constant(trees.Tree(1, deep, trees.Text("mk")))).First;
        void Begin()
        {
            steps.Forget(0);
            rules.Release();
            int variable = steps.Bound(0);
            Assert.InRange(steps.TermCount, 0, Math.Min(family, constructor));
            for (int i = 1; steps.TermCount <= Math.Max(family, constructor); i++)
            {
                if (steps.TermCount == family) steps.Values(constant, steps.NoValues);
                else if (steps.TermCount == constructor) steps.Apply(constant, variable);
                else steps.Bound(i);
            }
            Assert.Equal((Kinds.Values, Kinds.Apply), (steps.Kind(family), steps.Kind(constructor)));
        }
        void Substitute() => Assert.Equal(new Fact(Says.WithValues | 1 << 5, constructor, steps.Apply(constant, constant), family), rules.Fact(steps.Substitute(constructor, family, 1)));

        Begin();
        Substitute();
        int facts = rules.FactCount;
        Begin();
        // It gets the number that the substitution had before.
        Assert.Equal(facts - 1, rules.ConstructorIs(constructor, 0, 1, family));
        Assert.Equal((constructor, family, 1), (rules.Fact(facts - 1).Left, rules.Fact(facts - 1).Subject, rules.Fact(facts - 1).Number));
        Substitute();
    }

    /// <summary><c>Nothing.{w} : Type w</c> without a constructor, <c>Deep : Type</c> with one field of the type <c>Prop → Prop → ... → Prop</c>, which begins with a shorter one of this kind in brackets, and theorems that all say <c>∀ p : Prop, p → p</c>: so many before the two, and two after them.</summary>
    private static string[] FileWithAStructure(int theorems, int depth)
    {
        static string Binder(int index, string kind, int type, int body) => $$"""{"{{kind}}":{"binderInfo":"default","body":{{body}},"name":0,"type":{{type}}},"ie":{{index}}}""";
        static string Theorem(int name) => $$$"""{"thm":{"levelParams":[],"name":{{{name}}},"type":12,"value":14}}""";
        static string Family(int name, string constructor, string constructors, string recursor, int type, string parameters) =>
            $$$"""{"inductive":{"all":[{{{name}}}],"ctors":[{{{constructor}}}],"isUnsafe":false,"recs":[{"all":[{{{name}}}],"isUnsafe":false,"k":false,{{{recursor}}},"numIndices":0,"numMotives":1,"numParams":0}],"types":[{"all":[{{{name}}}],"ctors":[{{{constructors}}}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[{{{parameters}}}],"name":{{{name}}},"numIndices":0,"numNested":0,"numParams":0,"type":{{{type}}}}]}}""";
        (int Before, string Name)[] names = [(0, "Nothing"), (1, "rec"), (0, "Deep"), (3, "mk"), (3, "rec"), (0, "first"), (0, "second"), (0, "u"), (0, "v"), (0, "w"), .. Enumerable.Range(0, theorems).Select(i => (0, $"theorem{i}"))];
        // The type of the field. The search reads the part in brackets, and only then it gets too deep.
        const int Brackets = 400;
        int field = depth == 0 ? 0 : 100 + depth;
        return
        [
            Sample()[0], .. names.Select((x, i) => $$$"""{"in":{{{i + 1}}},"str":{"pre":{{{x.Before}}},"str":"{{{x.Name}}}"}}"""),
            """{"il":1,"succ":0}""", """{"il":2,"param":8}""", """{"il":3,"param":9}""", """{"il":4,"param":10}""", """{"il":5,"succ":4}""",
            """{"ie":0,"sort":0}""", """{"ie":1,"sort":1}""", """{"ie":2,"sort":2}""", """{"ie":3,"sort":3}""", """{"ie":4,"sort":5}""",
            """{"bvar":0,"ie":5}""", """{"bvar":1,"ie":6}""", """{"bvar":2,"ie":7}""", """{"const":{"name":1,"us":[4]},"ie":8}""", """{"const":{"name":3,"us":[]},"ie":9}""", """{"const":{"name":4,"us":[]},"ie":10}""",
            Binder(11, "forallE", 5, 6), Binder(12, "forallE", 0, 11), Binder(13, "lam", 5, 5), Binder(14, "lam", 0, 13),
            .. Enumerable.Range(11, theorems).Select(Theorem),
            Binder(15, "forallE", 8, 3), """{"app":{"arg":5,"fn":6},"ie":16}""", Binder(17, "forallE", 8, 16), Binder(18, "forallE", 15, 17),
            Family(1, "", "", """ "levelParams":[9,10],"name":2,"numMinors":0,"rules":[],"type":18""", 4, "10"),
            .. Enumerable.Range(100, depth).Select(i => Binder(i, "forallE", 0, i == 100 ? 0 : i - 1)), .. depth == 0 ? [] : new[] { Binder(field, "forallE", 99 + Brackets, field - 1) },
            Binder(20, "forallE", field, 9), Binder(21, "forallE", 9, 2), """{"app":{"arg":5,"fn":10},"ie":22}""", """{"app":{"arg":22,"fn":6},"ie":23}""", Binder(24, "forallE", field, 23),
            """{"app":{"arg":5,"fn":7},"ie":25}""", Binder(26, "forallE", 9, 25), Binder(27, "forallE", 24, 26), Binder(28, "forallE", 21, 27), Binder(29, "lam", field, 16), Binder(30, "lam", 24, 29), Binder(31, "lam", 21, 30),
            Family(3, """{"cidx":0,"induct":3,"isUnsafe":false,"levelParams":[],"name":4,"numFields":1,"numParams":0,"type":20}""", "4", """ "levelParams":[8],"name":5,"numMinors":1,"rules":[{"ctor":4,"nfields":1,"rhs":31}],"type":28""", 1, ""),
            Theorem(6), Theorem(7),
        ];
    }

    /// <summary>What comes before every file is written down as trees, and it can be checked like a file.</summary>
    [Fact]
    public void AFileWithTreesIsReadAsItStandsThere()
    {
        string[] lines = File.ReadAllLines(Path.Combine(AppContext.BaseDirectory, "prelude.trees"));
        string path = Path.Combine(_folder, "file.trees");
        Checker Read(params string[] more)
        {
            File.WriteAllLines(path, [.. lines, .. more]);
            var checker = new Checker(AppContext.BaseDirectory);
            Verdict verdict = checker.Check(path, holdsTrees: true);
            Assert.Equal((more.Length == 0 ? Verdict.Accepted : Verdict.Declined, checker.Acceptance == null), (verdict, more.Length > 0));
            return checker;
        }
        Assert.Equal(lines.Count(line => line[0] == 'd'), Read().Declarations);
        foreach (string damaged in new[] { "n1\0", "t0\0", "t2 0\0 0", "t2 0 0\0", "p 5\0", "d 5\0", "d 5\0\0", "d 5 \0", "n1\t", "n٣", "", " ", "n", "nabc", "n-1", "n 1 2", "n0x1", "t", "tx", "t-1", "t2 0 x", "t2 0 -1", "t2 0 999999999", "t2 0 9999999999", "p", "p 999999999", "p 1 2", "d", "d x", "d 999999999", "d 1 2", "x 1" }) Assert.Equal($"This is no line of a file with trees: {damaged}", Read(damaged).Reason);
    }

    /// <summary>As with a file of lean4export.</summary>
    [Theory]
    [InlineData("", Verdict.Declined, "The file is empty.")]
    [InlineData("n5\n", Verdict.Accepted, "The file has no declaration.")]
    public void AFileWithTreesMayHaveNoDeclarationButNotBeEmpty(string text, Verdict expected, string reason)
    {
        string path = Path.Combine(_folder, "file.trees");
        File.WriteAllText(path, text);
        var checker = new Checker(AppContext.BaseDirectory);
        Assert.Equal((expected, reason, 0), (checker.Check(path, holdsTrees: true), checker.Reason, checker.Declarations));
    }

    /// <summary>The rules would make a product before they look at its size.</summary>
    [Fact]
    public void AProductThatIsTooLargeIsNotEvenMade()
    {
        var checker = new Checker(AppContext.BaseDirectory);
        Assert.Equal(Verdict.Accepted, checker.Check(Path.Combine(AppContext.BaseDirectory, "powers.ndjson")));
        Answers answers = checker.Answers!;
        BigInteger Product(BigInteger left, BigInteger right)
        {
            int term = ProductOf(answers, left, right);
            Fact fact = answers.Core.Fact(new Search(answers.Steps).ReduceFully(term));
            // There is a fact, and it is about this product. Without one, the number would be zero.
            Assert.Equal((Says.Reduces, term, Kinds.Number), (fact.Kind, fact.Left, answers.Core.Term(fact.Right).Kind));
            return answers.Core.NumberOf(fact.Right);
        }
        Assert.Equal(42, Product(6, 7));
        // Both factors together have 2^30 bits, and so has the product.
        const int Most = 1 << 30;
        BigInteger three = new BigInteger(3) << Most - 4, product = Product(three, 3);
        Assert.Equal((Most, three + (three << 1)), (product.GetBitLength(), product));
        Assert.Equal(0, Product(BigInteger.One << Most - 1, 0));
        // With one bit more, the product may fit, as the first one here does, or not. It is not asked for.
        foreach ((BigInteger left, BigInteger right) in new (BigInteger, BigInteger)[] { (three << 1, 2), (three << 1, 3), (three, three) })
        {
            Assert.Equal("a product is too large", Assert.Throws<NoAnswerException>(() => Product(left, right)).Message);
        }
    }

    [Fact]
    public void AFileThatIsNotSearchedHasNoSearchOfTheOneBefore()
    {
        var checker = new Checker(AppContext.BaseDirectory);
        Assert.Equal(Verdict.Accepted, checker.Check(Path.Combine(AppContext.BaseDirectory, "sample.ndjson")));
        Assert.NotNull(checker.Answers);
        string path = Path.Combine(_folder, "empty.ndjson");
        File.WriteAllText(path, "");
        Assert.Equal(Verdict.Declined, checker.Check(path));
        Assert.Null(checker.Answers);
    }

    [Fact]
    public void EveryFileHasItsOwnCount()
    {
        string path = Path.Combine(_folder, "file.ndjson");
        File.WriteAllText(path, """{"meta":{}}""");
        var once = new Checker(AppContext.BaseDirectory);
        Assert.Equal(Verdict.Accepted, once.Check(path));
        var twice = new Checker(AppContext.BaseDirectory);
        for (int i = 0; i < 2; i++)
        {
            Assert.Equal((Verdict.Accepted, once.Cells, once.Accepted), (twice.Check(path), twice.Cells, twice.Accepted));
        }
        File.WriteAllText(path, "no file");
        Assert.Equal((Verdict.Rejected, 0, 0), (twice.Check(path), twice.Accepted, twice.Declarations));
    }

    private (Verdict Verdict, Checker Checker) Check(string[] lines) => CheckText(string.Join('\n', lines) + "\n");

    private (Verdict Verdict, Checker Checker) CheckText(string text)
    {
        string path = Path.Combine(_folder, "file.ndjson");
        File.WriteAllText(path, text);
        var checker = new Checker(AppContext.BaseDirectory);
        return (checker.Check(path), checker);
    }
}
