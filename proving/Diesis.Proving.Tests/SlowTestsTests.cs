// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Security;
using System.Text;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary><c>diesis --slow-tests</c>: the times of a run, and what proofs could do for each test.</summary>
public sealed class SlowTestsTests
{
    private const string Class = "Diesis.Samples.OldTests.SlowTests";

    /// <summary>A file as <c>dotnet test --logger trx</c> writes it.</summary>
    private static string Results(params (string Type, string Method, string Duration)[] tests) => $"""
        <?xml version="1.0" encoding="utf-8"?>
        <TestRun id="1" xmlns="http://microsoft.com/schemas/VisualStudio/TeamTest/2010">
          <Times creation="2026-12-27T00:00:00.0000000+00:00" start="2026-12-27T00:00:01.0000000+00:00" finish="2026-12-27T00:00:09.5000000+00:00" />
          <Results>
        {string.Concat(tests.Select(static (t, i) => $"""    <UnitTestResult testId="{i}" testName="any" duration="{t.Duration}" outcome="Passed" />{"\n"}"""))}
          </Results>
          <TestDefinitions>
        {string.Concat(tests.Select(static (t, i) => $"""    <UnitTest name="any" id="{i}"><Execution id="{i}" /><TestMethod className="{SecurityElement.Escape(t.Type)}" name="{SecurityElement.Escape(t.Method)}" /></UnitTest>{"\n"}"""))}
          </TestDefinitions>
        </TestRun>
        """;

    private static (int Exit, string Output, string Error) Ask(string results, bool all = true, string? tests = null)
    {
        string file = Path.GetTempFileName();
        try
        {
            File.WriteAllText(file, results);
            using StringWriter output = new() { NewLine = "\n" }, error = new() { NewLine = "\n" };
            int exit = new SlowTestsCommand(output, error).Write(file, tests ?? CompiledCodeSupport.OldTests(true), null, all);
            return (exit, output.ToString(), error.ToString());
        }
        finally
        {
            File.Delete(file);
        }
    }

    [Theory]
    [InlineData("SignOfEach", "CLAIM: it can be read as a claim.", "readable as a claim")]
    [InlineData("SignInWords", "MODELS: all that it calls has models. You have to write the claim.", "with models for all that is called")]
    [InlineData("Sorted", "NO MODEL:\n                    Diesis.Samples.RefusedArrayMethods.SortsDecimals(System.Decimal[]): ", "with a call that has no model")]
    [InlineData("ForEither", "CLAIM: it can be read as a claim.", "readable as a claim")]
    [InlineData("ForAny", "NO MODEL:\n                    Diesis.Samples.Either.Of", "with a call that has no model")]
    [InlineData("OnlyOfDotnet", "NOTHING TO PROVE: ", "without a call that a claim could be about")]
    [InlineData("Gone", "NOT FOUND in this assembly.", "not found in the assembly")]
    public void Each_test_gets_its_answer(string method, string answer, string row)
    {
        // Beside one with another answer.
        string other = method is "Sorted" or "ForAny" ? "OnlyOfDotnet" : "Sorted";
        (int exit, string output, string error) = Ask(Results((Class, method, "00:00:06.0000000"), (Class, other, "00:00:02.0000000")));
        Assert.Equal((CheckExport.ExitAccepted, ""), (exit, error));
        Assert.StartsWith($"2 test methods with 2 cases took 8.0 s together, and the run 8.5 s on the clock.\n     6.0 s  75%  {Class}.{method}\n                  {answer}", output, StringComparison.Ordinal);
        Assert.Contains($"\n     6.0 s  75%  1 test {row}\n", output, StringComparison.Ordinal);
    }

    /// <summary>A class can inherit the test and do more before it: in its own constructor, or in that of an object that xUnit hands to it.</summary>
    [Theory]
    [InlineData("Prepared")]
    [InlineData("Handed")]
    [InlineData("HandedToTheClassAbove")]
    public void What_the_class_does_before_an_inherited_test_counts(string inside)
    {
        string output = Ask(Results((Class, "SignOfEach", "00:00:06"), ($"{Class}+{inside}", "SignOfEach", "00:00:02"))).Output;
        Assert.Contains($"  {Class}.SignOfEach\n                  CLAIM: ", output, StringComparison.Ordinal);
        Assert.Contains($"  {Class}.{inside}.SignOfEach\n                  NO MODEL:\n                    Diesis.Samples.RefusedArrayMethods.SortsDecimals(System.Decimal[]): ", output, StringComparison.Ordinal);
    }

    /// <summary>What the frameworks write for the cases of one test: the arguments behind the method, the type before it, the assembly or arguments behind the class, and a class that inherits the test.</summary>
    [Fact]
    public void The_cases_of_a_test_are_added_up()
    {
        (_, string output, _) = Ask(Results((Class, "SignOfEach(x: 1)", "00:00:01"), (Class, "SignOfEach<int>(2)", "00:00:01"), (Class, Class + ".SignOfEach", "00:00:01"), (Class + ", Tests, Version=1.0.0.0", "SignOfEach", "00:00:01"),
            (Class + "(3)", "SignOfEach (4)", "00:00:01"), (Class + "+Inside", "SignOfEach", "00:00:05")));
        Assert.Contains($"     5.0 s  50%  {Class}.SignOfEach (5 cases)\n", output, StringComparison.Ordinal);
        Assert.Contains($"     5.0 s  50%  {Class}.Inside.SignOfEach\n", output, StringComparison.Ordinal);
        // The name for the next command is that of the class that has the test.
        Assert.Equal(2, output.Split($"Diesis.Samples.OldTests.dll {Class}.SignOfEach\n").Length - 1);
        Assert.Contains("\n    10.0 s 100%  2 tests readable as a claim\n", output, StringComparison.Ordinal);
    }

    /// <summary>MSTest writes the rows of a test into the result of the whole test, which has the sum already.</summary>
    [Fact]
    public void Rows_inside_a_result_are_not_counted_twice()
    {
        string plain = Results((Class, "SignOfEach", "00:00:04")), rows = plain.Replace("outcome=\"Passed\" />",
            "outcome=\"Passed\"><InnerResults><UnitTestResult testId=\"0\" duration=\"00:00:03\" /><UnitTestResult testId=\"0\" duration=\"00:00:01\" /></InnerResults></UnitTestResult>", StringComparison.Ordinal);
        Assert.NotEqual(plain, rows);
        Assert.Equal(Ask(plain).Output, Ask(rows).Output);
    }

    [Fact]
    public void Without_all_the_slowest_come_one_by_one_and_the_sums_are_about_all()
    {
        string results = Results([(Class, "SignOfEach", "00:01:00"), .. Enumerable.Range(1, 30).Select(static i => (Class, $"Gone{i}", "00:00:01"))]);
        string some = Ask(results, all: false).Output, every = Ask(results).Output;
        Assert.Contains("11 more with --all\n", some, StringComparison.Ordinal);
        Assert.DoesNotContain("more with --all", every, StringComparison.Ordinal);
        foreach (string output in new[] { some, every }) Assert.Contains("\n    30.0 s  33%  30 tests not found in the assembly\n", output, StringComparison.Ordinal);
        Assert.Equal((20, 31), (Tests(some), Tests(every)));

        static int Tests(string output) => output.Split('\n').Count(static l => l.Contains("%  " + Class, StringComparison.Ordinal));
    }

    [Theory]
    [InlineData("", "no file of test results")]
    [InlineData("nothing", "no file of test results")]
    [InlineData("<TestRun />", "no file of test results")]
    [InlineData("<!DOCTYPE TestRun [<!ENTITY a \"b\">]><TestRun xmlns=\"http://microsoft.com/schemas/VisualStudio/TeamTest/2010\">&a;</TestRun>", "no file of test results")]
    [InlineData("<TestRun xmlns=\"http://microsoft.com/schemas/VisualStudio/TeamTest/2010\" />", "has no results")]
    [InlineData("<TestRun xmlns=\"http://microsoft.com/schemas/VisualStudio/TeamTest/2010\">", "no file of test results")]
    public void Another_file_is_refused(string text, string says)
    {
        (int exit, string output, string error) = Ask(text);
        Assert.Equal((CheckExport.ExitNoInput, ""), (exit, output));
        Assert.Contains(says, error, StringComparison.Ordinal);
    }

    [Fact]
    public void Results_of_another_assembly_and_a_file_that_is_no_assembly_are_refused()
    {
        string results = Results((Class, "Gone", "00:00:01"));
        Assert.Equal((CheckExport.ExitNoInput, true), (Ask(results).Exit, Ask(results).Error.StartsWith("None of the tests", StringComparison.Ordinal)));
        Assert.Equal(CheckExport.ExitNoInput, Ask(results, tests: CompiledCodeSupport.Fixture("vocabulary.txt")).Exit);
    }

    [Theory]
    [InlineData]
    [InlineData("one.trx")]
    [InlineData("one.trx", "two.dll", "three.dll")]
    [InlineData("one.trx", "two.dll", "--framework")]
    [InlineData("one.trx", "two.dll", "--unknown")]
    public void Another_command_line_gets_the_usage(params string[] args)
    {
        using var error = new StringWriter(new StringBuilder());
        Assert.Equal(CheckExport.ExitUsage, ConsoleOfTest.Run(() => SlowTestsCommand.Run(args, static (_, run) => run()), error, both: false));
        Assert.StartsWith("usage: diesis --slow-tests", error.ToString(), StringComparison.Ordinal);
    }
}
