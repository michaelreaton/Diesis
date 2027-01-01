// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Threading;
using Diesis.Proving.Agreement;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The program in <c>Diesis.Proving.Agreement</c> runs each method of a library beside its model. It is only worth something when it finds a wrong model. So it gets a model here and another method to run,
/// which differs in one way.
/// </summary>
public sealed class LibraryCheckTests
{
    private const string Pairs = "Diesis.Samples.Ways.Beside.";

    public static TheoryData<string, string> Differences => new()
    {
        { "Smallest", "(2147483648): the model gives 2147483648, the method 0" },
        { "LongText", "(null): the model gives 0, the method throws System.NullReferenceException" },
        { "NotANumber", "the model gives False, the method True" },
        { "Zero", "the model gives " },
        { "Thrown", "the model throws System.InvalidOperationException, the method throws System.ArgumentException" },
        { "NothingThrown", "the model throws System.InvalidOperationException, the method ends" },
        { "Element", "the model does not say so" },
        { "Field", "the model does not say so" },
        { "DividedByZero", "the model throws System.DivideByZeroException, the method throws System.OverflowException" },
        { "OneObject", "with one object in two places: the model gives " },
        { "LeavesNull", "null" },
        { "Replaced", "the method writes to 0.Items, and the model does not say so" },
        { "GivenBack", "the result is also in 0, and the model does not say so" },
        { "Power", "the model throws System.ArgumentOutOfRangeException, the method ends" },
    };

    [Theory]
    [MemberData(nameof(Differences))]
    public void A_method_that_is_not_the_one_of_the_model_is_found(string name, string about)
    {
        string[] found = Found(optimized: true, $"{Pairs}Said.{name}(", static m => m.DeclaringType!.Assembly.GetType(Pairs + "Done", throwOnError: true)!.GetMethod(m.Name)!);
        string line = Assert.Single(found);
        Assert.StartsWith("Different\t", line, StringComparison.Ordinal);
        Assert.Contains(about, line, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Methods_that_look_different_and_are_not_are_the_same(bool optimized)
    {
        foreach (string kind in (string[])["Said.", "Alike."])
        {
            string[] found = Found(optimized, Pairs + kind, null);
            Assert.Equal(kind == "Said." ? Differences.Count : 7, found.Length);
            Assert.All(found, static line => Assert.StartsWith("Same\t", line, StringComparison.Ordinal));
        }
    }

    [Fact]
    public void Methods_that_write_and_give_what_no_model_has_are_refused_by_name()
    {
        string[] found = Found(optimized: true, Pairs + "NotSaid.", null);
        Assert.Contains(found, static line => line.Contains("GivesAnException", StringComparison.Ordinal) && line.EndsWith("an exception that is given back", StringComparison.Ordinal));
        Assert.Contains(found, static line => line.Contains("GivesAText", StringComparison.Ordinal) && line.EndsWith("a text that is not known", StringComparison.Ordinal));
        Assert.All(found, static line => Assert.StartsWith("Refused\t", line, StringComparison.Ordinal));
    }

    /// <summary>Objects that keep what they are given, null among it, and methods that write to them.</summary>
    [Theory]
    [InlineData("KeptObjectOrNull.", 4)]
    [InlineData("KeptCanBeNullMaybeKept.", 8)]
    [InlineData("KeptOneOfNullMaybeChained.", 16)]
    [InlineData("OddBags.", 6)]
    public void Methods_that_keep_what_they_are_given_do_what_their_models_say(string part, int atLeast)
    {
        string[] found = Found(optimized: true, "Diesis.Samples.Ways." + part, null);
        Assert.DoesNotContain(found, static line => line.StartsWith("Different\t", StringComparison.Ordinal) || line.StartsWith("Broken\t", StringComparison.Ordinal));
        Assert.InRange(found.Count(static line => line.StartsWith("Same\t", StringComparison.Ordinal)), atLeast, int.MaxValue);
    }

    [Fact]
    public void A_method_that_took_the_process_with_it_is_named_and_not_run_again()
    {
        string path = Path.GetTempFileName();
        try
        {
            using (var report = new Report(path, "a", ["1 First()", "2 Second()", "3 Third()"]))
            {
                report.Begin("1 First()");
                report.End("1 First()", Outcome.Same, 5, 0, "");
                report.Begin("2 Second()");
            }
            using (var again = new Report(path, "a", ["1 First()", "2 Second()", "3 Third()"]))
            {
                Assert.True(again.IsDone("1 First()"));
                Assert.True(again.IsDone("2 Second()"));
                Assert.False(again.IsDone("3 Third()"));
            }
            Assert.StartsWith("Died\t2 Second()", File.ReadAllLines(path)[^1], StringComparison.Ordinal);
        }
        finally
        {
            File.Delete(path);
        }
    }

    /// <summary>What was found goes on in the next run, so it has to be about the same: a method that was repaired and built again would stay as it was.</summary>
    [Fact]
    public void A_report_about_another_build_is_not_continued()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-report-").FullName;
        try
        {
            string made = Path.Combine(Path.GetDirectoryName(CompiledCodeSupport.Samples(true))!, "Diesis.Samples.Ways.dll"), debug = Path.Combine(Path.GetDirectoryName(CompiledCodeSupport.Samples(false))!, "Diesis.Samples.Ways.dll");
            string library = Path.Combine(folder, "Diesis.Samples.Ways.dll"), beside = Path.Combine(folder, "Beside.dll"), report = Path.Combine(folder, "report.tsv");
            File.Copy(made, library);
            File.WriteAllText(beside, "1");
            string subject = LibraryCheck.Subject(library, 200);
            File.WriteAllText(report, $"about\t{subject}\t1\nbegin\t1 First()\nSame\t1 First()\t5\t0\t\n");
            Assert.Equal(subject, LibraryCheck.Subject(library, 200));
            Assert.NotEqual(subject, LibraryCheck.Subject(library, 100));
            File.WriteAllText(beside, "2");
            Assert.NotEqual(subject, LibraryCheck.Subject(library, 200));
            File.WriteAllText(beside, "1");
            File.Copy(debug, library, overwrite: true);
            Assert.NotEqual(subject, LibraryCheck.Subject(library, 200));

            using (var same = new Report(report, subject, ["1 First()"])) Assert.True(same.IsDone("1 First()"));
            string[] lines = File.ReadAllLines(report);
            Assert.Equal(3, lines.Length);
            // It has as many methods as the other build, so that only the build itself is another one.
            File.WriteAllLines(report, [$"about\t{subject}\t{LibraryCountTests.Compared(made, 1)}", .. lines.Skip(1)]);
            Assert.Contains("is about another build", Assert.Throws<InvalidDataException>(() => new LibraryCheck(made, report, 200).Run(0, 1)).Message, StringComparison.Ordinal);
            // One from before there was a first line about it.
            File.WriteAllLines(report, lines.Skip(1));
            Assert.Throws<InvalidDataException>(() => new Report(report, subject, ["1 First()"]));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>The results of a method and of its model are compared as texts.</summary>
    [Fact]
    public void Different_values_have_different_texts()
    {
        object[][] values = [["a", "b"], ["a\", \"b"], ["a\\", "b"], ["a\\\", \"b"], ["a\\\\\", \"b"], ["a", "b", "c"], ["a", "b\", \"c"], ["\\"], ["\\\\"], ["\""], ["\\\""], [""], []];
        Assert.Equal(values.Length, values.Select(ModelRunner.Text).Distinct().Count());
    }

    /// <summary>The line about each method with this in its name.</summary>
    private static string[] Found(bool optimized, string only, Func<MethodBase, MethodBase>? instead)
    {
        string path = Path.GetTempFileName();
        try
        {
            var check = new LibraryCheck(Path.Combine(Path.GetDirectoryName(CompiledCodeSupport.Samples(optimized))!, "Diesis.Samples.Ways.dll"), path, 200, only, instead);
            Exception? problem = null;
            // As the program itself does it: the models of long methods need more than an ordinary stack.
            var thread = new Thread(() =>
            {
                try
                {
                    while (!check.Run(0, 1)) { }
                }
                catch (Exception e)
                {
                    problem = e;
                }
            }, 512 << 20);
            thread.Start();
            thread.Join();
            Assert.Null(problem);
            return [.. File.ReadAllLines(path).Skip(1).Where(static line => !line.StartsWith("begin\t", StringComparison.Ordinal))];
        }
        finally
        {
            File.Delete(path);
        }
    }
}
