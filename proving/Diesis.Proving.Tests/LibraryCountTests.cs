// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.Loader;
using Diesis.Proving.Agreement;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>The program in <c>Diesis.Proving.Agreement</c> also counts which methods have a model, for our progress report. A number there is only true when each method is counted once, and when a fault of ours is no refusal.</summary>
public sealed class LibraryCountTests
{
    /// <summary>One in so many types of the samples is enough here, and has every kind of answer.</summary>
    private const int Parts = 30;

    private static readonly string Library = CompiledCodeSupport.Samples(true);
    private static readonly string Dotnet = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
    private static readonly Lazy<string[]> Counted = new(static () => Count(0, Parts));

    [Fact]
    public void Every_method_with_code_that_a_person_wrote_has_one_answer()
    {
        string[] all = Counted.Value;
        using CodeLibrary library = CodeLibrary.Beside(Library, Dotnet);
        CodeAssembly assembly = library.Open(Library);
        CilMethod[] methods = [.. assembly.Metadata.TypeDefinitions.Where(t => !assembly.IsMadeByCompiler(t)).Where(static (_, i) => i % Parts == 0)
            .SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Address != 0 && !m.IsMadeByCompiler)];
        Assert.Equal(methods.Length, all.Length);
        Assert.Equal(methods.Length, all.Select(static line => line.Split('\t')[1]).Distinct().Count());
        foreach (Outcome outcome in (Outcome[])[Outcome.Model, Outcome.Condition, Outcome.Generic, Outcome.Refused]) Assert.Contains(all, line => line.StartsWith($"{outcome}\t", StringComparison.Ordinal));
        Assert.All(all, static line => Assert.Equal(line.StartsWith("Refused\t", StringComparison.Ordinal), line.Split('\t')[^1].Length > 0));
        Assert.Equal(methods.Where(static m => m.IsOpen).Select(static m => m.Display).Order(StringComparer.Ordinal),
            all.Where(static line => line.StartsWith("Generic\t", StringComparison.Ordinal)).Select(static line => line.Split('\t')[1].Split(' ', 2)[1]).Order(StringComparer.Ordinal));
    }

    /// <summary>Some generic methods have something else too that no model has, and the translator names whichever it meets first. That must not decide what they count as.</summary>
    [Fact]
    public void Every_open_method_is_generic_whatever_else_would_stop_it()
    {
        string json = Path.Combine(Dotnet, "System.Text.Json.dll");
        using CodeLibrary library = CodeLibrary.Beside(json, Dotnet);
        CilMethod[] open = [.. Methods(library.Open(json)).Where(static m => m.IsOpen && m.TypeName is "System.Text.Json.Serialization.Metadata.JsonMetadataServices" or "System.Text.Json.Serialization.Converters.MemoryConverter`1")];
        Assert.Contains(open, static m => Assert.Throws<NotModeledException>(() => new CodeModels().AddWithCondition(m)).Construct != "a generic method or type without its type arguments");
        Assert.All(open, static m => Assert.Equal((Outcome.Generic, ""), LibraryCount.Ask(m)));
    }

    [Fact]
    public void A_model_under_a_condition_and_one_without_are_told_apart()
    {
        using CodeLibrary library = CodeLibrary.Beside(Library, Dotnet);
        CilMethod[] all = [.. Methods(library.Open(Library)).Where(static m => m.TypeName == "Diesis.Samples.PutBack")];
        Assert.Equal((Outcome.Condition, ""), LibraryCount.Ask(all.Single(static m => m.Name == "Between")));
        Assert.Equal((Outcome.Model, ""), LibraryCount.Ask(all.Single(static m => m.Name == "Set")));
    }

    /// <summary>The translator refuses what it cannot follow, and then the count would only be smaller.</summary>
    [Fact]
    public void A_library_that_cannot_be_read_ends_the_count()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-count-").FullName, framework = Directory.CreateDirectory(Path.Combine(folder, "dotnet")).FullName;
        try
        {
            string copy = Path.Combine(folder, "Diesis.Samples.dll"), report = Path.Combine(folder, "report.tsv"), beside = Path.Combine(folder, "Beside.dll"), ofDotnet = Path.Combine(framework, "Beside.dll");
            File.Copy(Library, copy);
            LibraryCount.LookBeside(copy, framework);
            foreach (string bad in (string[])[beside, ofDotnet])
            {
                File.WriteAllText(bad, "no library");
                Assert.StartsWith($"{bad} cannot be read", Assert.Throws<InvalidDataException>(() => new LibraryCount(copy, framework, report).Run(0, Parts)).Message, StringComparison.Ordinal);
                Assert.False(File.Exists(report));
                File.Delete(bad);
            }
            // .NET for Windows has files with this ending that are no libraries of .NET. Beside a library there is none that was not asked for.
            byte[] native = WithoutMetadata(File.ReadAllBytes(Library));
            File.WriteAllBytes(ofDotnet, native);
            LibraryCount.LookBeside(copy, framework);
            File.WriteAllBytes(beside, native);
            Assert.Throws<InvalidDataException>(() => LibraryCount.LookBeside(copy, framework));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    [Fact]
    public void A_method_whose_library_cannot_be_read_any_more_is_a_fault_and_not_refused()
    {
        string bad = Path.GetTempFileName();
        try
        {
            using var library = new CodeLibrary(_ => bad);
            CilMethod method = Methods(library.Open(Library)).First(static m => m.TypeName == "Diesis.Samples.PutBack" && m.Name == "Between");
            (Outcome outcome, string about) = LibraryCount.Ask(method);
            Assert.Equal(Outcome.Broken, outcome);
            Assert.Contains("the unreadable assembly ", about, StringComparison.Ordinal);
        }
        finally
        {
            File.Delete(bad);
        }
    }

    /// <summary>The answers of two parts in one report would be counted in both.</summary>
    [Fact]
    public void A_report_of_another_part_is_not_continued()
    {
        string path = Path.GetTempFileName();
        try
        {
            // Each of them has as many methods as the part that would go on, so that only the part itself is another one.
            foreach ((int part, int parts) in ((int, int)[])[(0, Parts), (1, Parts + 1)])
            {
                File.WriteAllLines(path, [$"about\t{LibraryCheck.Subject(Library, 0, Dotnet, 1, Parts)}\t{Count(part, parts).Length}"]);
                Assert.Contains("another part", Assert.Throws<InvalidDataException>(() => new LibraryCount(Library, Dotnet, path).Run(part, parts)).Message, StringComparison.Ordinal);
            }
            // The comparison with .NET has the same report.
            File.WriteAllLines(path, [$"about\t{LibraryCheck.Subject(Library, 200, null, 1, Parts)}\t{Compared(Library, Parts)}"]);
            Assert.Contains("another part", Assert.Throws<InvalidDataException>(() => new LibraryCheck(Library, path, 200).Run(0, Parts)).Message, StringComparison.Ordinal);
            Assert.Single(File.ReadAllLines(path));
        }
        finally
        {
            File.Delete(path);
        }
    }

    [Theory]
    [InlineData("begin\t1 A()\nModel\t1 A()\t0\t0\t\nModel\t1 A()\t0\t0\t\n")]
    [InlineData("begin\t1 A()\nModel\t1 A()\t0\t0\t\nbegin\t1 A()\n")]
    [InlineData("begin\t1 A()\nbegin\t2 B()\nModel\t2 B()\t0\t0\t\n")]
    [InlineData("Model\t1 A()\t0\t0\t\n")]
    [InlineData("begin\t1 A()\nModel\t2 B()\t0\t0\t\n")]
    [InlineData("begin\t1 A()\nModel\t1 A()\n")]
    [InlineData("begin\t1 A()\nModel\t1 A()\t0\t0\t\nbegin\t2")]
    public void A_report_in_which_a_method_has_not_one_start_and_one_answer_is_not_continued(string lines)
    {
        string path = Path.GetTempFileName();
        try
        {
            File.WriteAllText(path, "about\tcount\tx\t3\n" + lines);
            Assert.Throws<InvalidDataException>(() => new Report(path, "count\tx", ["1 A()", "2 B()", "3 C()"]));
            Assert.Throws<InvalidDataException>(() => Report.Sum([path], TextWriter.Null));
            Assert.Equal("about\tcount\tx\t3\n" + lines, File.ReadAllText(path));
        }
        finally
        {
            File.Delete(path);
        }
    }

    [Fact]
    public void The_sum_of_a_count_says_that_nothing_was_run()
    {
        string counted = Path.GetTempFileName(), run = Path.GetTempFileName();
        try
        {
            File.WriteAllLines(counted, ["about\tcount\tx\t7", .. ((string[])["Model", "Model", "Model", "Condition", "Condition", "Generic", "Refused"]).SelectMany(static (kind, i) => (string[])[$"begin\t{i} A()", $"{kind}\t{i} A()\t0\t0\t"])]);
            File.WriteAllLines(run, ["about\tcheck\tx\t2", "begin\t1 A()", "Same\t1 A()\t5\t0\t", "begin\t2 A()", "Refused\t2 A()\t0\t0\ta box"]);
            using var said = new StringWriter();
            Report.Sum([counted], said);
            Assert.StartsWith("7 methods, 5 with a model, 2 of them under a condition. None was run", said.ToString(), StringComparison.Ordinal);
            Assert.DoesNotContain("Why", said.ToString(), StringComparison.Ordinal);
            using var ran = new StringWriter();
            Report.Sum([run], ran);
            Assert.StartsWith("2 methods, 1 with a model, 1 of them run and compared", ran.ToString(), StringComparison.Ordinal);
            Assert.Throws<InvalidDataException>(() => Report.Sum([counted, run], ran));
        }
        finally
        {
            File.Delete(counted);
            File.Delete(run);
        }
    }

    /// <summary>The names of the answers do not say what a report is of: each kind can have refused all of its methods. So the first line says it.</summary>
    [Fact]
    public void The_sum_knows_a_count_by_its_first_line()
    {
        string path = Path.GetTempFileName();
        try
        {
            foreach ((string kind, string said) in ((string, string)[])[("count", "1 methods, 0 with a model, 0 of them under a condition. None was run"), ("check", "1 methods, 0 with a model, 0 of them run and compared")])
            {
                File.WriteAllLines(path, [$"about\t{kind}\tx\t1", "begin\t1 A()", "Refused\t1 A()\t0\t0\ta box"]);
                Assert.StartsWith(said, Sum(path), StringComparison.Ordinal);
            }
            foreach (string first in (string[])["about\tx", "about\tx 0 1\t1", "about\tperhaps\tx\t1", ""])
            {
                File.WriteAllLines(path, [first, "begin\t1 A()", "Refused\t1 A()\t0\t0\ta box"]);
                Assert.Contains("first line", Assert.Throws<InvalidDataException>(() => Sum(path)).Message, StringComparison.Ordinal);
            }
        }
        finally
        {
            File.Delete(path);
        }
    }

    [Theory]
    [InlineData("count", "Model")]
    [InlineData("check", "Same")]
    public void A_method_without_an_answer_is_none_with_a_model(string kind, string answer)
    {
        string path = Path.GetTempFileName();
        try
        {
            File.WriteAllLines(path, [$"about\t{kind}\tx\t4", "begin\t1 A()", $"{answer}\t1 A()\t0\t0\t", "begin\t2 B()", "Died\t2 B()\t0\t0\tthe process ended while the method ran", "begin\t3 C()"]);
            string said = Sum(path);
            Assert.StartsWith("4 methods, 1 with a model", said, StringComparison.Ordinal);
            Assert.Contains("       2 without an answer", said, StringComparison.Ordinal);
        }
        finally
        {
            File.Delete(path);
        }
    }

    /// <summary>The first line is the one of this part then, and the answers of the other would be counted twice.</summary>
    [Fact]
    public void A_report_with_an_answer_about_another_part_is_not_continued()
    {
        string path = Path.GetTempFileName();
        try
        {
            string stranger = Count(1, Parts)[0].Split('\t')[1];
            File.WriteAllLines(path, [$"about\t{LibraryCheck.Subject(Library, 0, Dotnet, 0, Parts)}\t{Counted.Value.Length}", $"begin\t{stranger}", $"Model\t{stranger}\t0\t0\t"]);
            Assert.Contains($"an answer about {stranger}", Assert.Throws<InvalidDataException>(() => new LibraryCount(Library, Dotnet, path).Run(0, Parts)).Message, StringComparison.Ordinal);
            Assert.Equal(3, File.ReadAllLines(path).Length);
        }
        finally
        {
            File.Delete(path);
        }
    }

    [Fact]
    public void A_report_says_in_its_first_line_how_many_methods_its_part_has()
    {
        string first = "";
        string[] all = Count(0, Parts, look: path => first = File.ReadLines(path).First());
        Assert.Equal($"about\t{LibraryCheck.Subject(Library, 0, Dotnet, 0, Parts)}\t{all.Length}", first);
        Assert.StartsWith("about\tcount\t", first, StringComparison.Ordinal);
        Assert.StartsWith("check\t", LibraryCheck.Subject(Library, 200), StringComparison.Ordinal);
    }

    /// <summary>The parts are counted in processes of their own, on several machines.</summary>
    [Fact]
    public void The_parts_together_say_what_the_whole_says()
        => Assert.Equal(Counted.Value.Order(StringComparer.Ordinal), Count(0, 2 * Parts).Concat(Count(Parts, 2 * Parts)).Order(StringComparer.Ordinal));

    [Fact]
    public void A_method_for_which_the_translator_fails_is_named_and_the_others_are_counted()
    {
        string[] all = Counted.Value;
        string first = all.First(static line => line.StartsWith("Model\t", StringComparison.Ordinal)).Split('\t')[1];
        IReadOnlyList<string> faults = [];
        string[] found = Count(0, Parts, method =>
        {
            if (first.EndsWith(" " + method.Display, StringComparison.Ordinal)) throw new InvalidOperationException("not\tthis\none");
        }, path => faults = [.. Report.Faults(path)]);
        Assert.Equal([$"{first}: InvalidOperationException: not this one"], faults);
        Assert.Equal([$"Broken\t{first}\t0\t0\tInvalidOperationException: not this one"], found.Except(all));
        Assert.Equal(all.Length, found.Length);
    }

    /// <summary>A count goes on where an earlier one of the same part has ended.</summary>
    [Fact]
    public void A_method_that_took_the_process_with_it_is_a_fault_and_the_rest_is_counted()
    {
        string path = Path.GetTempFileName();
        try
        {
            string[] all = Counted.Value;
            string first = all[0].Split('\t')[1];
            File.WriteAllLines(path, [$"about\t{LibraryCheck.Subject(Library, 0, Dotnet, 0, Parts)}\t{all.Length}", $"begin\t{first}"]);
            new LibraryCount(Library, Dotnet, path).Run(0, Parts);
            Assert.Equal([$"{first}: the process ended while the method ran"], Report.Faults(path));
            Assert.Equal(all.Skip(1), Answers(path).Skip(1));
        }
        finally
        {
            File.Delete(path);
        }
    }

    [Fact]
    public void Another_dotnet_is_another_count()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-count-").FullName;
        try
        {
            File.WriteAllText(Path.Combine(folder, "System.Runtime.dll"), "1");
            string one = LibraryCheck.Subject(Library, 0, folder);
            Assert.NotEqual(LibraryCheck.Subject(Library, 0), one);
            File.WriteAllText(Path.Combine(folder, "System.Runtime.dll"), "2");
            Assert.NotEqual(one, LibraryCheck.Subject(Library, 0, folder));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>A count only reads. The program looks at its end whether an assembly was loaded that is not its own.</summary>
    [Fact]
    public void An_assembly_that_was_loaded_from_elsewhere_is_named()
    {
        Assembly made = AssemblyBuilder.DefineDynamicAssembly(new AssemblyName("Made"), AssemblyBuilderAccess.Run);
        Assembly read = new AssemblyLoadContext("elsewhere").LoadFromAssemblyPath(Library);
        Assert.Empty(LibraryCount.Strangers([typeof(object).Assembly, typeof(LibraryCount).Assembly, typeof(CodeModels).Assembly]));
        Assert.Equal([made.FullName!, read.FullName!], LibraryCount.Strangers([typeof(object).Assembly, made, typeof(CodeModels).Assembly, read]));
    }

    private static IEnumerable<CilMethod> Methods(CodeAssembly assembly)
        => assembly.Metadata.TypeDefinitions.Where(t => !assembly.IsMadeByCompiler(t)).SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Address != 0 && !m.IsMadeByCompiler);

    /// <summary>A library whose header does not say any more where the part for .NET is, as in a program for the processor.</summary>
    private static byte[] WithoutMetadata(byte[] library)
    {
        int optional = BitConverter.ToInt32(library, 0x3c) + 24, directories = optional + (BitConverter.ToUInt16(library, optional) == 0x20b ? 112 : 96);
        library.AsSpan(directories + (14 * 8), 8).Clear();
        return library;
    }

    private static string[] Count(int part, int parts, Action<CilMethod>? asked = null, Action<string>? look = null)
    {
        string path = Path.GetTempFileName();
        try
        {
            new LibraryCount(Library, Dotnet, path, asked).Run(part, parts);
            look?.Invoke(path);
            return Answers(path);
        }
        finally
        {
            File.Delete(path);
        }
    }

    /// <summary>How many methods the first part of a comparison with .NET has.</summary>
    internal static int Compared(string path, int parts)
    {
        using CodeLibrary library = CodeLibrary.Beside(path, Dotnet);
        CodeAssembly assembly = library.Open(path);
        return assembly.Metadata.TypeDefinitions.Where((_, i) => i % parts == 0).SelectMany(t => CilMethod.OfType(assembly, t)).Count(static m => m.Address != 0 && !m.FollowsFromOtherCode);
    }

    private static string Sum(string path)
    {
        using var said = new StringWriter();
        Report.Sum([path], said);
        return said.ToString();
    }

    private static string[] Answers(string path) => [.. File.ReadLines(path).Skip(1).Where(static line => !line.StartsWith("begin\t", StringComparison.Ordinal))];
}
