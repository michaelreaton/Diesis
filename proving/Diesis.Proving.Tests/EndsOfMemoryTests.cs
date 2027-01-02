// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Resources;
using System.Runtime.InteropServices;
using System.Text.RegularExpressions;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>.NET throws an <c>OutOfMemoryException</c> for a text, array or list that is longer than it allows. A model knows nothing of that, so what may be that long has none where the method goes on afterwards.</summary>
public partial class EndsOfMemoryTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private const string Samples = "Diesis.Samples.EndsOfMemory";
    private const string Text = "a new text of any length where the end of the memory is caught";
    private const string Call = "a call that makes a text or an array of any length where the end of the memory is caught";
    private const string Array = "a new array of any length where the end of the memory is caught";
    private const string List = "a list of any length that gets longer where the end of the memory is caught";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_is_short_or_caught_as_something_else_keeps_its_model(bool optimized)
    {
        (int methods, int failed) = IgnoringCaseTests.CompareWithDotnet(Samples, optimized, output);
        // Four of them are called by others.
        Assert.Equal(52, methods);
        Assert.True(failed > 50, $"{failed} runs with an exception");
    }

    [Theory]
    [InlineData("Joins", Text)]
    [InlineData("JoinsAndCatchesAll", Text)]
    [InlineData("JoinsAndCatchesExceptions", Text)]
    [InlineData("JoinsAndCatchesThoseOfTheSystem", Text)]
    [InlineData("JoinsAndAsks", Text)]
    [InlineData("JoinsInTwo", Text)]
    [InlineData("JoinsInAHandler", Text)]
    [InlineData("JoinsInACondition", Text)]
    [InlineData("JoinsForNobody", Text)]
    [InlineData("JoinsOnOneWay", Text)]
    [InlineData("JoinsInRounds", Text)]
    [InlineData("JoinsFive", Text)]
    [InlineData("PutsIn", Text)]
    [InlineData("Replaces", Call)]
    [InlineData("OfAnArray", Text)]
    [InlineData("OfASpan", Text)]
    [InlineData("JoinsPaths", Call)]
    [InlineData("JoinsPathsToo", Call)]
    [InlineData("Calls", Call)]
    [InlineData("CallsDeep", Call)]
    [InlineData("CallsForTheLength", Call)]
    [InlineData("CallsForSome", Call)]
    [InlineData("CallsForMany", Call)]
    [InlineData("CallsALambda", Call)]
    [InlineData("CallsInAQuery", Call)]
    [InlineData("Says", Text)]
    [InlineData("SaysWhatWasMade", Text)]
    [InlineData("SaysOneOfTwo", Text)]
    [InlineData("SaysAllRounds", Text)]
    [InlineData("SaysFive", Text)]
    [InlineData("SaysWhatIsGivenBack", Call)]
    [InlineData("SaysWhatItWasGiven", Text)]
    [InlineData("SaysWhatItWasGivenToo", Text)]
    [InlineData("ThrowsWhatIsGivenBack", Call)]
    [InlineData("ThrowsWithAName", Text)]
    [InlineData("Checks", Call)]
    [InlineData("ChecksWithAFormat", Call)]
    [InlineData("SaysWhatBeganBefore", Text)]
    [InlineData("SaysItAgainAndAgain", Text)]
    [InlineData("SaysItInItselfAgainAndAgain", Text)]
    [InlineData("SaysItBesideOneOfTwo", Text)]
    [InlineData("SaysWhatOthersRepeat", Call)]
    [InlineData("ThrowsWhatRepeats", Text)]
    [InlineData("SaysMoreThanIsInAFile", Text)]
    [InlineData("ThrowsWithAKeptText", Text)]
    [InlineData("ThrowsWithItsField", Text)]
    [InlineData("ThrowsWithOneOfTwo", Text)]
    [InlineData("ThrowsWithWhatItIsGiven", Text)]
    [InlineData("ThrowsWithoutAnEnd", Text)]
    [InlineData("SaysLongNames", Text)]
    [InlineData("SaysAFormatAgainAndAgain", Text)]
    [InlineData("SaysTheLongerFirst", Text)]
    [InlineData("SaysTheLongerLast", Text)]
    [InlineData("DividesWithTheLongerFirst", Text)]
    [InlineData("DividesWithTheLongerLast", Text)]
    [InlineData("ThrowsWithLongNames", Text)]
    [InlineData("JoinsInAStruct", Text)]
    [InlineData("SaysANameOfAStruct", Text)]
    [InlineData("JoinsBesideAPart", Text)]
    [InlineData("SaysAPart", Text)]
    [InlineData("WritesForNobody", Text)]
    [InlineData("TakesTheArrayOfASpan", Array)]
    [InlineData("TakesTheArrayOfASpanOfNumbers", Array)]
    [InlineData("TakesTheArrayOfAPartOfASpan", Array)]
    [InlineData("TakesTheArrayOfAChangedSpan", Array)]
    [InlineData("TakesTheArrayOfAChangedPart", Array)]
    [InlineData("TakesTheArrayOfWhatOthersChanged", Array)]
    [InlineData("TakesTheArrayOfWhatIsGivenBack", Array)]
    [InlineData("TakesTheArrayOfOneOfTwo", Array)]
    [InlineData("TakesTheArrayInRounds", Array)]
    [InlineData("CallsForTheArrayOfASpan", Call)]
    [InlineData("TakesTheArrayOfAGivenMemory", Array)]
    [InlineData("TakesTheArrayOfAGivenMemoryOfNumbers", Array)]
    [InlineData("TakesTheArrayOfAPartOfAMemory", Array)]
    [InlineData("TakesTheArrayOfTheSpanOfAMemory", Array)]
    [InlineData("TakesTheArrayOfAMemoryInAField", Array)]
    [InlineData("TakesTheArrayOfAMemoryInAnArray", Array)]
    [InlineData("TakesTheTextOfAMemory", Text)]
    [InlineData("CallsForTheArrayOfAMemory", Call)]
    [InlineData("MakesZeros", Array)]
    [InlineData("MakesAList", Array)]
    [InlineData("MakesADictionary", Array)]
    [InlineData("MakesADictionaryOfTexts", Array)]
    [InlineData("MakesADictionaryWithNull", Array)]
    [InlineData("CallsForADictionary", Call)]
    [InlineData("CallsForZeros", Call)]
    [InlineData("CallsForTheLengthOfZeros", Call)]
    [InlineData("Adds", List)]
    [InlineData("AddsMany", List)]
    [InlineData("CallsAndAdds", Call)]
    [InlineData("PutsInADictionary", List)]
    public void What_may_be_too_long_for_dotnet_is_refused_where_the_method_goes_on(string method, string construct)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.Refused.{method}")).Construct);
    }

    /// <summary>Each of the methods above is asked for, so none has a model that nobody looked at.</summary>
    [Fact]
    public void Each_method_that_is_refused_has_a_test()
    {
        string[] asked = [.. typeof(EndsOfMemoryTests).GetMethod(nameof(What_may_be_too_long_for_dotnet_is_refused_where_the_method_goes_on))!.GetCustomAttributesData()
            .Where(static a => a.AttributeType == typeof(InlineDataAttribute)).Select(static a => (string)((System.Collections.ObjectModel.ReadOnlyCollection<System.Reflection.CustomAttributeTypedArgument>)a.ConstructorArguments[0].Value!)[0].Value!)];
        Type refused = LoadedCopies.New("ends of memory").LoadFromAssemblyPath(CompiledCodeSupport.Samples(true)).GetType(Samples + "+Refused", throwOnError: true)!;
        string[] there = [.. refused.GetMethods(System.Reflection.BindingFlags.Public | System.Reflection.BindingFlags.Static | System.Reflection.BindingFlags.DeclaredOnly).Select(static m => m.Name)];
        Assert.Equal(there.Order(StringComparer.Ordinal), asked.Order(StringComparer.Ordinal));
    }

    /// <summary>In the constructor of an exception the longer one of two texts counts, whichever way it comes from. A field of the object can have any, and a static field has the one that it was given.</summary>
    [Theory]
    [InlineData(20, new[] { "Field" })]
    [InlineData((1 << 20) + 1, new[] { "First", "Last", "Field", "Static" })]
    public void In_the_constructor_of_an_exception_the_longer_of_two_texts_counts(int length, string[] refused)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-").FullName;
        try
        {
            string path = WrittenCSharp.Compile($$"""
                using System;

                public static class Kept { public const string Text = "{{new string('x', length)}}"; public static readonly string Same = Text; }

                public sealed class First : Exception { public readonly string Line; public First(bool a) : base("x") { string line = a ? Kept.Text : "few"; Line = line + "."; } }
                public sealed class Last : Exception { public readonly string Line; public Last(bool a) : base("x") { string line = a ? "few" : Kept.Text; Line = line + "."; } }
                public sealed class Field : Exception { public readonly string Line; public Field(bool a) : base("x") { Line = "many"; string line = a ? Line : "few"; Line = line + "."; } }
                public sealed class Static : Exception { public Static(bool a) : base(Kept.Same + (a ? "." : "!")) { } }

                public static class Use
                {
                    public static int ThrowsFirst(bool a) { try { throw new First(a); } catch (First) { return 1; } catch (Exception) { return 2; } }
                    public static int ThrowsLast(bool a) { try { throw new Last(a); } catch (Last) { return 1; } catch (Exception) { return 2; } }
                    public static int ThrowsField(bool a) { try { throw new Field(a); } catch (Field) { return 1; } catch (Exception) { return 2; } }
                    public static int ThrowsStatic(bool a) { try { throw new Static(a); } catch (Static) { return 1; } catch (Exception) { return 2; } }
                }
                """, folder, "Longer");
            foreach (string method in (string[])["First", "Last", "Field", "Static"])
            {
                if (!refused.Contains(method)) Assert.NotEmpty(CompiledCodeTests.ModelsOf(path, "Use.Throws" + method).Methods);
                else Assert.Equal(Text, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "Use.Throws" + method)).Construct);
            }
        }
        finally { Directory.Delete(folder, recursive: true); }
    }

    /// <summary>Nothing is read from there: .NET looks at the length first.</summary>
    [Fact]
    public void A_span_and_a_memory_can_have_more_elements_than_an_array()
    {
        byte one = 0;
        Assert.Throws<OutOfMemoryException>(() => MemoryMarshal.CreateReadOnlySpan(ref one, System.Array.MaxLength + 1).ToArray());
        ReadOnlyMemory<byte> memory = new LongerThanAnArray().Memory;
        Assert.Equal(System.Array.MaxLength + 1, memory.Length);
        Assert.Throws<OutOfMemoryException>(() => memory.ToArray());
    }

    /// <summary>A memory that nobody can read: only its length counts here.</summary>
    private sealed class LongerThanAnArray : System.Buffers.MemoryManager<byte>
    {
        private readonly byte[] _one = new byte[1];

        public override Span<byte> GetSpan() => MemoryMarshal.CreateSpan(ref _one[0], System.Array.MaxLength + 1);

        public override System.Buffers.MemoryHandle Pin(int elementIndex = 0) => throw new NotSupportedException();

        public override void Unpin() { }

        protected override void Dispose(bool disposing) { }
    }

    /// <summary>So many characters a model counts for a number or a date, whatever the culture is.</summary>
    [Fact]
    public void A_number_or_a_date_is_short_in_each_culture()
    {
        IFormattable[] numbers = [double.MinValue, double.MaxValue, -double.Epsilon, double.NaN, double.NegativeInfinity, float.MinValue, decimal.MinValue, -0.0000000000000000000000000001m, Int128.MinValue, UInt128.MaxValue, long.MinValue, ulong.MaxValue];
        IFormattable[] dates = [DateTime.MaxValue, DateTimeOffset.MinValue, DateOnly.MaxValue, TimeOnly.MaxValue, TimeSpan.MinValue];
        string[] ofWhole = ["D99", "X99", "B99"];
        string[] formats = ["", .. "CEFGNP".Select(static c => $"{c}99"), new string('0', 41), "#," + new string('0', 39), "0." + new string('0', 39), string.Concat(Enumerable.Repeat("0,", 20)), "0" + new string(',', 20) + "." + new string('0', 19)];
        Assert.All(formats, static f => Assert.True(MethodTranslator.HasFormat(isNumber: true, isWhole: false, isEnum: false, f)));
        Assert.All(ofWhole, static f => Assert.True(MethodTranslator.HasFormat(isNumber: true, isWhole: true, isEnum: false, f)));
        (int longest, string which) = (0, "");
        foreach (CultureInfo culture in CultureInfo.GetCultures(CultureTypes.AllCultures))
        {
            foreach (IFormattable number in numbers)
                foreach (string format in number is long or ulong or Int128 or UInt128 ? [.. formats, .. ofWhole] : formats) Write(number, format, culture);
            foreach (IFormattable date in dates) Write(date, null, culture);
        }
        output.WriteLine($"the longest has {longest} characters: {which}");
        Assert.InRange(longest, 1, MethodTranslator.MostOfNumber);

        void Write(IFormattable value, string? format, CultureInfo culture)
        {
            int length = value.ToString(format, culture).Length;
            if (length > longest) (longest, which) = (length, $"{value.GetType().Name} with '{format}' in '{culture.Name}'");
        }
    }

    /// <summary>A message of .NET has no more characters than that, and no more places for one value.</summary>
    [Fact]
    public void A_message_of_dotnet_is_short()
    {
        (int messages, int longest, int places) = (0, 0, 0);
        foreach (string library in Directory.GetFiles(Path.GetDirectoryName(typeof(object).Assembly.Location)!, "System*.dll"))
        {
            using var file = new PEReader(File.OpenRead(library));
            if (!file.HasMetadata) continue;
            MetadataReader metadata = file.GetMetadataReader();
            foreach (ManifestResource resource in metadata.ManifestResources.Select(metadata.GetManifestResource).Where(r => r.Implementation.IsNil && metadata.GetString(r.Name).EndsWith(".resources", StringComparison.Ordinal)))
            {
                BlobReader at = file.GetSectionData(file.PEHeaders.CorHeader!.ResourcesDirectory.RelativeVirtualAddress + (int)resource.Offset).GetReader();
                using var reader = new ResourceReader(new MemoryStream(at.ReadBytes(at.ReadInt32())));
                foreach (string message in reader.Cast<DictionaryEntry>().Select(static e => e.Value).OfType<string>())
                {
                    messages++;
                    longest = Math.Max(longest, message.Length);
                    places = Math.Max(places, PlaceInMessage().Matches(message).GroupBy(static m => m.Value).Select(static g => g.Count()).DefaultIfEmpty().Max());
                }
            }
        }
        output.WriteLine($"{messages} messages, the longest has {longest} characters, and one value up to {places} places");
        Assert.True(messages > 3000, $"{messages} messages");
        Assert.InRange(longest, 1, MethodTranslator.MostOfNumber);
        Assert.InRange(places, 1, MethodTranslator.MostPlacesInMessage);
    }

    [GeneratedRegex(@"\{\d+")]
    private static partial Regex PlaceInMessage();
}
