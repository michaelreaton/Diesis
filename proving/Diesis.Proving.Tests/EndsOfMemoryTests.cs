// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>.NET throws an <c>OutOfMemoryException</c> for a text, array or list that is longer than it allows. A model knows nothing of that, so what may be that long has none where the method goes on afterwards.</summary>
public class EndsOfMemoryTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private const string Samples = "Diesis.Samples.EndsOfMemory";
    private const string Text = "a new text of any length where the end of the memory is caught";
    private const string Call = "a call that makes a text or an array of any length where the end of the memory is caught";
    private const string List = "a list of any length that gets longer where the end of the memory is caught";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_is_short_or_caught_as_something_else_keeps_its_model(bool optimized)
    {
        (int methods, int failed) = IgnoringCaseTests.CompareWithDotnet(Samples, optimized, output);
        // Three of them are called by others.
        Assert.Equal(28, methods);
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
}
