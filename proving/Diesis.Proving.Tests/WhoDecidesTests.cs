// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Diesis.Samples.Calls;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Whether an unknown call is decided by whoever calls the method, or by code that is there.</summary>
public sealed class WhoDecidesTests : IDisposable
{
    private readonly Assembly _loaded = typeof(WhoDecidesSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(WhoDecidesSamples).Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    public static TheoryData<string, string> Samples()
    {
        var all = new TheoryData<string, string>();
        foreach (Type kind in new[] { typeof(WhoDecidesSamples.ByCaller), typeof(WhoDecidesSamples.ByName), typeof(WhoDecidesSamples.ByCode), typeof(WhoDecidesSamples.ByNobody) })
            foreach (MethodInfo method in kind.GetMethods(BindingFlags.Public | BindingFlags.Static | BindingFlags.DeclaredOnly)) all.Add(kind.Name, method.Name);
        return all;
    }

    [Theory]
    [MemberData(nameof(Samples))]
    public void Who_decides_an_unknown_call_is_found_from_where_its_object_comes(string kind, string method)
    {
        OpenCall[] calls = CallsOf(kind, method, CodeModels.Closest);
        Decider worst = calls.Where(static c => !c.IsAsked).Select(static c => c.Who).DefaultIfEmpty(Decider.Nobody).Max();
        Assert.True(worst.ToString() == kind[2..], string.Join(Environment.NewLine, calls.Select(static c => $"{c.Who}: {c.Call.Unknown} <- {c.Why}")));
        Assert.All(calls, static c => Assert.Equal(c.Who == Decider.Code, c.Why is not null));
    }

    [Theory]
    [InlineData("ByCaller", "OfBoth", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Named")]
    [InlineData("ByNobody", "OfHeldTable", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Named")]
    [InlineData("ByNobody", "OfHeldPair", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Named")]
    [InlineData("ByNobody", "OfRelayed", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Named")]
    [InlineData("ByNobody", "OfRelayedByName", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Named")]
    [InlineData("ByNobody", "OfOwnList", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Named")]
    [InlineData("ByNobody", "OfOwnParts", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Named")]
    [InlineData("ByNobody", "OfShared", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Named")]
    [InlineData("ByNobody", "OfOwnDelegate", "a System.Func<int> that runs lambda 1 in `Diesis.Samples.Calls.WhoDecidesSamples.ByNobody.OfOwnDelegate`")]
    [InlineData("ByCode", "OfHole", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Named")]
    [InlineData("ByCode", "OfProvider", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Provider")]
    [InlineData("ByCode", "OfSealedInHole", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Ticket")]
    [InlineData("ByCode", "OfSealedFromField", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Ticket")]
    [InlineData("ByCode", "OfSealedFromArray", "an object of Diesis.Samples.Calls.WhoDecidesSamples.Ticket")]
    public void A_class_that_the_model_does_not_ask_for_is_named(string kind, string method, string why)
        => Assert.Contains(CallsOf(kind, method, static m => m), c => c.Who == Decider.Code && c.Why == why);

    [Fact]
    public void A_caller_who_gives_an_object_of_a_sealed_class_does_not_decide_what_it_does()
        => Assert.All(CallsOf("ByCaller", "OfSealedGiven", CodeModels.Closest), static c => Assert.Equal(c.Call.Method.Name == "Invoke" ? Decider.Caller : Decider.Nobody, c.Who));

    /// <summary>The system, a debugger or the culture of the machine is no code.</summary>
    [Theory]
    [InlineData("ByNobody", "OfParent", true)]
    [InlineData("ByNobody", "OfDebugger", true)]
    [InlineData("ByName", "OfPattern", false)]
    [InlineData("ByName", "OfField", false)]
    public void A_call_that_only_asks_the_surroundings_is_named_as_such(string kind, string method, bool isAsked)
    {
        OpenCall[] calls = [.. CallsOf(kind, method, CodeModels.Closest).Where(static c => c.Who == Decider.Name)];
        Assert.NotEmpty(calls);
        Assert.Equal(isAsked, calls.All(static c => c.IsAsked));
    }

    private OpenCall[] CallsOf(string kind, string method, Func<CilMethod, CilMethod> model)
    {
        MethodInfo of = typeof(WhoDecidesSamples).GetNestedType(kind, BindingFlags.NonPublic)!.GetMethod(method)!;
        return [.. TypeChoices.Of(new CilMethod(_library.Open(_loaded.Location), (MethodDefinitionHandle)MetadataTokens.EntityHandle(of.MetadataToken))).Select(model).SelectMany(WhoDecides.Of)];
    }
}
