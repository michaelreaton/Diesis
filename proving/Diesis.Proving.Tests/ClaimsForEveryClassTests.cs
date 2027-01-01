// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Claims about a generic method for every class at once. The theorems are in <c>proving/scripts/compiled-code/Claims.lean</c>.</summary>
public class ClaimsForEveryClassTests
{
    private const string OneOfTwo = "Claims.either_gives_one_of_two", Nulls = "Claims.null_is_equal_to_null";

    private static readonly MethodInfo s_either = CodeProofsTests.Sample("Either").GetMethod("Of")!;

    private static ClaimResult Check(string theorem, string[]? names = null, Delegate[]? about = null, Type[]? types = null, string? otherwise = null)
    {
        (string states, string print) = CodeProofsTests.Agreed(theorem);
        return CodeProofsTests.Proofs.Check(new CodeClaim
        {
            Theorem = theorem, States = states, Fingerprint = print, AboutNames = names ?? [], About = about ?? [], AboutTypes = types ?? [], Otherwise = otherwise is null ? null : CodeProofsTests.Old(otherwise),
        });
    }

    [Theory]
    [InlineData(OneOfTwo, "Diesis.Samples.Either.Of<T>, Diesis.Samples")]
    [InlineData(OneOfTwo, "Diesis.Samples.Either.Of<>(bool, T, T), Diesis.Samples")]
    [InlineData(Nulls, "Diesis.Samples.OfAnyType.AreEqual<T>, Diesis.Samples")]
    public void A_claim_names_a_method_for_every_class(string theorem, string name)
    {
        ClaimResult result = Check(theorem, names: [name]);
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);
    }

    [Fact]
    public void A_theorem_about_every_class_is_about_a_method_with_one_and_not_about_one_with_a_struct()
    {
        Assert.Equal(ClaimStatus.Proved, Check(OneOfTwo, about: [CodeProofsTests.Method(s_either.MakeGenericMethod(typeof(string)), null)]).Status);
        Assert.Equal(ClaimStatus.Proved, Check(OneOfTwo, types: [s_either.DeclaringType!]).Status);
        ClaimResult ofNumber = Check(OneOfTwo, about: [CodeProofsTests.Method(s_either.MakeGenericMethod(typeof(int)), null)]);
        Assert.Equal(ClaimStatus.NotProved, ofNumber.Status);
        Assert.Contains("says nothing about Compiled.Diesis.Samples.Either.Of_of_int.", ofNumber.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void An_old_test_with_a_class_is_replaced_and_one_with_a_struct_is_not()
    {
        const string Name = "Diesis.Samples.Either.Of<T>, Diesis.Samples";
        Assert.Equal(ClaimStatus.Proved, Check(OneOfTwo, names: [Name], otherwise: "EitherOfTexts").Status);
        Assert.Equal(["Diesis.Samples.Either.Of<int>(bool, int, int)"], CodeProofsTests.LeftOut(Check(OneOfTwo, names: [Name], otherwise: "EitherOfInt")));
    }

    /// <summary>The model is not right when another thread writes. The one without this condition is in the file too, and a statement must not speak of it, not even beside the other one.</summary>
    [Fact]
    public void No_statement_leaves_out_what_a_model_asks_for()
    {
        ClaimResult result = Check("Claims.null_is_equal_to_null_and_no_condition", names: ["Diesis.Samples.OfAnyType.AreEqual<T>, Diesis.Samples"]);
        Assert.Equal(ClaimStatus.CodeChanged, result.Status);
        Assert.Contains("there is Compiled.Diesis.Samples.OfAnyType.AreEqual_of_any_T.inMemory.when, which asks for it", result.Message, StringComparison.Ordinal);
    }
}
