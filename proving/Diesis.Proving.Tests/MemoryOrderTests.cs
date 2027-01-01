// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>What only shows with a model that knows loops and calls with one memory.</summary>
internal static class MemoryOrderSamples
{
    // The loop is entered at two places. What runs before its beginning is written once more in front of it.
    public static int EqualsInALoopWithTwoBeginnings(bool isLate, string? s, int[] a)
    {
        int i = 0, sum = 0;
        if (isLate) goto Late;
    Again:
        i++;
    Late:
        sum = unchecked(sum + Taken(a[i], s!.Equals("ab")));
        if (i < 3) goto Again;
        return sum;
    }

    // Both fail for the same text, and .NET writes the second one out for a constant.
    public static int EndsWithBesideStartsWith(string? s) => unchecked((s!.StartsWith("((", StringComparison.Ordinal) ? 1 : 0) + (s.EndsWith("))", StringComparison.Ordinal) ? 2 : 0));
    public static int EndsWithBesideStartsWithOfAnother(string? s, string? t) => unchecked((s!.StartsWith("((", StringComparison.Ordinal) ? 1 : 0) + (t!.EndsWith("))", StringComparison.Ordinal) ? 2 : 0));
    public static int EndsWithBesideAChange(string? s, int n) { int x = n; try { return Taken(Set(ref x), s!.Length > 3) + (s.EndsWith("ab", StringComparison.Ordinal) ? 1 : 0); } catch (NullReferenceException) { return x; } }

    public static int EqualsInTheMiddle(string? s, int[] a) => Taken(a[0], s!.Equals("ab")) + a[1];
    public static int EndsWithAfterArray(string? s, int[] a) => Taken(a[0], s!.EndsWith("ab", StringComparison.Ordinal));
    public static int StartsWithAfterArray(string? s, int[] a) => Taken(a[0], s!.StartsWith("ab", StringComparison.Ordinal));

    // Nothing stands to the left of these when they run. .NET has finished with a choice before it goes on behind it.
    public static int EqualsAfterAChoiceThatFails(bool isFirst, string? s, int n) => Taken(isFirst ? 5 / n : 7 % n, s!.Equals("ab"));
    public static int EqualsOfWhatAChoiceGives(string?[] a, int n) => Taken(7 / n, IsNamed(a[0]?.ToUpperInvariant(), "AB"));
    public static int EqualsOfAChoiceThatFails(string? s, int n) => Taken(Set(ref n), IsNamed(n == 1 ? s!.ToUpperInvariant() : s, "ab"));
    public static int EqualsBehindAStatement(string? s, int[] a) { int first = a[0]; return Taken(first, s!.Equals("ab")); }
    public static int EqualsOfWhatTwoArraysHave(string?[] a, string?[] b, int n) => Taken(7 / n, string.Equals(a[0], b[0]));

    // The compiler keeps a span over the row in a variable, and sets it behind the first operand. .NET does this before it counts.
    public static int ZerosInARow(int n)
    {
        Row row = default;
        row[1] = (ulong)(uint)n;
        return unchecked((n * 64) + (64 - BitOperations.LeadingZeroCount(row[n & 3])));
    }

    public static int ZerosOfWhatIsStoredAndThenSet(int n) { int x; return unchecked((x = n) + Set(ref x) + BitOperations.LeadingZeroCount((uint)x)); }

    private static bool IsNamed(string? s, string name) => string.Equals(s, name, StringComparison.Ordinal);

    private static int Set(ref int x) => x = 1;

    [InlineArray(4)]
    public struct Row { private ulong _first; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int Taken(int x, bool flag) => flag ? unchecked(x + 1) : x;
}

/// <summary>.NET does not keep to the order of the code around some calls. A model with one memory says nothing about a statement in which that shows.</summary>
public sealed class MemoryOrderTests : IDisposable
{
    private const string Texts = "string.Equals with a constant text after an operand that has an effect", Larger = "Math.Min or Math.Max with NaN and an operand that has an effect";

    /// <summary>A copy, because .NET compiles that as well as it can from the first call on. Otherwise the order would stay as the code has it.</summary>
    private static readonly Assembly s_loaded = CompiledCodeSupport.LoadCopy(LoadedCopies.New("the order of operands"), typeof(RuntimeOrderSamples).Assembly.Location);

    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(RuntimeOrderSamples).Assembly.Location, System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    [Theory]
    [InlineData(typeof(RuntimeOrderSamples), 90)]
    [InlineData(typeof(MemoryOrderSamples), 2)]
    public void No_model_says_something_else_than_dotnet(Type samples, int atLeast)
    {
        var wrong = new List<string>();
        int compared = 0;
        foreach (MethodInfo method in samples.GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly).Where(static m => !m.IsGenericMethodDefinition))
        {
            MemoryCheck check;
            bool keepsOperands;
            try
            {
                CilMethod compiled = Compiled(method);
                CodeModels.InMemoryWithCallees(compiled);
                keepsOperands = CodeModels.WithConditionsOf(CodeModels.InMemoryOf(compiled)).KeepsOperands;
                check = new MemoryRuns(_library, s_loaded).Check(compiled, 60, new RealInputs(new Random(3), s_loaded));
            }
            catch (NotModeledException)
            {
                // The next test has those of them that matter.
                continue;
            }
            // The condition of such a model says that .NET leaves no operand out. Here it does so in some of them, and then the model says nothing.
            if (check.Difference is { } difference && !keepsOperands) wrong.Add($"{method.Name}: {difference}");
            if (check.Same > 0) compared++;
        }
        Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        Assert.InRange(compared, atLeast, int.MaxValue);
    }

    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterDivZero), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAsSecondArg), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.EqualsHandedAfterArray), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfHandedText), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfHandedTextTurned), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.EqualsWhereItIsNull), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfNullAfterArray), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsAfterItIsSet), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsOfANameAfterADivision), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfALocalThatIsSet), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfAParameterThatIsSet), Texts)]
    [InlineData(nameof(RuntimeOrderSamples.ZerosOfAnIntThatIsSet), "LeadingZeroCount beside a variable that another operand may change")]
    [InlineData(nameof(RuntimeOrderSamples.ZerosBelowALocalThatIsSet), "TrailingZeroCount beside a variable that another operand may change")]
    [InlineData(nameof(RuntimeOrderSamples.MinMagnitudeAfterADivision), Larger)]
    [InlineData(nameof(RuntimeOrderSamples.MaxMagnitudeBeforeADivision), Larger)]
    [InlineData(nameof(RuntimeOrderSamples.MinOfFloatsAfterADivision), Larger)]
    [InlineData(nameof(RuntimeOrderSamples.MinOfVectorsAfterADivision), Larger)]
    [InlineData(nameof(MemoryOrderSamples.ZerosOfWhatIsStoredAndThenSet), "LeadingZeroCount beside a variable that another operand may change")]
    [InlineData(nameof(MemoryOrderSamples.EqualsInALoopWithTwoBeginnings), Texts)]
    [InlineData(nameof(MemoryOrderSamples.EqualsInTheMiddle), Texts)]
    [InlineData(nameof(MemoryOrderSamples.EndsWithBesideStartsWithOfAnother), "string.EndsWith with a constant text after an operand that has an effect")]
    [InlineData(nameof(MemoryOrderSamples.EndsWithBesideAChange), "string.EndsWith with a constant text after an operand that has an effect")]
    [InlineData(nameof(MemoryOrderSamples.EndsWithAfterArray), "string.EndsWith with a constant text after an operand that has an effect")]
    [InlineData(nameof(MemoryOrderSamples.StartsWithAfterArray), "string.StartsWith with a constant text after an operand that has an effect")]
    public void A_model_ends_before_a_statement_that_dotnet_runs_in_another_order(string name, string construct)
        => Assert.Contains(RestsOf(name), c => c.Unknown!.EndsWith(construct, StringComparison.Ordinal));

    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.EqualsPlain))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterSafeValue))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsNonNullAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterShortCircuit))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsBeforeArray))]
    [InlineData(nameof(RuntimeOrderSamples.TurnedEqualsAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.StaticOrdinalAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.OperatorEqualsAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.OperatorEqualsAfterItIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfTwoNamesAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.LeastAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.RootAfterADivision))]
    [InlineData(nameof(MemoryOrderSamples.ZerosInARow))]
    [InlineData(nameof(MemoryOrderSamples.EndsWithBesideStartsWith))]
    [InlineData(nameof(MemoryOrderSamples.EqualsBehindAStatement))]
    [InlineData(nameof(MemoryOrderSamples.EqualsAfterAChoiceThatFails))]
    [InlineData(nameof(MemoryOrderSamples.EqualsOfWhatTwoArraysHave))]
    [InlineData(nameof(MemoryOrderSamples.EqualsOfWhatAChoiceGives))]
    [InlineData(nameof(MemoryOrderSamples.EqualsOfAChoiceThatFails))]
    public void A_model_goes_on_where_nobody_can_see_the_order(string name)
    {
        string rests = string.Join(Environment.NewLine, RestsOf(name).Select(static c => c.Unknown));
        Assert.True(rests.Length == 0, rests);
        Assert.False(CodeModels.InMemoryOf(Compiled(Named(name))).KeepsOperands);
    }

    /// <summary>Where a model with one memory goes on, though the models with places refuse the method, because they do not know as much.</summary>
    private static readonly Dictionary<string, string> s_goesOn = new()
    {
        [nameof(RuntimeOrderSamples.EqualsAfterConditionalArr)] = "the element was read in an earlier block",
        [nameof(RuntimeOrderSamples.EqualsAfterWriteLocalInTry)] = "the method was called in an earlier statement",
        [nameof(RuntimeOrderSamples.AfterEquals)] = AStaticField,
        [nameof(RuntimeOrderSamples.AfterEqualsOfAnObject)] = AStaticField,
        [nameof(RuntimeOrderSamples.AfterACaughtDivision)] = AStaticField,
        [nameof(RuntimeOrderSamples.AfterZeros)] = AStaticField,
        [nameof(RuntimeOrderSamples.MinConditionalArr)] = "the element was read in an earlier block",
        [nameof(RuntimeOrderSamples.MinLocalArr)] = "the element was read in an earlier statement",
        [nameof(RuntimeOrderSamples.MinWriteLocal)] = "the method was called in an earlier statement",
        [nameof(RuntimeOrderSamples.MaxOfChoice)] = "the choice between the two numbers was made in earlier blocks",
        [nameof(RuntimeOrderSamples.MaxWritesBesideEither)] = "the element is written in a statement of its own, and only a local variable is handed over",
        [nameof(RuntimeOrderSamples.MaxOfPair)] = "NaN comes out of a struct, which .NET keeps in a variable",
        [nameof(RuntimeOrderSamples.MaxInALambda)] = "the lambda has a model of its own, and that one ends",
        [nameof(RuntimeOrderSamples.SingleNegated)] = InALocal,
        [nameof(RuntimeOrderSamples.SingleOfADouble)] = InALocal,
        [nameof(RuntimeOrderSamples.SingleAsADouble)] = InALocal,
        [nameof(RuntimeOrderSamples.SingleOfInfinities)] = InALocal,
        [nameof(RuntimeOrderSamples.MaxNegated)] = InALocal,
        [nameof(RuntimeOrderSamples.MaxPlusOne)] = InALocal,
        [nameof(RuntimeOrderSamples.MinOfInfinities)] = InALocal,
        [nameof(RuntimeOrderSamples.MaxOfZeros)] = InALocal,
        [nameof(RuntimeOrderSamples.MaxOfWholeZeros)] = InALocal,
    };

    private const string AStaticField = "the model reads the static field in the memory, and says nothing of the static constructor that wrote it";

    private const string InALocal = "NaN comes from a local variable, and .NET does not know what is in it where it reads the call";

    /// <summary>
    /// Not every run of .NET shows the order: a method that runs for the first time is not optimized, and each version of .NET puts other methods into their callers. So this asks the older models as well, which were written for the same rule.
    /// </summary>
    [Fact]
    public void A_model_ends_or_has_a_condition_wherever_the_other_kind_of_model_is_refused_because_of_the_order()
    {
        var wrong = new List<string>();
        int ends = 0;
        foreach (MethodInfo method in typeof(RuntimeOrderSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly).Where(static m => !m.IsGenericMethodDefinition))
        {
            CilMethod compiled = Compiled(method);
            if (Record.Exception(() => new CodeModels().Add(compiled)) is not NotModeledException { Construct: var why } || !new[] { "after an operand that has an effect", "beside a variable that another operand may change", Larger }.Any(why.EndsWith)) continue;
            bool goesOn;
            try
            {
                goesOn = RestsOf(method.Name).Length == 0 && !CodeModels.InMemoryOf(compiled).KeepsOperands;
            }
            catch (NotModeledException)
            {
                goesOn = false;
            }
            if (!goesOn) ends++;
            if (goesOn != s_goesOn.ContainsKey(method.Name)) wrong.Add($"{method.Name}: {(goesOn ? "goes on" : "ends")}, and the other kind says {why}");
        }
        Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        Assert.InRange(ends, 40, int.MaxValue);
    }

    /// <summary>.NET 10 and 11 do not always calculate it as its code says, and with a constant the whole method can be one that does not run.</summary>
    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.Log2AfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.Log2OfALongAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.Log2OfAConstantAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.Log2OfANativeNumberAfterADivision))]
    public void A_method_with_a_logarithm_of_a_signed_number_has_no_model(string name)
        => Assert.Equal(MethodTranslator.SignedLogarithm, Assert.Throws<NotModeledException>(() => CodeModels.InMemoryOf(Compiled(Named(name)))).Construct);

    private static MethodInfo Named(string name) => (typeof(RuntimeOrderSamples).GetMethod(name) ?? typeof(MemoryOrderSamples).GetMethod(name))!;

    private CilMethod Compiled(MethodInfo method)
        => CilMethod.OfType(_library.Open(typeof(RuntimeOrderSamples).Assembly.Location), MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);

    private MemoryCallStep[] RestsOf(string name)
        => [.. MethodTranslator.EveryPlace(CodeModels.InMemoryOf(Compiled(Named(name))).Root).Select(static p => p.Step).OfType<MemoryCallStep>().Where(static c => c.IsRest).Distinct()];
}
