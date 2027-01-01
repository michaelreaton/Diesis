// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Dates whose parts the compiler knows, so that .NET takes its shorter way, and dates of which it knows nothing. All are compiled with optimization from the first call on.</summary>
internal static class KnownDates
{
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2023_1_1() => new DateTime(2023, 1, 1).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2024_1_1() => new DateTime(2024, 1, 1).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2023_1_31() => new DateTime(2023, 1, 31).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2024_1_31() => new DateTime(2024, 1, 31).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2023_1_32() => new DateTime(2023, 1, 32).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2024_1_0() => new DateTime(2024, 1, 0).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2023_2_28() => new DateTime(2023, 2, 28).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2023_2_29() => new DateTime(2023, 2, 29).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2024_2_29() => new DateTime(2024, 2, 29).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_1900_2_29() => new DateTime(1900, 2, 29).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2000_2_29() => new DateTime(2000, 2, 29).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2023_12_31() => new DateTime(2023, 12, 31).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2024_12_31() => new DateTime(2024, 12, 31).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_1_1_1() => new DateTime(1, 1, 1).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_9999_12_31() => new DateTime(9999, 12, 31).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_0_1_1() => new DateTime(0, 1, 1).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_10000_1_1() => new DateTime(10000, 1, 1).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2024_0_1() => new DateTime(2024, 0, 1).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2024_13_1() => new DateTime(2024, 13, 1).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long On_2024_4_31() => new DateTime(2024, 4, 31).Ticks;

    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long InJanuary(int year, int day) => new DateTime(year, 1, day).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long InFebruary(int year, int day) => new DateTime(year, 2, day).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long InDecember(int year, int day) => new DateTime(year, 12, day).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long InJanuaryAtNoon(int year, int day) => new DateTime(year, 1, day, 12, 30, 59).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static int DayInJanuary(int year, int day) => new DateOnly(year, 1, day).DayNumber;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static int DayInFebruary(int year, int day) => new DateOnly(year, 2, day).DayNumber;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static int DaysOfJanuary(int year, int more) => DateTime.DaysInMonth(year, 1) + more;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static int DaysOfFebruary(int year, int more) => DateTime.DaysInMonth(year, 2) + more;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long AfterTheEndOfJanuary(int year, int months) => new DateTime(year, 1, 31).AddMonths(months).Ticks;

    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long Of(int year, int month, int day) => new DateTime(year, month, day).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long AtMidnight(int year, int month, int day) => new DateTime(year, month, day, 0, 0, 0).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long AtATime(int hour, int minute, int second) => new DateTime(2024, 1, 31, hour, minute, second).Ticks;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static int DayOf(int year, int month, int day) => new DateOnly(year, month, day).DayNumber;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static int DaysOf(int year, int month, int more) => DateTime.DaysInMonth(year, month) + more;
    [MethodImpl(MethodImplOptions.AggressiveOptimization)] public static long MonthsAfter(int year, int month, int months) => new DateTime(year, month, 28).AddMonths(months).Ticks;
}

/// <summary>
/// .NET asks in some methods whether the compiler knows a number, and goes one of two ways. A model goes the way for a number that is not known, so the other one has to do the same.
/// </summary>
public class KnownConstantTests
{
    private static readonly string Here = typeof(KnownDates).Assembly.Location;

    public static TheoryData<string> Constants => [.. typeof(KnownDates).GetMethods(BindingFlags.Public | BindingFlags.Static).Where(static m => m.GetParameters().Length == 0).Select(static m => m.Name)];

    [Theory]
    [MemberData(nameof(Constants))]
    public void A_date_with_known_parts_has_the_ticks_of_its_model(string method) => Compare(method, [[]]);

    [Theory]
    [InlineData(nameof(KnownDates.InJanuary))]
    [InlineData(nameof(KnownDates.InFebruary))]
    [InlineData(nameof(KnownDates.InDecember))]
    [InlineData(nameof(KnownDates.InJanuaryAtNoon))]
    [InlineData(nameof(KnownDates.DayInJanuary))]
    [InlineData(nameof(KnownDates.DayInFebruary))]
    [InlineData(nameof(KnownDates.DaysOfJanuary))]
    [InlineData(nameof(KnownDates.DaysOfFebruary))]
    [InlineData(nameof(KnownDates.AfterTheEndOfJanuary))]
    public void A_date_in_a_known_month_agrees_with_dotnet(string method)
        => Compare(method, from year in Years from other in Others select new object?[] { year, other });

    [Theory]
    [InlineData(nameof(KnownDates.Of))]
    [InlineData(nameof(KnownDates.AtMidnight))]
    [InlineData(nameof(KnownDates.DayOf))]
    [InlineData(nameof(KnownDates.DaysOf))]
    [InlineData(nameof(KnownDates.MonthsAfter))]
    public void A_date_with_parts_that_are_not_known_agrees_with_dotnet(string method)
        => Compare(method, from year in Years from month in Enumerable.Range(-1, 16) from other in Others select new object?[] { year, month, other });

    [Fact]
    public void A_date_with_a_time_agrees_with_dotnet()
        => Compare(nameof(KnownDates.AtATime), from hour in (int[])[-1, 0, 1, 23, 24] from minute in (int[])[-1, 0, 59, 60] from second in (int[])[-1, 0, 59, 60, 61] select new object?[] { hour, minute, second });

    /// <summary>
    /// The model holds for the instructions that were looked at. Another version of .NET can ask for another reason. When this fails, read the method, see whether both answers still do the same, and only
    /// then write its instructions into <c>MethodTranslator.Constants.cs</c>.
    /// </summary>
    [Fact]
    public void This_version_of_dotnet_makes_ticks_with_the_instructions_that_were_looked_at()
    {
        string text = CompiledCodeTests.ModelsOf(typeof(object).Assembly.Location, "System.DateTime.DateToTicks").Write();
        // Only these two entries are read for January, so it does not matter which of the tables it is.
        Assert.Contains("def Compiled.System.DateTime.get_DaysToMonth365 : Dotnet.Outcome (Array (BitVec 32)) :=\n  .value #[0#32, 31#32, 59#32,", text, StringComparison.Ordinal);
        Assert.Contains("def Compiled.System.DateTime.get_DaysToMonth366 : Dotnet.Outcome (Array (BitVec 32)) :=\n  .value #[0#32, 31#32, 60#32,", text, StringComparison.Ordinal);
    }

    /// <summary>Each method of .NET that asks: a model with one memory follows one way where both do the same, and leaves the question open in the others. When this fails, read the new method and see where it belongs.</summary>
    [Fact]
    public void Each_method_that_asks_was_looked_at()
    {
        using var library = CodeLibrary.Beside(typeof(object).Assembly.Location, System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location));
        CodeAssembly core = library.Load(typeof(object).Assembly.GetName().Name!);
        CilMethod[] asking = [.. core.Metadata.TypeDefinitions.SelectMany(t => CilMethod.OfType(core, t)).Where(static m => m.Address != 0 && Asks(m))];
        string[] both = ["System.DateTime.DateToTicks", "System.SpanHelpers.IndexOfAnyValueType", "System.String.Contains", "System.String.EndsWith", "System.String.StartsWith"];
        Assert.Equal(both, asking.Where(KnownConstants.AreTheSame).Select(Name).Order(StringComparer.Ordinal));
        // A model of GetTypeCode does not go into it, and for the others nobody has shown that both ways do the same.
        string[] open = ["System.Math.SinCos", "System.MathF.SinCos", "System.Numerics.Matrix3x2.get_Item", "System.Numerics.Matrix3x2.set_Item", "System.Numerics.Matrix4x4.Shuffle2", "System.Numerics.Matrix4x4.get_Item", "System.Numerics.Matrix4x4.set_Item", "System.Type.GetTypeCode"];
        Assert.Empty(asking.Where(static m => !KnownConstants.AreTheSame(m)).Select(Name).Except(open));

        static string Name(CilMethod method) => $"{method.TypeName}.{method.Name}";
        static bool Asks(CilMethod method)
        {
            MetadataReader metadata = method.Assembly.Metadata;
            return CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display).Any(i =>
            {
                if (i.Operation != ILOpCode.Call) return false;
                EntityHandle to = MetadataTokens.EntityHandle((int)i.Operand);
                if (to.Kind == HandleKind.MethodSpecification) to = metadata.GetMethodSpecification((MethodSpecificationHandle)to).Method;
                return to.Kind == HandleKind.MethodDefinition && metadata.StringComparer.Equals(metadata.GetMethodDefinition((MethodDefinitionHandle)to).Name, "IsKnownConstant");
            });
        }
    }

    /// <summary>The question in any other method is refused, since nobody has looked at both ways.</summary>
    [Fact]
    public void Another_method_that_asks_is_refused()
        => Assert.Equal("the question whether the compiler knows a constant",
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(typeof(object).Assembly.Location, "System.Type.GetTypeCode")).Construct);

    private static readonly int[] Years = [int.MinValue, -1, 0, 1, 4, 100, 400, 1900, 2000, 2023, 2024, 9999, 10000, int.MaxValue], Others = [int.MinValue, -1, 0, 1, 13, 28, 29, 30, 31, 32, int.MaxValue];

    private static void Compare(string method, IEnumerable<object?[]> inputs)
    {
        // With a time of day, .NET on Windows first asks the system whether it counts leap seconds. Nothing is known about the answer.
        if (OperatingSystem.IsWindows() && method is (nameof(KnownDates.InJanuaryAtNoon) or nameof(KnownDates.AtMidnight) or nameof(KnownDates.AtATime)))
        {
            NotModeledException refused = Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Here, $"{typeof(KnownDates).FullName}.{method}"));
            Assert.Contains("System.DateTime.get_SystemSupportsLeapSeconds()", refused.Message, StringComparison.Ordinal);
            return;
        }
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(KnownDates).FullName}.{method}");
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(KnownDates).GetMethod(method)!;
        var runner = new ModelRunner(models);
        foreach (object?[] input in inputs)
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): model {ends}, .NET {exception ?? result?.ToString()}");
        }
    }
}
