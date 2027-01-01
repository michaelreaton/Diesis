// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Claims about <see cref="DateTime"/> addition and <see cref="TimeSpan"/> whole-number factories for <c>--propose</c>.</summary>
internal static class ProposedDateAdd
{
    private const long MaxTicks = 3_155_378_975_999_999_999L;
    private const int MaxDays = 3_652_058;
    private const int MaxHours = 87_649_415;

    /// <summary>Whenever <c>d.AddDays(n)</c> stays inside the calendar, adding <c>-n</c> days returns <c>d</c> with the same <see cref="DateTimeKind"/>.</summary>
    public static bool AddDaysRoundTrip(DateTime d, int n)
    {
        long ticks = d.Ticks;
        if (ticks > MaxTicks) return true;
        if (n < -MaxDays || n > MaxDays) return true;
        long shiftedTicks = ticks + (long)n * TimeSpan.TicksPerDay;
        if (shiftedTicks < 0 || shiftedTicks > MaxTicks) return true;
        DateTime back = d.AddDays(n).AddDays(-n);
        return back == d && back.Kind == d.Kind;
    }

    /// <summary>For every <c>int n</c> (including <see cref="int.MinValue"/>), <c>d.AddDays(n)</c> either leaves the calendar or round-trips cleanly.</summary>
    public static bool AddDaysRoundTripOrThrows(DateTime d, int n)
    {
        if (d.Ticks > MaxTicks) return true;
        DateTime shifted;
        try
        {
            shifted = d.AddDays(n);
        }
        catch (ArgumentOutOfRangeException)
        {
            return true;
        }
        DateTime back = shifted.AddDays(-n);
        return back == d && back.Kind == d.Kind;
    }

    /// <summary>For <c>AddSeconds</c>, <c>n != int.MinValue</c> is needed because <c>-int.MinValue</c> wraps and stays inside the calendar.</summary>
    public static bool AddSecondsRoundTrip(DateTime d, int n)
    {
        long ticks = d.Ticks;
        if (ticks > MaxTicks || n == int.MinValue) return true;
        long shiftedTicks = ticks + (long)n * TimeSpan.TicksPerSecond;
        if (shiftedTicks < 0 || shiftedTicks > MaxTicks) return true;
        DateTime back = d.AddSeconds(n).AddSeconds(-n);
        return back == d && back.Kind == d.Kind;
    }

    /// <summary><c>AddDays</c> with an <c>int</c> adds <c>days * TicksPerDay</c> ticks and preserves <see cref="DateTimeKind"/>.</summary>
    public static bool AddDaysMatchesTicks(DateTime d, int days)
    {
        long ticks = d.Ticks;
        if (ticks > MaxTicks || days < -MaxDays || days > MaxDays) return true;
        long delta = (long)days * TimeSpan.TicksPerDay;
        if ((ulong)(ticks + delta) > MaxTicks) return true;
        DateTime result = d.AddDays(days);
        return result.Ticks == ticks + delta && result.Kind == d.Kind;
    }

    /// <summary><c>AddHours</c> with an <c>int</c> adds <c>hours * TicksPerHour</c> ticks and preserves <see cref="DateTimeKind"/>.</summary>
    public static bool AddHoursMatchesTicks(DateTime d, int hours)
    {
        long ticks = d.Ticks;
        if (ticks > MaxTicks || hours < -MaxHours || hours > MaxHours) return true;
        long delta = (long)hours * TimeSpan.TicksPerHour;
        if ((ulong)(ticks + delta) > MaxTicks) return true;
        DateTime result = d.AddHours(hours);
        return result.Ticks == ticks + delta && result.Kind == d.Kind;
    }

    /// <summary><c>AddMinutes</c> with an <c>int</c> adds <c>minutes * TicksPerMinute</c> ticks and preserves <see cref="DateTimeKind"/>.</summary>
    public static bool AddMinutesMatchesTicks(DateTime d, int minutes)
    {
        long ticks = d.Ticks;
        if (ticks > MaxTicks) return true;
        long delta = (long)minutes * TimeSpan.TicksPerMinute;
        if ((ulong)(ticks + delta) > MaxTicks) return true;
        DateTime result = d.AddMinutes(minutes);
        return result.Ticks == ticks + delta && result.Kind == d.Kind;
    }

    /// <summary><c>AddSeconds</c> with an <c>int</c> adds <c>seconds * TicksPerSecond</c> ticks and preserves <see cref="DateTimeKind"/>.</summary>
    public static bool AddSecondsMatchesTicks(DateTime d, int seconds)
    {
        long ticks = d.Ticks;
        if (ticks > MaxTicks) return true;
        long delta = (long)seconds * TimeSpan.TicksPerSecond;
        if ((ulong)(ticks + delta) > MaxTicks) return true;
        DateTime result = d.AddSeconds(seconds);
        return result.Ticks == ticks + delta && result.Kind == d.Kind;
    }

    /// <summary><c>AddMilliseconds</c> with an <c>int</c> adds <c>millis * TicksPerMillisecond</c> ticks and preserves <see cref="DateTimeKind"/>.</summary>
    public static bool AddMillisecondsMatchesTicks(DateTime d, int millis)
    {
        long ticks = d.Ticks;
        if (ticks > MaxTicks) return true;
        long delta = (long)millis * TimeSpan.TicksPerMillisecond;
        if ((ulong)(ticks + delta) > MaxTicks) return true;
        DateTime result = d.AddMilliseconds(millis);
        return result.Ticks == ticks + delta && result.Kind == d.Kind;
    }

    /// <summary><c>AddMicroseconds</c> with an <c>int</c> adds <c>micros * TicksPerMicrosecond</c> ticks and preserves <see cref="DateTimeKind"/>.</summary>
    public static bool AddMicrosecondsMatchesTicks(DateTime d, int micros)
    {
        long ticks = d.Ticks;
        if (ticks > MaxTicks) return true;
        long delta = (long)micros * TimeSpan.TicksPerMicrosecond;
        if ((ulong)(ticks + delta) > MaxTicks) return true;
        DateTime result = d.AddMicroseconds(micros);
        return result.Ticks == ticks + delta && result.Kind == d.Kind;
    }

    /// <summary>Within the valid range, <c>TimeSpan.FromDays((double)n)</c> agrees with <c>TimeSpan.FromDays(n)</c>.</summary>
    public static bool TimeSpanFromDaysDoubleMatchesInt(int n)
    {
        if (n < -10_675_199 || n > 10_675_199) return true;
        return TimeSpan.FromDays((double)n) == TimeSpan.FromDays(n);
    }

    // ---- Planted faults (each must be refuted) ----

    /// <summary>Wrong at <see cref="int.MinValue"/>: <c>-n</c> wraps to <see cref="int.MinValue"/>, so neither call leaves the calendar and the result is wrong.</summary>
    public static bool WrongAddSecondsRoundTripForgetsMinValue(DateTime d, int n)
    {
        if (d.Ticks > MaxTicks) return true;
        try
        {
            DateTime back = d.AddSeconds(n).AddSeconds(-n);
            return back == d && back.Kind == d.Kind;
        }
        catch (ArgumentOutOfRangeException)
        {
            return true;
        }
    }

    /// <summary>Wrong by one day.</summary>
    public static bool WrongAddDaysRoundTripOffByOne(DateTime d, int n)
    {
        long ticks = d.Ticks;
        if (ticks > MaxTicks || n < -1000 || n > 1000) return true;
        long shiftedTicks = ticks + (long)n * TimeSpan.TicksPerDay;
        if (shiftedTicks < TimeSpan.TicksPerDay || shiftedTicks > MaxTicks - TimeSpan.TicksPerDay) return true;
        return d.AddDays(n).AddDays(-n + 1) == d;
    }

    /// <summary>Wrong because it forgets the calendar end check, so <c>AddDays</c> throws.</summary>
    public static bool WrongAddDaysOmitsCalendarGuard(DateTime d, int n)
    {
        if (d.Ticks > MaxTicks || n < -MaxDays || n > MaxDays) return true;
        return d.AddDays(n).AddDays(-n) == d;
    }

    /// <summary>Wrong because <c>AddDays</c> preserves <see cref="DateTimeKind.Utc"/>.</summary>
    public static bool WrongAddDaysDropsKind(long ticks, int n)
    {
        if (ticks < 0 || ticks > MaxTicks || n < -10 || n > 10) return true;
        long shiftedTicks = ticks + (long)n * TimeSpan.TicksPerDay;
        if (shiftedTicks < 0 || shiftedTicks > MaxTicks) return true;
        return new DateTime(ticks, DateTimeKind.Utc).AddDays(n).Kind == DateTimeKind.Unspecified;
    }

    /// <summary>Wrong because <c>TimeSpan.FromDays(double)</c> throws <see cref="OverflowException"/>, not <see cref="ArgumentOutOfRangeException"/>.</summary>
    public static bool WrongTimeSpanFromDaysDoubleExceptionType(int n)
    {
        if (n >= -10_675_199 && n <= 10_675_199) return true;
        try
        {
            _ = TimeSpan.FromDays((double)n);
            return false;
        }
        catch (ArgumentOutOfRangeException)
        {
            return true;
        }
    }
}

/// <summary>
/// <see cref="DateTime.AddDays"/> and its relatives with whole numbers, plus <see cref="TimeSpan"/> whole-number factories,
/// get exact 64-bit whole-number models that agree with .NET in all bits and kinds, while non-whole <c>double</c> calls stay unchanged
/// and precision-losing or NaN forms are refused by name.
/// </summary>
public class DateAddTests
{
    private const string Samples = "Diesis.Samples.DateAdd";
    private const string OpaqueSamples = "Diesis.Samples.OpaqueDateAdd";
    private const string Refused = "Diesis.Samples.RefusedDateAdd";

    private const long MaxTicks = 3_155_378_975_999_999_999L;

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_date_add_model_agrees_with_dotnet_on_generated_inputs(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, Samples);
        var runner = new ModelRunner(models);
        var context = LoadedCopies.New("date-add");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var wrong = new List<string>();
        var random = new Random(19);
        int runs = 0, methods = 0;
        foreach ((MethodModel model, _) in models.Methods)
        {
            if (model.Method.TypeName != Samples) continue;
            methods++;
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 120))
            {
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends))
                    wrong.Add($"{call}: the model {ends}, the method {exception ?? result?.Literal.ToString(CultureInfo.InvariantCulture)}");
                runs++;
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(methods >= 60, $"only {methods} methods");
        Assert.True(runs > 1000, $"only {runs} runs");
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Every_date_and_timespan_method_agrees_with_dotnet_at_calendar_and_unit_limits(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, Samples);
        var runner = new ModelRunner(models);
        var context = LoadedCopies.New("date-add-edges");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var wrong = new List<string>();
        int checks = 0;

        long[] sampleTicks =
        [
            0L,
            1L,
            TimeSpan.TicksPerDay - 1,
            TimeSpan.TicksPerDay,
            new DateTime(2024, 6, 15, 12, 30, 45, 500).Ticks,
            MaxTicks - TimeSpan.TicksPerDay,
            MaxTicks - 1,
            MaxTicks,
        ];
        // All three DateTimeKind encodings plus the internal LocalAmbiguousDst bit pattern (0xC000...).
        ulong[] kindFlags =
        [
            0x0000_0000_0000_0000UL,
            0x4000_0000_0000_0000UL,
            0x8000_0000_0000_0000UL,
            0xC000_0000_0000_0000UL,
        ];
        ulong[] rawDates = [.. from t in sampleTicks from k in kindFlags select (ulong)t | k];

        void CheckDateMethod(string name, IEnumerable<object?> values)
        {
            MethodModel model = models.Methods.Single(m => m.Model.Method.TypeName == Samples && m.Model.Method.Name == name).Model;
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (ulong raw in rawDates)
            {
                object? dateLeaf = model.Inputs[0] is null ? Unsafe.BitCast<ulong, DateTime>(raw) : raw;
                foreach (object? value in values)
                {
                    object?[] leaves = [dateLeaf, value];
                    (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, leaves, place => wrong.Add($"{name} changes {place}"));
                    if (!runner.Agrees(model, given, result, exception, out string ends))
                        wrong.Add($"{name}(0x{raw:X16}, {value}): model {ends}, .NET {exception ?? result?.ToString()}");
                    checks++;
                }
            }
        }

        void CheckDateNoArg(string name)
        {
            MethodModel model = models.Methods.Single(m => m.Model.Method.TypeName == Samples && m.Model.Method.Name == name).Model;
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (ulong raw in rawDates)
            {
                object? dateLeaf = model.Inputs[0] is null ? Unsafe.BitCast<ulong, DateTime>(raw) : raw;
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [dateLeaf], place => wrong.Add($"{name} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends))
                    wrong.Add($"{name}(0x{raw:X16}): model {ends}, .NET {exception ?? result?.ToString()}");
                checks++;
            }
        }

        void CheckTimeSpanMethod(string name, IEnumerable<object?> values)
        {
            MethodModel model = models.Methods.Single(m => m.Model.Method.TypeName == Samples && m.Model.Method.Name == name).Model;
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (object? value in values)
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [value], place => wrong.Add($"{name} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends))
                    wrong.Add($"{name}({value}): model {ends}, .NET {exception ?? result?.ToString()}");
                checks++;
            }
        }

        // DateTime.Add* with int at each method's exact limit and one step to each side, plus int.MinValue/MaxValue.
        CheckDateMethod("AddDaysInt", new object?[] { int.MinValue, -3_652_059, -3_652_058, -3_652_057, -1, 0, 1, 3_652_057, 3_652_058, 3_652_059, int.MaxValue });
        CheckDateMethod("AddHoursInt", new object?[] { int.MinValue, -87_649_416, -87_649_415, -87_649_414, -1, 0, 1, 87_649_414, 87_649_415, 87_649_416, int.MaxValue });
        CheckDateMethod("AddMinutesInt", new object?[] { int.MinValue, -1_000_000, -1, 0, 1, 1_000_000, int.MaxValue });
        CheckDateMethod("AddSecondsInt", new object?[] { int.MinValue, -1_000_000, -1, 0, 1, 1_000_000, int.MaxValue });
        CheckDateMethod("AddMillisecondsInt", new object?[] { int.MinValue, -1_000_000, -1, 0, 1, 1_000_000, int.MaxValue });
        CheckDateMethod("AddMicrosecondsInt", new object?[] { int.MinValue, -1_000_000, -1, 0, 1, 1_000_000, int.MaxValue });

        // Narrow integer types on AddDays.
        CheckDateMethod("AddDaysSByte", new object?[] { sbyte.MinValue, (sbyte)-1, (sbyte)0, (sbyte)1, sbyte.MaxValue });
        CheckDateMethod("AddDaysByte", new object?[] { (byte)0, (byte)1, byte.MaxValue });
        CheckDateMethod("AddDaysShort", new object?[] { short.MinValue, (short)-1, (short)0, (short)1, short.MaxValue });
        CheckDateMethod("AddDaysUShort", new object?[] { (ushort)0, (ushort)1, ushort.MaxValue });
        CheckDateMethod("AddDaysChar", new object?[] { '\0', (char)1, char.MaxValue });

        // Unsigned 32-bit, signed 64-bit, unsigned 64-bit at each method's exact limit +/- 1 and type extremes.
        CheckDateMethod("AddDaysUInt", new object?[] { 0u, 1u, 3_652_057u, 3_652_058u, 3_652_059u, uint.MaxValue });
        CheckDateMethod("AddDaysLong", new object?[] { long.MinValue, -(1L << 53) - 1, -3_652_059L, -3_652_058L, -3_652_057L, -1L, 0L, 1L, 3_652_057L, 3_652_058L, 3_652_059L, (1L << 53) + 1, long.MaxValue });
        CheckDateMethod("AddDaysULong", new object?[] { 0UL, 1UL, 3_652_057UL, 3_652_058UL, 3_652_059UL, (1UL << 53) + 1, ulong.MaxValue });

        CheckDateMethod("AddHoursUInt", new object?[] { 0u, 87_649_414u, 87_649_415u, 87_649_416u, uint.MaxValue });
        CheckDateMethod("AddHoursLong", new object?[] { long.MinValue, -87_649_416L, -87_649_415L, -87_649_414L, 0L, 87_649_414L, 87_649_415L, 87_649_416L, long.MaxValue });
        CheckDateMethod("AddHoursULong", new object?[] { 0UL, 87_649_414UL, 87_649_415UL, 87_649_416UL, ulong.MaxValue });

        CheckDateMethod("AddMinutesUInt", new object?[] { 0u, 1u, uint.MaxValue });
        CheckDateMethod("AddMinutesLong", new object?[] { long.MinValue, -5_258_964_960L, -5_258_964_959L, -5_258_964_958L, 0L, 5_258_964_958L, 5_258_964_959L, 5_258_964_960L, long.MaxValue });
        CheckDateMethod("AddMinutesULong", new object?[] { 0UL, 5_258_964_958UL, 5_258_964_959UL, 5_258_964_960UL, ulong.MaxValue });

        CheckDateMethod("AddSecondsUInt", new object?[] { 0u, 1u, uint.MaxValue });
        CheckDateMethod("AddSecondsLong", new object?[] { long.MinValue, -315_537_897_600L, -315_537_897_599L, -315_537_897_598L, 0L, 315_537_897_598L, 315_537_897_599L, 315_537_897_600L, long.MaxValue });
        CheckDateMethod("AddSecondsULong", new object?[] { 0UL, 315_537_897_598UL, 315_537_897_599UL, 315_537_897_600UL, ulong.MaxValue });

        CheckDateMethod("AddMillisecondsUInt", new object?[] { 0u, 1u, uint.MaxValue });
        CheckDateMethod("AddMillisecondsLong", new object?[] { long.MinValue, -315_537_897_600_000L, -315_537_897_599_999L, -315_537_897_599_998L, 0L, 315_537_897_599_998L, 315_537_897_599_999L, 315_537_897_600_000L, long.MaxValue });
        CheckDateMethod("AddMillisecondsULong", new object?[] { 0UL, 315_537_897_599_998UL, 315_537_897_599_999UL, 315_537_897_600_000UL, ulong.MaxValue });

        CheckDateMethod("AddMicrosecondsUInt", new object?[] { 0u, 1u, uint.MaxValue });
        CheckDateMethod("AddMicrosecondsWidenedInt", new object?[] { int.MinValue, -1, 0, 1, int.MaxValue });
        CheckDateMethod("AddDaysWidenedUIntAsLong", new object?[] { 0u, 3_652_058u, 3_652_059u, uint.MaxValue });

        // Whole and special constants on DateTime.
        foreach (string constant in new[]
        {
            "AddDaysZero", "AddDaysNegativeZero", "AddDaysOne", "AddDaysMinusOne",
            "AddDaysAtLimit", "AddDaysAtNegativeLimit", "AddDaysPastLimit", "AddDaysPastNegativeLimit",
            "AddDaysHugeConstant", "AddDaysHeldConstant", "AddDaysPositiveInfinity", "AddDaysNegativeInfinity",
            "AddMicrosecondsExactMaxDouble", "AddMicrosecondsRoundedMaxDouble", "AddMicrosecondsNegativeExactMaxDouble",
            "AddDaysConstLocal",
        })
        {
            CheckDateNoArg(constant);
        }

        // TimeSpan integer and double overloads at their exact limits +/- 1.
        CheckTimeSpanMethod("FromDaysInt", new object?[] { int.MinValue, -10_675_200, -10_675_199, -10_675_198, -1, 0, 1, 10_675_198, 10_675_199, 10_675_200, int.MaxValue });
        CheckTimeSpanMethod("FromHoursInt", new object?[] { int.MinValue, -256_204_779, -256_204_778, -256_204_777, -1, 0, 1, 256_204_777, 256_204_778, 256_204_779, int.MaxValue });
        CheckTimeSpanMethod("FromMinutesLong", new object?[] { long.MinValue, -15_372_286_729L, -15_372_286_728L, 0L, 15_372_286_728L, 15_372_286_729L, long.MaxValue });
        CheckTimeSpanMethod("FromSecondsLong", new object?[] { long.MinValue, -922_337_203_686L, -922_337_203_685L, 0L, 922_337_203_685L, 922_337_203_686L, long.MaxValue });
        CheckTimeSpanMethod("FromMillisecondsLong", new object?[] { long.MinValue, -922_337_203_685_478L, -922_337_203_685_477L, 0L, 922_337_203_685_477L, 922_337_203_685_478L, long.MaxValue });
        CheckTimeSpanMethod("FromMicrosecondsLong", new object?[] { long.MinValue, -922_337_203_685_477_581L, -922_337_203_685_477_580L, 0L, 922_337_203_685_477_580L, 922_337_203_685_477_581L, long.MaxValue });

        CheckTimeSpanMethod("FromDaysDoubleInt", new object?[] { int.MinValue, -10_675_200, -10_675_199, -10_675_198, -1, 0, 1, 10_675_198, 10_675_199, 10_675_200, int.MaxValue });
        CheckTimeSpanMethod("FromDaysDoubleUInt", new object?[] { 0u, 1u, 10_675_198u, 10_675_199u, 10_675_200u, uint.MaxValue });
        CheckTimeSpanMethod("FromDaysDoubleLong", new object?[] { long.MinValue, -10_675_200L, -10_675_199L, -10_675_198L, 0L, 10_675_198L, 10_675_199L, 10_675_200L, long.MaxValue });
        CheckTimeSpanMethod("FromDaysDoubleULong", new object?[] { 0UL, 10_675_198UL, 10_675_199UL, 10_675_200UL, ulong.MaxValue });

        CheckTimeSpanMethod("FromHoursDoubleInt", new object?[] { int.MinValue, -256_204_779, -256_204_778, -256_204_777, -1, 0, 1, 256_204_777, 256_204_778, 256_204_779, int.MaxValue });
        CheckTimeSpanMethod("FromHoursDoubleUInt", new object?[] { 0u, 256_204_777u, 256_204_778u, 256_204_779u, uint.MaxValue });
        CheckTimeSpanMethod("FromHoursDoubleLong", new object?[] { long.MinValue, -256_204_779L, -256_204_778L, -256_204_777L, 0L, 256_204_777L, 256_204_778L, 256_204_779L, long.MaxValue });
        CheckTimeSpanMethod("FromHoursDoubleULong", new object?[] { 0UL, 256_204_777UL, 256_204_778UL, 256_204_779UL, ulong.MaxValue });

        CheckTimeSpanMethod("FromMinutesDoubleInt", new object?[] { int.MinValue, -1, 0, 1, int.MaxValue });
        CheckTimeSpanMethod("FromMinutesDoubleUInt", new object?[] { 0u, 1u, uint.MaxValue });
        CheckTimeSpanMethod("FromSecondsDoubleInt", new object?[] { int.MinValue, -1, 0, 1, int.MaxValue });
        CheckTimeSpanMethod("FromSecondsDoubleUInt", new object?[] { 0u, 1u, uint.MaxValue });
        CheckTimeSpanMethod("FromMillisecondsDoubleInt", new object?[] { int.MinValue, -1, 0, 1, int.MaxValue });
        CheckTimeSpanMethod("FromMillisecondsDoubleUInt", new object?[] { 0u, 1u, uint.MaxValue });
        CheckTimeSpanMethod("FromMicrosecondsDoubleInt", new object?[] { int.MinValue, -1, 0, 1, int.MaxValue });
        CheckTimeSpanMethod("FromMicrosecondsDoubleUInt", new object?[] { 0u, 1u, uint.MaxValue });

        Assert.True(wrong.Count == 0, $"{wrong.Count} of {checks}: {string.Join("\n", wrong.Take(10))}");
        Assert.True(checks > 5000, $"only {checks} checks");
    }

    [Fact]
    public void A_date_add_model_has_no_opaque_double_and_is_the_same_in_both_builds()
    {
        string optimized = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(true), Samples).Write();
        string plain = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(false), Samples).Write();
        Assert.Equal(optimized, plain);
        Assert.DoesNotContain("Dotnet.Double", optimized, StringComparison.Ordinal);
    }

    [Fact]
    public void Non_whole_double_calls_keep_their_opaque_double_model_in_both_builds()
    {
        string optimized = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(true), OpaqueSamples).Write();
        string plain = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(false), OpaqueSamples).Write();
        Assert.Equal(optimized, plain);
        Assert.Contains("Dotnet.Double", optimized, StringComparison.Ordinal);
        foreach (string method in new[]
        {
            "AddDaysDoubleParameter", "AddDaysFraction", "AddDaysFractionPastLimit",
            "AddDaysPlusHalf", "AddDaysNegatedDouble", "FromDaysDoubleParameter", "FromDaysFraction",
        })
        {
            CodeModels one = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(true), $"{OpaqueSamples}.{method}");
            Assert.Contains("Dotnet.Double", one.Write(), StringComparison.Ordinal);
        }
    }

    [Theory]
    [InlineData("AddDaysNaN")]
    [InlineData("AddDaysHeldNaN")]
    [InlineData("AddHoursNaN")]
    [InlineData("AddMinutesNaN")]
    [InlineData("AddSecondsNaN")]
    [InlineData("AddMillisecondsNaN")]
    [InlineData("AddMicrosecondsNaN")]
    [InlineData("AddDaysConditionalNaN")]
    [InlineData("AddMicrosecondsLong")]
    [InlineData("AddMicrosecondsULong")]
    [InlineData("AddMicrosecondsSignExtendedULong")]
    [InlineData("FromMinutesDoubleLong")]
    [InlineData("FromMinutesDoubleULong")]
    [InlineData("FromSecondsDoubleLong")]
    [InlineData("FromSecondsDoubleULong")]
    [InlineData("FromMillisecondsDoubleLong")]
    [InlineData("FromMillisecondsDoubleULong")]
    [InlineData("FromMicrosecondsDoubleLong")]
    [InlineData("FromMicrosecondsDoubleULong")]
    public void Precision_losing_or_nan_date_add_forms_are_refused_by_name(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            NotModeledException problem = Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, $"{Refused}.{method}"));
            Assert.False(string.IsNullOrWhiteSpace(problem.Construct), method);
        }
    }

    [Theory]
    [InlineData(nameof(ProposedDateAdd.AddDaysRoundTrip))]
    [InlineData(nameof(ProposedDateAdd.AddDaysRoundTripOrThrows))]
    [InlineData(nameof(ProposedDateAdd.AddSecondsRoundTrip))]
    [InlineData(nameof(ProposedDateAdd.AddDaysMatchesTicks))]
    [InlineData(nameof(ProposedDateAdd.AddHoursMatchesTicks))]
    [InlineData(nameof(ProposedDateAdd.AddMinutesMatchesTicks))]
    [InlineData(nameof(ProposedDateAdd.AddSecondsMatchesTicks))]
    [InlineData(nameof(ProposedDateAdd.AddMillisecondsMatchesTicks))]
    [InlineData(nameof(ProposedDateAdd.AddMicrosecondsMatchesTicks))]
    [InlineData(nameof(ProposedDateAdd.TimeSpanFromDaysDoubleMatchesInt))]
    public void There_is_no_example_against_a_right_claim_about_date_add(string name)
    {
        string full = $"{typeof(ProposedDateAdd).FullName}.{name}";
        Assert.DoesNotContain("Dotnet.Double", CompiledCodeTests.ModelsOf(typeof(ProposedDateAdd).Assembly.Location, full).Write(), StringComparison.Ordinal);
        (int exit, string text) = ProposeTests.Propose(full);
        Assert.True(exit == CheckExport.ExitAccepted, text);
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(ProposedDateAdd.WrongAddSecondsRoundTripForgetsMinValue))]
    [InlineData(nameof(ProposedDateAdd.WrongAddDaysRoundTripOffByOne))]
    [InlineData(nameof(ProposedDateAdd.WrongAddDaysOmitsCalendarGuard))]
    [InlineData(nameof(ProposedDateAdd.WrongAddDaysDropsKind))]
    [InlineData(nameof(ProposedDateAdd.WrongTimeSpanFromDaysDoubleExceptionType))]
    public void A_wrong_claim_about_date_add_gets_an_example(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedDateAdd).FullName}.{name}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: ProposedDateAdd.{name}(", text, StringComparison.Ordinal);
    }
}
