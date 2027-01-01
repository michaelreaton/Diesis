// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Dates and lengths of time as texts. With the invariant culture, and with a format that asks no culture, a model says each character. For any other culture the calendar, the names and the signs are what the system says, and the text is an answer.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    private enum DateKind
    {
        /// <summary><c>DateTime</c></summary>
        Time,

        /// <summary><c>DateTimeOffset</c></summary>
        TimeWithOffset,

        /// <summary><c>DateOnly</c></summary>
        Day,

        /// <summary><c>TimeOnly</c></summary>
        Clock,

        /// <summary><c>TimeSpan</c></summary>
        Length,
    }

    /// <summary>What a format does for a date.</summary>
    /// <param name="Pattern">The characters that the library goes through. Null when .NET throws.</param>
    /// <param name="AsksCulture">Whether a culture says what is written.</param>
    /// <param name="Standard">For a length of time without letters of its own: which of the three ways.</param>
    /// <param name="IsOfUtc">Whether the time of UTC is written, and not that of the clock.</param>
    /// <param name="HasZone">Whether it is asked how far the clock of the machine is from UTC.</param>
    /// <param name="IsFixed">Whether the provider is not even looked at.</param>
    private sealed record DatePlan(string? Pattern, bool AsksCulture = false, uint? Standard = null, bool IsOfUtc = false, bool HasZone = false, bool IsFixed = false);

    private static readonly DatePlan s_noFormat = new(Pattern: null);

    private static DateKind? DateKindOf(CilType type) => type.Kind == CilTypeKind.Named ? type.Text switch
    {
        "System.DateTime" => DateKind.Time,
        "System.DateTimeOffset" => DateKind.TimeWithOffset,
        "System.DateOnly" => DateKind.Day,
        "System.TimeOnly" => DateKind.Clock,
        "System.TimeSpan" => DateKind.Length,
        _ => null,
    } : null;

    /// <summary>Who says how a date is written. Null when it can be a class of the program.</summary>
    private FormatSource DateSourceOf(ModelValue provider, MemoryState state)
    {
        if (provider.IsLiteral && provider.Literal == 0) return FormatSource.Thread;
        if (IsInvariantCulture(provider) || provider == _values.Calculate(RealFunction.Named("Dotnet.invariantDates"))) return FormatSource.Invariant;
        return ExactOf(provider, state)?.Text switch
        {
            ClassOfCultures => FormatSource.Culture,
            ClassOfDateFormats => FormatSource.Dates,
            // It knows nothing of dates, and then the thread is asked.
            ClassOfNumberFormats => FormatSource.Thread,
            _ => FormatSource.Unknown,
        };
    }

    /// <summary>What a format does.</summary>
    /// <returns>Null for one that does more than to write: it asks the clock, or changes the time before.</returns>
    private static DatePlan? PlanOf(DateKind kind, string? format, bool isInvariant)
    {
        format ??= "";
        if (kind == DateKind.Length)
        {
            if (format is "" or "c" or "t" or "T") return new DatePlan("", Standard: 0, IsFixed: true);
            // Between the seconds and their part stands the sign that the culture has for numbers.
            if (format is "g" or "G") return isInvariant ? new DatePlan("", Standard: format == "g" ? 1u : 2u) : null;
            return format.Length == 1 || DateTexts.PartsOf(format, isSpan: true) is null ? s_noFormat : new DatePlan(format);
        }
        bool hasOffset = kind == DateKind.TimeWithOffset;
        if (format == "")
        {
            if (hasOffset) return isInvariant ? new DatePlan("MM/dd/yyyy HH:mm:ss zzz") : new DatePlan(format, AsksCulture: true);
            format = kind switch { DateKind.Day => "d", DateKind.Clock => "t", _ => "G" };
        }
        if (format.Length == 1)
        {
            char letter = format[0];
            switch (kind, letter)
            {
                case (DateKind.Day, 'o' or 'O'): return new DatePlan("yyyy'-'MM'-'dd", IsFixed: true);
                case (DateKind.Day, 'r' or 'R'): return new DatePlan("ddd, dd MMM yyyy", IsFixed: true);
                case (DateKind.Day, not ('d' or 'D' or 'm' or 'M' or 'y' or 'Y')): return s_noFormat;
                case (DateKind.Clock, 'o' or 'O'): return new DatePlan("HH':'mm':'ss.fffffff", IsFixed: true);
                case (DateKind.Clock, 'r' or 'R'): return new DatePlan("HH':'mm':'ss", IsFixed: true);
                case (DateKind.Clock, not ('t' or 'T')): return s_noFormat;
                case (DateKind.Time, 'U'): return null;
            }
            if (DateTexts.Pattern(letter) is not { } pattern) return s_noFormat;
            if (letter is 'o' or 'O' or 'r' or 'R' or 's' or 'u') return new DatePlan(pattern, IsOfUtc: hasOffset && letter is 'r' or 'R' or 'u', HasZone: !hasOffset && letter is 'o' or 'O', IsFixed: true);
            return isInvariant ? new DatePlan(pattern) : new DatePlan(format, AsksCulture: true);
        }
        if ((kind is DateKind.Day or DateKind.Clock && !DateTexts.IsForOnly(format, kind == DateKind.Clock)) || DateTexts.PartsOf(format, isSpan: false) is not { } parts) return s_noFormat;
        if (kind == DateKind.Time && parts.CanBeOfThisMoment) return null;
        return new DatePlan(format, parts.AsksForNames && !isInvariant, HasZone: kind == DateKind.Time && parts.HasZone);
    }

    /// <summary>The characters for a date.</summary>
    /// <param name="kind">What it is.</param>
    /// <param name="leaves">Its fields.</param>
    /// <param name="plan">What the format does.</param>
    /// <param name="provider">Who says how it is written.</param>
    /// <param name="state">What there is.</param>
    /// <param name="at">Where steps are written.</param>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? UnitsOfDate(DateKind kind, ModelValue[] leaves, DatePlan plan, ModelValue provider, MemoryState state, ref StepPlace? at)
    {
        if (plan.Pattern is not { } pattern)
        {
            Fails(_values.True, NoFormat, state, ref at);
            return null;
        }
        if (plan.Standard is { } standard) return _values.Calculate(RealFunction.Named("Dotnet.spanUnits"), _values.Literal(32, standard), leaves[0]);
        if (kind == DateKind.Length) return _values.Calculate(RealFunction.Named("Dotnet.spanInFormat"), UnitsOf(pattern), leaves[0]);
        ModelValue memory = WithoutNewObjects(state.Memory), time = leaves[0], zone = Number(0);
        switch (kind)
        {
            case DateKind.Day:
                time = Times(_values.Resize(time, 64, signed: false), 864_000_000_000);
                break;
            case DateKind.TimeWithOffset:
                // Its field has the time of UTC, and the text the time of its clock.
                zone = Times(_values.Resize(leaves[1], 64, signed: true), 600_000_000);
                if (!plan.IsOfUtc) time = _values.Binary(ModelOperation.Add, time, zone);
                if (!plan.AsksCulture) time = _values.Binary(ModelOperation.Or, time, _values.Literal(64, (UInt128)1 << 63));
                break;
            case DateKind.Time when plan.HasZone:
                zone = Of("localZone", memory, time);
                break;
        }
        if (!plan.AsksCulture) return _values.Calculate(RealFunction.Named("Dotnet.dateUnits"), UnitsOf(pattern), time, zone);
        _conditions.Add(ConditionKind.PlainCulture);
        ModelValue dates = DateSourceOf(provider, state) switch
        {
            FormatSource.Dates => provider,
            FormatSource.Culture => OfCulture("datesOf", ClassOfDateFormats, memory, provider),
            _ => OfCulture("datesOf", ClassOfDateFormats, memory, OfCulture("currentCulture", ClassOfCultures, memory)),
        };
        ModelValue answer = Of("dateInCulture", memory, dates, UnitsOf(pattern), time, kind == DateKind.TimeWithOffset ? zone : _values.Literal(64, (UInt128)1 << 63)), status = _values.Part(answer, 0);
        if (!Fails(_values.Equal(status, _values.Literal(32, 1)), NoFormat, state, ref at)) return null;
        return Fails(_values.Equal(status, _values.Literal(32, 2)), "System.ArgumentOutOfRangeException", state, ref at) ? _values.Part(answer, 1) : null;
    }

    /// <summary><c>ToString</c> of a date, with a format and a provider that the code says.</summary>
    private static Meaning? MeaningOfWrittenDate(CilMethod called, int count)
    {
        string? usual = called.Name switch { "ToShortDateString" => "d", "ToLongDateString" => "D", "ToShortTimeString" => "t", "ToLongTimeString" => "T", "ToString" => "", _ => null };
        if (usual is null || called.IsStatic || count > 2 || DateKindOf(MemoryCode.TypeOf(called)) is not { } kind) return null;
        return (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) =>
        {
            CilType[] parameters = [.. call.Method.Signature.ParameterTypes];
            ModelValue provider = t.Number(0);
            string? format = usual;
            for (int i = 0; i < parameters.Length; i++)
            {
                ModelValue given = call.Given[i + 1].Single;
                if (!parameters[i].Is(PrimitiveTypeCode.String)) provider = given;
                else format = given.IsLiteral && given.Literal == 0 ? "" : KnownTextOf(given);
            }
            FormatSource source = t.DateSourceOf(provider, state);
            if (format is null || PlanOf(kind, format, source == FormatSource.Invariant) is not { } plan || (source == FormatSource.Unknown && !plan.IsFixed))
            {
                t.CallAsItIs(call, state, ref at);
                return;
            }
            ModelValue?[] leaves = t.Read(state, t.PlaceIn(call, 0), t.LayoutOf(MemoryCode.TypeOf(call.Method), call.Instruction), ref at);
            if (at is not null && t.UnitsOfDate(kind, [.. leaves.Select(static l => l!)], plan, provider, state, ref at) is { } units) t.PushNewText(units, state);
        };
    }
}
