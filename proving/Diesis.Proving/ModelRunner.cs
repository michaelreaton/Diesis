// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis.Proving;

/// <summary>
/// Follows the steps of a model with real values, as the kernel does with the Lean text of it, and never runs the code that the model is of. It is the only way for a model with
/// <c>double</c> or <c>decimal</c>, since the kernel knows nothing about a calculation with them: here .NET does it. Every other model can be followed too, and so the runner itself
/// is tested. What it finds is an example to look at. No proof rests on it.
/// </summary>
internal sealed class ModelRunner(CodeModels models)
{
    private readonly Dictionary<CilMethod, MethodModel> _models = models.Methods.ToDictionary(static m => m.Model.Method, static m => m.Model);

    /// <summary>A model ends with an exception of this name.</summary>
    private sealed class Thrown(string name) : Exception(name);

    /// <summary>A model did not end within the steps that it was given.</summary>
    private sealed class OutOfSteps : Exception;

    private long _left = long.MaxValue;

    /// <summary>How many elements of arrays may still be written, and how many one array may have.</summary>
    private long _elements = long.MaxValue, _longest = long.MaxValue;

    /// <summary>Whether there is a limit at all. Without one nothing is counted, and no model ends for its size.</summary>
    private bool CountsElements => _longest != long.MaxValue || _elements != long.MaxValue;

    private int _depth;

    /// <summary>For models with one memory: what was there before the run.</summary>
    public IRunWorld? World { get; init; }

    /// <summary>Is told each call that the model itself makes, and not those that these make, with what they are given.</summary>
    public Action<CilMethod, object[]>? Called { get; set; }

    /// <summary>Gets each place of a model that the run comes to. It shows which ways nobody has compared yet.</summary>
    public HashSet<StepPlace>? Reached { get; init; }

    /// <summary>Follows a model for at most so many steps. A single step can make an array of any length, so whoever cannot know the lengths also says how many elements may be written in all, and how many one array may have.</summary>
    public ModelEnd Follow(MethodModel model, object[] given, long steps, long elements = long.MaxValue, long longest = long.MaxValue)
    {
        (_left, _elements, _longest) = (steps, elements, longest);
        _depth = 0;
        try
        {
            return new ModelEnd(Run(model, given), null, true);
        }
        catch (Thrown thrown)
        {
            return new ModelEnd(null, thrown.Message, true);
        }
        catch (OutOfSteps)
        {
            return new ModelEnd(null, null, false);
        }
        catch (NotSupportedException problem) when (World is not null)
        {
            // An array that is too long, or a text of which nobody knows what it says.
            return new ModelEnd(null, null, false) { Why = problem.Message };
        }
        finally
        {
            _left = _elements = _longest = long.MaxValue;
        }
    }

    /// <summary>Follows a condition or another value without steps of its own.</summary>
    public static object Value(ModelValue value, IEnumerable<KeyValuePair<ModelValue, object>> known) => new Values(new(known)).Of(value);

    /// <summary>Whether a model ends as its method did.</summary>
    /// <param name="model">The model.</param>
    /// <param name="given">What it is given.</param>
    /// <param name="result">What the method returned.</param>
    /// <param name="exception">Or the type of the exception that it threw.</param>
    /// <param name="ends">How the model ends.</param>
    public bool Agrees(MethodModel model, IReadOnlyList<ModelValue> given, ModelValue? result, string? exception, out string ends)
    {
        var constants = new Values([]);
        object? got;
        try
        {
            got = Run(model, [.. given.Select(constants.Of)]);
        }
        catch (Thrown thrown)
        {
            ends = "throws " + thrown.Message;
            return thrown.Message == exception;
        }
        catch (OutOfSteps)
        {
            ends = "does not end";
            return false;
        }
        ends = Text(got);
        object? there = result is null ? null : constants.Of(result);
        return exception is null && (ends == Text(there) || (!SeesEachWrite(model.Method) && AreSameByKeys(got, there, model.Result)));

        // Behind the interface somebody may note every write.
        static bool SeesEachWrite(CilMethod method) => method.Parameters.Any(static p => p.Type is { Kind: CilTypeKind.Generic, Element.Text: "System.Collections.Generic.IDictionary`2" });
    }

    /// <summary>
    /// A dictionary is the pairs that were written to it, in their order, and the last one with a key counts. .NET has each key once. A list of pairs can look the same, and is compared in this way only when no key is in it twice.
    /// </summary>
    public static bool AreSameByKeys(object? model, object? real, ModelType type)
    {
        if (model is null || real is null) return false;
        string there = Text(real);
        return Text(ByKeys(real, type, isInOrder: true)) == there && Text(ByKeys(model, type, isInOrder: false)) == Text(ByKeys(real, type, isInOrder: false));
    }

    private static object ByKeys(object value, ModelType type, bool isInOrder)
    {
        if (type.IsOptional) return value is Perhaps { Content: { } content } ? new Perhaps(ByKeys(content, type.Element!, isInOrder)) : value;
        if (value is not object[] all) return value;
        if (type.Kind != ModelTypeKind.Array) return type.HasParts && type.Parts.Count == all.Length ? all.Select((v, i) => ByKeys(v, type.Parts[i].Type, isInOrder)).ToArray() : value;
        object[] elements = [.. all.Select(v => ByKeys(v, type.Element!, isInOrder))];
        if (type.Element is not { Kind: ModelTypeKind.Tuple, Parts.Count: 2 }) return elements;
        object[] last = [.. elements.Where((v, i) => !elements.Skip(i + 1).Any(o => Text(((object[])o)[0]) == Text(((object[])v)[0])))];
        return isInOrder ? last : [.. last.OrderBy(static v => Text(v), StringComparer.Ordinal)];
    }

    private object? Run(MethodModel model, object[] given) => Run(model.Root, new(model.Parameters.Zip(given).ToDictionary(static p => p.First, static p => p.Second), this)) is Left left
        ? left.Result : throw new InvalidOperationException("The round of a loop ended outside of it.");

    private sealed record Left(object? Result);

    private sealed record Next(LoopStep Loop, object[] State);

    /// <summary>What a method or a round of a loop ends with: <see cref="Left"/> or <see cref="Next"/>.</summary>
    private object Run(StepPlace place, Values values)
    {
        while (true)
        {
            if (--_left < 0) throw new OutOfSteps();
            Reached?.Add(place);
            switch (place.Step)
            {
                case ReturnStep end:
                    return new Left(end.Result is null ? null : values.Of(end.Result));
                case ThrowStep fail:
                    throw new Thrown(fail.Exception);
                case StopStep:
                    throw new OutOfSteps();
                case NextStep next:
                    return new Next(next.Loop, [.. next.Arguments.Select(values.Of)]);
                case ChoiceStep choice:
                    place = (bool)values.Of(choice.Condition) ? choice.First : choice.Second;
                    break;
                case CallStep call:
                {
                    object[] given = [.. call.Arguments.Select(values.Of)];
                    // A method that calls itself without end.
                    if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) throw new OutOfSteps();
                    if (_depth == 0 && call.Method is { } called) Called?.Invoke(called, given);
                    _depth++;
                    object? result = call.Function is { } function ? CalculateOrThrow(function.Name, values.Counted(function.Name, given)) : Run(_models[call.Method!], given);
                    _depth--;
                    if (result is not null) values.Set(call.Result, result);
                    place = call.Rest;
                    break;
                }
                case MemoryCallStep call:
                {
                    object[] given = [.. call.Arguments.Select(values.Of)];
                    if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) throw new OutOfSteps();
                    RunEnd end = call.Unknown is null ? (RunEnd)Run(CodeModels.InMemoryOf(call.Method), given)! : (World ?? throw new NotSupportedException($"Nobody knows what {call.Unknown} does.")).Unknown(call, (RunMemory)given[0], given[1..], call.Written?.Select(o => (ulong)(UInt128)values.Of(o)).ToArray());
                    if (end.Memory is not { } memory) return new Left(end);
                    if (call.KeepsAll && !memory.HasKeptAll((RunMemory)given[0])) throw new InvalidOperationException($"{call.Method.Display} has changed an object, and should only calculate.");
                    foreach (UntouchedCells kept in call.Untouched)
                        if (!memory.HasKept((RunMemory)given[0], (ulong)(UInt128)values.Of(kept.Object), kept.First, kept.Count)) throw new InvalidOperationException($"{call.Method.Display} has changed an object that nobody has given to it.");
                    values.Set(end.IsThrown ? call.Exception : call.Result, end.Result ?? Array.Empty<object>());
                    values.Set(end.IsThrown ? call.MemoryOfFailed : call.Memory, memory);
                    place = end.IsThrown ? call.Failed : call.Next;
                    break;
                }
                case JoinStep join:
                    place = join.Rest;
                    break;
                case GoStep go:
                {
                    object[] given = [.. go.Arguments.Select(values.Of)];
                    for (int i = 0; i < given.Length; i++) values.Set(go.Join.Parameters[i], given[i]);
                    place = go.Join.Joined;
                    break;
                }
                case LoopStep loop:
                {
                    (ModelValue, object)[] kept = [.. loop.Kept.Select(v => (v.Variable, values.Of(v.Value)))];
                    object[] state = [.. loop.State.Select(v => values.Of(v.Value))];
                    while (true)
                    {
                        var inside = new Values(kept.ToDictionary(), this);
                        for (int i = 0; i < state.Length; i++) inside.Set(loop.State[i].Variable, state[i]);
                        object end = Run(loop.Round, inside);
                        if (end is not Next next || next.Loop != loop) return end;
                        state = next.State;
                    }
                }
                default:
                    throw new InvalidOperationException($"No way to follow {place.Step.GetType().Name}.");
            }
        }
    }

    /// <summary>What a value without variables is.</summary>
    public static object OfConstant(ModelValue value) => new Values([]).Of(value);

    /// <summary>What a calculation gives, or null when it ends with an exception.</summary>
    public static object? ResultOf(RealFunction function, object[] arguments)
    {
        try
        {
            return CalculateOrThrow(function.Name, arguments);
        }
        catch (Thrown)
        {
            return null;
        }
    }

    private static object CalculateOrThrow(string function, object[] a)
    {
        try
        {
            return Calculate(function, a);
        }
        catch (Exception thrown) when (thrown is ArithmeticException or ArgumentException)
        {
            throw new Thrown(thrown.GetType().FullName!);
        }
    }

    public static object[] UnitsOf(string text) => [.. text.Select(static c => (object)(UInt128)c)];

    private static object[] OfBytes(byte[] bytes) => [.. bytes.Select(static b => (object)(UInt128)b)];

    private static byte[] InBytes(object bytes) => [.. ((object[])bytes).Select(static b => (byte)(UInt128)b)];

    private static string TextOf(object units) => new([.. ((object[])units).Select(static c => (char)(UInt128)c)]);

    private static string InCase(bool isLarge, string text) => isLarge ? text.ToUpperInvariant() : text.ToLowerInvariant();

    private static object[] Spaces(int count) => [.. Enumerable.Repeat((object)(UInt128)' ', Math.Max(count, 0))];

    private static object Calculate(string function, object[] a) => a is [RunMemory memory, ..] ? memory.Calculate(function["Dotnet.Memory.".Length..], a[1..]) : function switch
    {
        "Dotnet.Double.add" => (double)a[0] + (double)a[1],
        "Dotnet.Double.sub" => (double)a[0] - (double)a[1],
        "Dotnet.Double.mul" => (double)a[0] * (double)a[1],
        "Dotnet.Double.div" => (double)a[0] / (double)a[1],
        "Dotnet.Double.rem" => (double)a[0] % (double)a[1],
        "Dotnet.Double.max" => Math.Max((double)a[0], (double)a[1]),
        "Dotnet.Double.min" => Math.Min((double)a[0], (double)a[1]),
        "Dotnet.Double.neg" => -(double)a[0],
        "Dotnet.Double.abs" => Math.Abs((double)a[0]),
        "Dotnet.Double.sqrt" => Math.Sqrt((double)a[0]),
        "Dotnet.Double.floor" => Math.Floor((double)a[0]),
        "Dotnet.Double.ceiling" => Math.Ceiling((double)a[0]),
        "Dotnet.Double.truncate" => Math.Truncate((double)a[0]),
        "Dotnet.Double.round" => Math.Round((double)a[0]),
        "Dotnet.Double.eq" => (double)a[0] == (double)a[1],
        "Dotnet.Double.lt" => (double)a[0] < (double)a[1],
        "Dotnet.Double.unordered" => double.IsNaN((double)a[0]) || double.IsNaN((double)a[1]),
        "Dotnet.Double.isFinite" => double.IsFinite((double)a[0]),
        "Dotnet.Double.exp" => Math.Exp((double)a[0]),
        "Dotnet.Double.log" => Math.Log((double)a[0]),
        "Dotnet.Double.log10" => Math.Log10((double)a[0]),
        "Dotnet.Double.pow" => Math.Pow((double)a[0], (double)a[1]),
        "Dotnet.Double.sin" => Math.Sin((double)a[0]),
        "Dotnet.Double.cos" => Math.Cos((double)a[0]),
        "Dotnet.Double.tan" => Math.Tan((double)a[0]),
        "Dotnet.Double.asin" => Math.Asin((double)a[0]),
        "Dotnet.Double.acos" => Math.Acos((double)a[0]),
        "Dotnet.Double.atan" => Math.Atan((double)a[0]),
        "Dotnet.Double.sinh" => Math.Sinh((double)a[0]),
        "Dotnet.Double.cosh" => Math.Cosh((double)a[0]),
        "Dotnet.Double.tanh" => Math.Tanh((double)a[0]),
        "Dotnet.Double.cbrt" => Math.Cbrt((double)a[0]),
        "Dotnet.Double.log2" => Math.Log2((double)a[0]),
        "Dotnet.Double.atan2" => Math.Atan2((double)a[0], (double)a[1]),
        "Dotnet.Double.fma" => Math.FusedMultiplyAdd((double)a[0], (double)a[1], (double)a[2]),
        "Dotnet.Double.sort" => Sorted<double>((object[])a[0]),
        "Dotnet.Double.roundTo" => Math.Round((double)a[0], (int)(uint)Low(a[1])),
        "Dotnet.Double.ofInt64" => (double)(long)Low(a[0]),
        "Dotnet.Double.ofUInt64" => (double)Low(a[0]),
        "Dotnet.Double.toInt32" => (UInt128)(ulong)(uint)(int)(double)a[0],
        "Dotnet.Double.toInt64" => (UInt128)(ulong)(long)(double)a[0],
        "Dotnet.Double.ofBits" => BitConverter.UInt64BitsToDouble(Low(a[0])),
        "Dotnet.Double.ofSingle" => (double)(float)a[0],
        "Dotnet.Single.add" => (float)a[0] + (float)a[1],
        "Dotnet.Single.sub" => (float)a[0] - (float)a[1],
        "Dotnet.Single.mul" => (float)a[0] * (float)a[1],
        "Dotnet.Single.div" => (float)a[0] / (float)a[1],
        "Dotnet.Single.rem" => (float)a[0] % (float)a[1],
        "Dotnet.Single.max" => MathF.Max((float)a[0], (float)a[1]),
        "Dotnet.Single.min" => MathF.Min((float)a[0], (float)a[1]),
        "Dotnet.Single.neg" => -(float)a[0],
        "Dotnet.Single.abs" => MathF.Abs((float)a[0]),
        "Dotnet.Single.sqrt" => MathF.Sqrt((float)a[0]),
        "Dotnet.Single.floor" => MathF.Floor((float)a[0]),
        "Dotnet.Single.ceiling" => MathF.Ceiling((float)a[0]),
        "Dotnet.Single.truncate" => MathF.Truncate((float)a[0]),
        "Dotnet.Single.round" => MathF.Round((float)a[0]),
        "Dotnet.Single.eq" => (float)a[0] == (float)a[1],
        "Dotnet.Single.lt" => (float)a[0] < (float)a[1],
        "Dotnet.Single.unordered" => float.IsNaN((float)a[0]) || float.IsNaN((float)a[1]),
        "Dotnet.Single.isFinite" => float.IsFinite((float)a[0]),
        "Dotnet.Single.exp" => MathF.Exp((float)a[0]),
        "Dotnet.Single.log" => MathF.Log((float)a[0]),
        "Dotnet.Single.log10" => MathF.Log10((float)a[0]),
        "Dotnet.Single.pow" => MathF.Pow((float)a[0], (float)a[1]),
        "Dotnet.Single.sin" => MathF.Sin((float)a[0]),
        "Dotnet.Single.cos" => MathF.Cos((float)a[0]),
        "Dotnet.Single.tan" => MathF.Tan((float)a[0]),
        "Dotnet.Single.asin" => MathF.Asin((float)a[0]),
        "Dotnet.Single.acos" => MathF.Acos((float)a[0]),
        "Dotnet.Single.atan" => MathF.Atan((float)a[0]),
        "Dotnet.Single.sinh" => MathF.Sinh((float)a[0]),
        "Dotnet.Single.cosh" => MathF.Cosh((float)a[0]),
        "Dotnet.Single.tanh" => MathF.Tanh((float)a[0]),
        "Dotnet.Single.cbrt" => MathF.Cbrt((float)a[0]),
        "Dotnet.Single.log2" => MathF.Log2((float)a[0]),
        "Dotnet.Single.atan2" => MathF.Atan2((float)a[0], (float)a[1]),
        "Dotnet.Single.fma" => MathF.FusedMultiplyAdd((float)a[0], (float)a[1], (float)a[2]),
        "Dotnet.Single.sort" => Sorted<float>((object[])a[0]),
        "Dotnet.Single.roundTo" => MathF.Round((float)a[0], (int)(uint)Low(a[1])),
        "Dotnet.Single.ofInt64" => (float)(long)Low(a[0]),
        "Dotnet.Single.ofUInt64" => (float)Low(a[0]),
        "Dotnet.Single.ofDouble" => (float)(double)a[0],
        "Dotnet.Single.ofBits" => BitConverter.UInt32BitsToSingle((uint)Low(a[0])),
        "Dotnet.Single.toInt32" => (UInt128)(ulong)(uint)(int)(float)a[0],
        "Dotnet.Single.toInt64" => (UInt128)(ulong)(long)(float)a[0],
        "Dotnet.Unicode.category" => (UInt128)(uint)CharUnicodeInfo.GetUnicodeCategory((int)(uint)Low(a[0])),
        "Dotnet.Unicode.isWhiteSpace" => char.IsWhiteSpace((char)Low(a[0])),
        "Dotnet.BitOperations.popCount32" => (UInt128)(uint)BitOperations.PopCount((uint)Low(a[0])),
        "Dotnet.BitOperations.popCount64" => (UInt128)(uint)BitOperations.PopCount(Low(a[0])),
        "Dotnet.BitOperations.leadingZeros32" => (UInt128)(uint)BitOperations.LeadingZeroCount((uint)Low(a[0])),
        "Dotnet.BitOperations.leadingZeros64" => (UInt128)(uint)BitOperations.LeadingZeroCount(Low(a[0])),
        "Dotnet.BitOperations.trailingZeros32" => (UInt128)(uint)BitOperations.TrailingZeroCount((uint)Low(a[0])),
        "Dotnet.BitOperations.trailingZeros64" => (UInt128)(uint)BitOperations.TrailingZeroCount(Low(a[0])),
        "Dotnet.BitOperations.crc32C8" => (UInt128)BitOperations.Crc32C((uint)Low(a[0]), (byte)Low(a[1])),
        "Dotnet.BitOperations.crc32C16" => (UInt128)BitOperations.Crc32C((uint)Low(a[0]), (ushort)Low(a[1])),
        "Dotnet.BitOperations.crc32C32" => (UInt128)BitOperations.Crc32C((uint)Low(a[0]), (uint)Low(a[1])),
        "Dotnet.BitOperations.crc32C64" => (UInt128)BitOperations.Crc32C((uint)Low(a[0]), Low(a[1])),
        "Dotnet.decimal" => UnitsOf(Low(a[0]).ToString("D", CultureInfo.InvariantCulture).PadLeft((int)(uint)Low(a[1]), '0')),
        "Dotnet.hexadecimal" => UnitsOf(Low(a[0]).ToString((bool)a[1] ? "X" : "x", CultureInfo.InvariantCulture).PadLeft((int)(uint)Low(a[2]), '0')),
        "Dotnet.binary" => UnitsOf(Low(a[0]).ToString("B", CultureInfo.InvariantCulture).PadLeft((int)(uint)Low(a[1]), '0')),
        "Dotnet.signed" => (long)Low(a[1]) < 0 ? (object[])[.. (object[])a[0], .. UnitsOf((0 - Low(a[1])).ToString("D", CultureInfo.InvariantCulture).PadLeft((int)(uint)Low(a[2]), '0'))]
            : UnitsOf(Low(a[1]).ToString("D", CultureInfo.InvariantCulture).PadLeft((int)(uint)Low(a[2]), '0')),
        "Dotnet.enumUnits" => UnitsOf(EnumNames.Of(EnumNames.Rows(TextOf(a[0]), a[1]), (bool)a[2], Low(a[3])) ?? TextOf(a[4])),
        "Dotnet.encoded" => OfBytes(Encodings.Encoded((uint)Low(a[0]), TextOf(a[1]), TextOf(a[2]))),
        "Dotnet.hasNoCode" => Encodings.HasNoCode((uint)Low(a[0]), TextOf(a[1])),
        "Dotnet.encodedInto" => Encodings.EncodedInto((uint)Low(a[0]), (bool)a[1], TextOf(a[2]), (uint)Low(a[3]), TextOf(a[4])) is var (done, bytes) ? new object[] { (UInt128)(uint)done, OfBytes(bytes) } : throw new InvalidOperationException(),
        "Dotnet.decoded" => UnitsOf(Encodings.Decoded((uint)Low(a[0]), TextOf(a[1]), InBytes(a[2]))),
        "Dotnet.isBroken" => Encodings.IsBroken((uint)Low(a[0]), InBytes(a[1])),
        "Dotnet.decodedInto" => Encodings.DecodedInto((uint)Low(a[0]), (bool)a[1], TextOf(a[2]), (uint)Low(a[3]), InBytes(a[4])) is var (read, text) ? new object[] { (UInt128)(uint)read, UnitsOf(text) } : throw new InvalidOperationException(),
        "Dotnet.dateUnits" => UnitsOf(DateTexts.Date(TextOf(a[0]), Low(a[1]), (long)Low(a[2]))),
        "Dotnet.spanUnits" => UnitsOf(DateTexts.Span((uint)Low(a[0]), (long)Low(a[1]))),
        "Dotnet.spanInFormat" => UnitsOf(DateTexts.SpanInFormat(TextOf(a[0]), (long)Low(a[1]))),
        "Dotnet.hasZero" => TextOf(a[0]).Contains('\0', StringComparison.Ordinal),
        "Dotnet.toBase64" => UnitsOf(Encodings.ToBase64((bool)a[0], (bool)a[1], InBytes(a[2]))),
        "Dotnet.fromBase64" => Encodings.FromBase64((bool)a[0], TextOf(a[1])) is { } read64 ? new object[] { true, OfBytes(read64) } : new object[] { false, OfBytes([]) },
        "Dotnet.toHex" => UnitsOf(Encodings.ToHex((bool)a[0], InBytes(a[1]))),
        "Dotnet.fromHex" => Encodings.FromHex(TextOf(a[0])) is { } read16 ? new object[] { true, OfBytes(read16) } : new object[] { false, OfBytes([]) },
        // No run has so many.
        "Dotnet.areTooMany" or "Dotnet.areTooManyUnits" => false,
        "Dotnet.isAmong" => ((object[])a[0]).Any(v => Low(v) == Low(a[1])),
        "Dotnet.readEnum" => EnumNames.ReadEnum(EnumNames.Rows(TextOf(a[0]), a[1]), (bool)a[2], (int)Low(a[3]), (bool)a[4], TextOf(a[5])) is var (found, n) ? new object[] { (UInt128)(uint)found, (UInt128)n } : throw new InvalidOperationException(),
        "Dotnet.readWhole" => WholeNumbers.Read((bool)a[0], (int)Low(a[1]), (bool)a[2], (uint)Low(a[3]), new WholeNumbers.Signs((bool)a[4], (bool)a[5], TextOf(a[6]), TextOf(a[7])), TextOf(a[8])) is var (status, n, length)
            ? new object[] { (UInt128)(uint)status, (UInt128)n, (UInt128)(uint)length } : throw new InvalidOperationException(),
        "Dotnet.inCase" => UnitsOf(InCase((bool)a[0], TextOf(a[1]))),
        "Dotnet.letterInCase" => (UInt128)InCase((bool)a[0], ((char)Low(a[1])).ToString())[0],
        "Dotnet.compareUnits" => (UInt128)(uint)TextOf(a[0]).AsSpan().SequenceCompareTo(TextOf(a[1])),
        "Dotnet.sameLetters" => TextOf(a[0]).Equals(TextOf(a[1]), StringComparison.OrdinalIgnoreCase),
        "Dotnet.indexOfUnits" => (UInt128)(uint)((bool)a[0] ? TextOf(a[1]).AsSpan().LastIndexOf(TextOf(a[2])) : TextOf(a[1]).AsSpan().IndexOf(TextOf(a[2]))),
        "Dotnet.indexOfLetters" => (UInt128)(uint)((bool)a[0] ? TextOf(a[1]).AsSpan().LastIndexOf(TextOf(a[2]), StringComparison.OrdinalIgnoreCase) : TextOf(a[1]).AsSpan().IndexOf(TextOf(a[2]), StringComparison.OrdinalIgnoreCase)),
        "Dotnet.spaces" => Spaces(Math.Abs((int)(uint)Low(a[1])) - ((object[])a[0]).Length),
        "Dotnet.aligned" when (int)(uint)Low(a[1]) is var width => (object[])[.. Spaces(width - ((object[])a[0]).Length), .. (object[])a[0], .. Spaces(-width - ((object[])a[0]).Length)],
        "Dotnet.Decimal.add" => (decimal)a[0] + (decimal)a[1],
        "Dotnet.Decimal.sub" => (decimal)a[0] - (decimal)a[1],
        "Dotnet.Decimal.mul" => (decimal)a[0] * (decimal)a[1],
        "Dotnet.Decimal.div" => (decimal)a[0] / (decimal)a[1],
        "Dotnet.Decimal.rem" => (decimal)a[0] % (decimal)a[1],
        "Dotnet.Decimal.neg" => -(decimal)a[0],
        "Dotnet.Decimal.abs" => Math.Abs((decimal)a[0]),
        "Dotnet.Decimal.floor" => Math.Floor((decimal)a[0]),
        "Dotnet.Decimal.ceiling" => Math.Ceiling((decimal)a[0]),
        "Dotnet.Decimal.truncate" => Math.Truncate((decimal)a[0]),
        "Dotnet.Decimal.round" => Math.Round((decimal)a[0]),
        "Dotnet.Decimal.roundTo" => Math.Round((decimal)a[0], (int)(uint)Low(a[1])),
        "Dotnet.Decimal.roundWith" => Math.Round((decimal)a[0], (int)(uint)Low(a[1]), (MidpointRounding)(int)(uint)Low(a[2])),
        "Dotnet.Decimal.eq" => (decimal)a[0] == (decimal)a[1],
        "Dotnet.Decimal.lt" => (decimal)a[0] < (decimal)a[1],
        "Dotnet.Decimal.ofInt64" => new decimal((long)Low(a[0])),
        "Dotnet.Decimal.ofUInt64" => new decimal(Low(a[0])),
        "Dotnet.Decimal.toInt32" => (UInt128)(ulong)(uint)(int)(decimal)a[0],
        "Dotnet.Decimal.toInt64" => (UInt128)(ulong)(long)(decimal)a[0],
        "Dotnet.BigInteger.add" => (BigInteger)a[0] + (BigInteger)a[1],
        "Dotnet.BigInteger.sub" => (BigInteger)a[0] - (BigInteger)a[1],
        "Dotnet.BigInteger.mul" => (BigInteger)a[0] * (BigInteger)a[1],
        "Dotnet.BigInteger.div" => (BigInteger)a[0] / (BigInteger)a[1],
        "Dotnet.BigInteger.rem" => (BigInteger)a[0] % (BigInteger)a[1],
        "Dotnet.BigInteger.eq" => (BigInteger)a[0] == (BigInteger)a[1],
        "Dotnet.BigInteger.lt" => (BigInteger)a[0] < (BigInteger)a[1],
        "Dotnet.BigInteger.neg" => -(BigInteger)a[0],
        "Dotnet.BigInteger.abs" => BigInteger.Abs((BigInteger)a[0]),
        "Dotnet.BigInteger.isEven" => ((BigInteger)a[0]).IsEven,
        "Dotnet.BigInteger.getBitLength" => (UInt128)(ulong)((BigInteger)a[0]).GetBitLength(),
        "Dotnet.BigInteger.getByteCount" => (UInt128)(uint)((BigInteger)a[0]).GetByteCount(),
        "Dotnet.BigInteger.getUnsignedByteCount" => (UInt128)(uint)((BigInteger)a[0]).GetByteCount(isUnsigned: true),
        "Dotnet.BigInteger.and" => (BigInteger)a[0] & (BigInteger)a[1],
        "Dotnet.BigInteger.or" => (BigInteger)a[0] | (BigInteger)a[1],
        "Dotnet.BigInteger.xor" => (BigInteger)a[0] ^ (BigInteger)a[1],
        "Dotnet.BigInteger.not" => ~(BigInteger)a[0],
        "Dotnet.BigInteger.modPow" => BigInteger.ModPow((BigInteger)a[0], (BigInteger)a[1], (BigInteger)a[2]),
        "Dotnet.BigInteger.shl" => (BigInteger)a[0] << (int)(uint)Low(a[1]),
        "Dotnet.BigInteger.shr" => (BigInteger)a[0] >> (int)(uint)Low(a[1]),
        "Dotnet.BigInteger.pow" => BigInteger.Pow((BigInteger)a[0], (int)(uint)Low(a[1])),
        "Dotnet.BigInteger.sign" => (UInt128)(uint)((BigInteger)a[0]).Sign,
        "Dotnet.BigInteger.gcd" => BigInteger.GreatestCommonDivisor((BigInteger)a[0], (BigInteger)a[1]),
        "Dotnet.BigInteger.trailingZeroCount" => BigInteger.TrailingZeroCount((BigInteger)a[0]),
        "Dotnet.BigInteger.ofBytes" => new BigInteger([.. ((object[])a[0]).Select(static b => (byte)(UInt128)b)], isUnsigned: (bool)a[1], isBigEndian: (bool)a[2]),
        "Dotnet.BigInteger.toBytes" => BytesOf(((BigInteger)a[0]).ToByteArray(isBigEndian: (bool)a[1])),
        "Dotnet.BigInteger.toUnsignedBytes" => BytesOf(((BigInteger)a[0]).ToByteArray(isUnsigned: true, isBigEndian: (bool)a[1])),
        "Dotnet.BigInteger.ofInt64" => (BigInteger)(long)Low(a[0]),
        "Dotnet.BigInteger.ofUInt64" => (BigInteger)Low(a[0]),
        "Dotnet.BigInteger.ofInt128" => (BigInteger)(Int128)(UInt128)a[0],
        "Dotnet.BigInteger.ofUInt128" => (BigInteger)(UInt128)a[0],
        "Dotnet.BigInteger.toInt8" => (UInt128)(byte)(sbyte)(BigInteger)a[0],
        "Dotnet.BigInteger.toUInt8" => (UInt128)(byte)(BigInteger)a[0],
        "Dotnet.BigInteger.toInt16" => (UInt128)(ushort)(short)(BigInteger)a[0],
        "Dotnet.BigInteger.toUInt16" => (UInt128)(ushort)(BigInteger)a[0],
        "Dotnet.BigInteger.toInt32" => (UInt128)(uint)(int)(BigInteger)a[0],
        "Dotnet.BigInteger.toUInt32" => (UInt128)(uint)(BigInteger)a[0],
        "Dotnet.BigInteger.toInt64" => (UInt128)(ulong)(long)(BigInteger)a[0],
        "Dotnet.BigInteger.toUInt64" => (UInt128)(ulong)(BigInteger)a[0],
        "Dotnet.BigInteger.toInt128" => (UInt128)(Int128)(BigInteger)a[0],
        "Dotnet.BigInteger.toUInt128" => (UInt128)(BigInteger)a[0],
        "Dotnet.BitOperations.gather32" => (UInt128)(uint)Gather((uint)Low(a[0]), (uint)Low(a[1])),
        "Dotnet.BitOperations.gather64" => (UInt128)Gather(Low(a[0]), Low(a[1])),
        "Dotnet.BitOperations.scatter32" => (UInt128)(uint)Scatter((uint)Low(a[0]), (uint)Low(a[1])),
        "Dotnet.BitOperations.scatter64" => (UInt128)Scatter(Low(a[0]), Low(a[1])),
        "Dotnet.Processor.pageSize" => (UInt128)(uint)Environment.SystemPageSize,
        "Dotnet.oldestGeneration" => (UInt128)(uint)GC.MaxGeneration,
        _ when function.StartsWith(OfVectors, StringComparison.Ordinal) => (UInt128)WithLanes(function[OfVectors.Length..].TrimEnd('1', '2', '3', '6', '8'), int.Parse(function.AsSpan(function.AsSpan().IndexOfAny('1', '3', '8')), NumberStyles.None, CultureInfo.InvariantCulture), Low(a[0]), a.Length > 1 ? Low(a[1]) : 0, a.Length > 2 ? Low(a[2]) : 0),
        _ when function.StartsWith(ProcessorInstructions.Names, StringComparison.Ordinal) => ProcessorInstructions.Run(function[ProcessorInstructions.Names.Length..], [.. a.Select(static n => (UInt128)n)]),
        "Dotnet.Processor.bmi2X64" => System.Runtime.Intrinsics.X86.Bmi2.X64.IsSupported,
        _ => throw new InvalidOperationException($"No calculation {function}."),
    };

    /// <summary>The bits of a number where a mask has ones, together at the lowest places.</summary>
    private static ulong Gather(ulong value, ulong mask)
    {
        ulong found = 0;
        for (int to = 0; mask != 0; mask &= mask - 1) found |= (value >> BitOperations.TrailingZeroCount(mask) & 1) << to++;
        return found;
    }

    /// <summary>The lowest bits of a number at the places where a mask has ones.</summary>
    private static ulong Scatter(ulong value, ulong mask)
    {
        ulong found = 0;
        for (; mask != 0; mask &= mask - 1, value >>= 1) found |= (value & 1) << BitOperations.TrailingZeroCount(mask);
        return found;
    }

    private const string OfVectors = "Dotnet.Vector.";

    /// <summary>A calculation with each of the numbers in a block of 64 bits.</summary>
    private static ulong WithLanes(string function, int width, ulong a, ulong b, ulong c)
    {
        ulong all = 0, ones = (1UL << width) - 1;
        for (int at = 0, i = 0; at < 64; at += width, i++)
        {
            ulong x = a >> at & ones, y = b >> at & ones;
            int by = (int)b & width - 1;
            long signedX = (long)(x << 64 - width) >> 64 - width, signedY = (long)(y << 64 - width) >> 64 - width;
            if (function == "signs")
            {
                all |= (x >> width - 1) << i;
                continue;
            }
            int number = (int)(c >> at & ones);
            ulong lane = function switch
            {
                "add" => x + y,
                "sub" => x - y,
                "mul" => x * y,
                "eq" => x == y ? ones : 0,
                "ult" => x < y ? ones : 0,
                "slt" => signedX < signedY ? ones : 0,
                "shl" => x << by,
                "ushr" => x >> by,
                "sshr" => (ulong)(signedX >> by),
                "all" => a,
                "pick" => number < 8 ? a >> 8 * number : number < 16 ? b >> 8 * (number - 8) : 0,
                _ => throw new InvalidOperationException($"No calculation {function}."),
            };
            all |= (lane & ones) << at;
        }
        return all;
    }

    private static object[] BytesOf(byte[] bytes) => [.. bytes.Select(static b => (object)(UInt128)b)];

    private static object[] Sorted<T>(object[] numbers)
    {
        T[] sorted = [.. numbers.Cast<T>()];
        Array.Sort(sorted);
        return [.. sorted.Cast<object>()];
    }

    /// <summary>A number of at most 64 bits.</summary>
    private static ulong Low(object number) => (ulong)(UInt128)number;

    /// <summary>What a text is that is null. No step has <c>null</c> itself as a value.</summary>
    internal static readonly object NoText = new NullText();

    private sealed class NullText
    {
        public override string ToString() => "null";
    }

    /// <summary>What a value is that may be null: null itself, or an array or object.</summary>
    /// <param name="Content">The array or object, and nothing for null.</param>
    internal sealed record Perhaps(object? Content);

    /// <summary>A value as text. Two values that differ have different texts: these are compared.</summary>
    internal static string Text(object? value) => value switch
    {
        Perhaps perhaps => perhaps.Content is { } content ? $"some {Text(content)}" : "null",
        null => "nothing",
        string text => $"\"{text.Replace("\\", "\\\\", StringComparison.Ordinal).Replace("\"", "\\\"", StringComparison.Ordinal)}\"",
        object[] parts => "(" + string.Join(", ", parts.Select(Text)) + ")",
        double real => double.IsNaN(real) ? "NaN" : $"double {BitConverter.DoubleToUInt64Bits(real):x}",
        float real => float.IsNaN(real) ? "NaN" : $"float {BitConverter.SingleToUInt32Bits(real):x}",
        decimal real => "decimal " + string.Join(" ", decimal.GetBits(real)),
        _ => value.ToString()!,
    };

    /// <summary>
    /// The values of one run of a method, or of one round of a loop. A number is a <see cref="UInt128"/> with the bits above its own zero, and what has parts or elements is an array.
    /// </summary>
    private sealed class Values(Dictionary<ModelValue, object> known, ModelRunner? runner = null)
    {
        public void Set(ModelValue variable, object value) => known[variable] = value;

        public object Of(ModelValue value)
        {
            if (known.TryGetValue(value, out object? got)) return got;
            got = value.Operation switch
            {
                // Only the one that is asked for, since the other may be about an element that is not there.
                ModelOperation.Select => Of(value.Arguments[(bool)Of(value.Arguments[0]) ? 1 : 2]),
                // What stands behind the first one may divide by what it has found to be zero.
                ModelOperation.BoolAnd => (bool)Of(value.Arguments[0]) && (bool)Of(value.Arguments[1]),
                ModelOperation.BoolOr => (bool)Of(value.Arguments[0]) || (bool)Of(value.Arguments[1]),
                ModelOperation.Real when value.Type == ModelType.BigInteger => ModelValues.BigOf(value),
                ModelOperation.Real => value.Type == ModelType.Double ? BitConverter.UInt64BitsToDouble((ulong)value.Arguments[0].Literal) : value.Type == ModelType.Single ? BitConverter.UInt32BitsToSingle((uint)value.Arguments[0].Literal) : DecimalOf((ulong)value.Arguments[0].Literal, (ulong)value.Arguments[1].Literal),
                ModelOperation.Constant => Of(value.Content!),
                ModelOperation.Calculate when runner?.World is { } world && Told(world, RealFunction.All[(int)value.Literal].Name, value) is { } told => told,
                ModelOperation.CellNumber => (UInt128)(ulong)value.Literal,
                ModelOperation.Cells => value.Name!,
                ModelOperation.Names => value.Name!.Split('\n', StringSplitOptions.RemoveEmptyEntries),
                ModelOperation.EndValue => new RunEnd(value.Arguments.Count == 1 ? null : Of(value.Arguments[0]), false, (RunMemory)Of(value.Arguments[^1])),
                ModelOperation.EndThrows => new RunEnd(Of(value.Arguments[0]), true, (RunMemory)Of(value.Arguments[1])),
                ModelOperation.EndLost => new RunEnd(null, false, null),
                ModelOperation.Calculate => Calculate(RealFunction.All[(int)value.Literal].Name, Counted(RealFunction.All[(int)value.Literal].Name, [.. value.Arguments.Select(Of)])),
                _ => Calculated(value, Counted(value, [.. value.Arguments.Select(Of)])),
            };
            known.Add(value, got);
            return got;
        }

        /// <summary>A whole number of any size counts like an array of parts with 64 bits, and a multiplication like the additions that it is made of: a single step can make a number that fills the memory.</summary>
        public object[] Counted(string function, object[] a)
        {
            if (runner is null || !runner.CountsElements || !Array.Exists(a, static one => one is BigInteger)) return a;
            double first = Parts(0), second = Parts(1), parts = function switch
            {
                // With an exponent below zero it ends with an exception, and makes no number.
                "Dotnet.BigInteger.pow" => Product(first * Math.Max(0, (int)(uint)Low(a[1])) / 2, first * Math.Max(0, (int)(uint)Low(a[1])) / 2),
                "Dotnet.BigInteger.modPow" => second * 64 * Product(Parts(2), Parts(2)),
                "Dotnet.BigInteger.shl" or "Dotnet.BigInteger.shr" => first + (Math.Abs((double)(int)(uint)Low(a[1])) / 64),
                _ => Product(first, second),
            };
            // These make a number of any length from two small ones.
            bool isLong = (function is "Dotnet.BigInteger.pow" or "Dotnet.BigInteger.shl" or "Dotnet.BigInteger.shr") && parts > runner._longest;
            if (isLong || parts > runner._elements) throw new OutOfSteps();
            runner._elements -= (long)parts;
            return a;

            double Parts(int number) => number < a.Length && a[number] is BigInteger big ? (big.GetBitLength() / 64d) + 1 : 0;

            static double Product(double one, double other) => one + other + (one * other / 16);
        }

        /// <summary>What no calculation gives: where the static fields and the texts of the code are, and what the processor has.</summary>
        private object? Told(IRunWorld world, string name, ModelValue value) => name switch
        {
            "Dotnet.identityHash" => (UInt128)(uint)world.IdentityHash((ulong)(UInt128)Of(value.Arguments[0])),
            "Dotnet.bytesOf" => (UInt128)(uint)world.BytesOf((string)Of(value.Arguments[0])),
            "Dotnet.staticsOf" => (UInt128)world.StaticsOf((string)Of(value.Arguments[0])),
            "Dotnet.onceSet" => (UInt128)world.OnceSet((string)Of(value.Arguments[0]), (ulong)(UInt128)Of(value.Arguments[1])),
            "Dotnet.dataOf" => (UInt128)world.DataOf(value.Arguments[0].Name!),
            "Dotnet.isInCase" => TextOf(Of(value.Arguments[1])) is var text && (world.HasNoCultures || Ascii.IsValid(text)) && InCase((bool)Of(value.Arguments[0]), text) == text,
            "Dotnet.ordinalLetter" => (UInt128)world.OrdinalInCase((bool)Of(value.Arguments[0]), ((char)(UInt128)Of(value.Arguments[1])).ToString())[0],
            "Dotnet.ordinalInCase" => UnitsOf(world.OrdinalInCase((bool)Of(value.Arguments[0]), TextOf(Of(value.Arguments[1])))),
            "Dotnet.unicodeLetter" => (UInt128)world.UnicodeLetter((bool)Of(value.Arguments[0]), (uint)(UInt128)Of(value.Arguments[1])),
            "Dotnet.invariantNumbers" => (UInt128)world.InvariantFormat(isForDates: false),
            "Dotnet.invariantDates" => (UInt128)world.InvariantFormat(isForDates: true),
            "Dotnet.emptyText" => (UInt128)world.Literal(RunMemory.CoreLibrary, ""),
            "Dotnet.literal" => (UInt128)world.Literal(value.Arguments[0].Name!, value.Arguments[1].Name!),
            "Dotnet.Processor.has" => world.HasInstructions(value.Arguments[0].Name!),
            "Dotnet.typeOf" => (UInt128)world.TypeOf((string)Of(value.Arguments[0])),
            "Dotnet.Memory.isBelow" => world.IsBelow((string)Of(value.Arguments[0]), (string)Of(value.Arguments[1])),
            "Dotnet.typeSays" => world.TypeSays((ulong)(UInt128)Of(value.Arguments[0]), value.Arguments[1].Name!, (ulong)(UInt128)Of(value.Arguments[2])),
            "Dotnet.typeGives" => (UInt128)world.TypeGives((ulong)(UInt128)Of(value.Arguments[0]), value.Arguments[1].Name!),
            "Dotnet.typeText" => UnitsOf(world.TypeText((ulong)(UInt128)Of(value.Arguments[0]), value.Arguments[1].Name!) ?? ""),
            _ => null,
        };

        private object[] Counted(ModelValue value, object[] a)
        {
            if (runner is null || !runner.CountsElements) return a;
            ulong elements = value.Operation switch
            {
                ModelOperation.NewArray => Low(a[0]),
                ModelOperation.Fill or ModelOperation.Push or ModelOperation.SetElement or ModelOperation.Reverse or ModelOperation.Sort => (ulong)((object[])a[0]).Length,
                ModelOperation.Append => (ulong)((object[])a[0]).Length + (ulong)((object[])a[1]).Length,
                ModelOperation.Copy => (ulong)((object[])a[2]).Length,
                _ => 0,
            };
            if (elements > (ulong)Math.Min(runner._elements, runner._longest)) throw new OutOfSteps();
            runner._elements -= (long)elements;
            return a;
        }

        private static decimal DecimalOf(ulong low, ulong high) => new([(int)low, (int)(low >> 32), (int)high, (int)(high >> 32)]);

        private static object Calculated(ModelValue value, object[] a)
        {
            ModelType of = value.Arguments.Count > 0 ? value.Arguments[0].Type : value.Type;
            switch (value.Operation)
            {
                case ModelOperation.Literal: return value.Literal;
                case ModelOperation.Text: return value.Name ?? NoText;
                case ModelOperation.JoinedText: return (string)a[0] + (string)a[1];
                case ModelOperation.IsNull: return a[0] == NoText;
                case ModelOperation.Units: return a[0] is string letters ? letters.Select(static c => (object)(UInt128)c).ToArray() : [];
                case ModelOperation.TextOf: return new string([.. ((object[])a[0]).Select(static c => (char)(UInt128)c)]);
                case ModelOperation.None: return new Perhaps(null);
                case ModelOperation.Some: return new Perhaps(a[0]);
                case ModelOperation.IsNone: return ((Perhaps)a[0]).Content is null;
                case ModelOperation.Content: return ((Perhaps)a[0]).Content ?? a[1];
                case ModelOperation.Lookup: return new Perhaps(((object[])a[0]).Cast<object[]>().LastOrDefault(p => p[0].Equals(a[1]))?[1]);
                case ModelOperation.True: return true;
                case ModelOperation.False: return false;
                case ModelOperation.BoolNot: return !(bool)a[0];
                case ModelOperation.Equal: return a[0].Equals(a[1]);
                case ModelOperation.Part: return ((object[])a[0])[(int)value.Literal];
                case ModelOperation.Whole: return a;
                case ModelOperation.Length: return (UInt128)((object[])a[0]).Length;
                case ModelOperation.InRange: return Low(a[0]) < (ulong)((object[])a[1]).Length;
                case ModelOperation.Element: return Low(a[1]) < (ulong)((object[])a[0]).Length ? ((object[])a[0])[Low(a[1])] : a[2];
                case ModelOperation.EmptyArray: return Array.Empty<object>();
                case ModelOperation.Elements: return a;
                case ModelOperation.Push: return (object[])[.. (object[])a[0], a[1]];
                case ModelOperation.Fill: return Enumerable.Repeat(a[1], ((object[])a[0]).Length).ToArray();
                case ModelOperation.Append: return (object[])[.. (object[])a[0], .. (object[])a[1]];
                case ModelOperation.Reverse: return ((object[])a[0]).AsEnumerable().Reverse().ToArray();
                case ModelOperation.Sort: return InOrder((KeyOrder)(int)(value.Literal >> 1), (value.Literal & 1) != 0, (object[])a[0], (object[])a[1], of.Element!);
                case ModelOperation.Copy:
                {
                    // As Dotnet.copy says it, and not as .NET does it.
                    object[] from = (object[])a[0], into = (object[])a[2];
                    int start = (int)Low(a[1]), place = (int)Low(a[3]), count = (int)Low(a[4]);
                    return (object[])[.. into.Take(place), .. from.Skip(start).Take(count), .. into.Skip(place + count)];
                }
                case ModelOperation.NewArray: return Enumerable.Repeat(a[1], (int)Low(a[0])).ToArray();
                case ModelOperation.SetElement:
                {
                    object[] changed = [.. (object[])a[0]];
                    if (Low(a[1]) < (ulong)changed.Length) changed[Low(a[1])] = a[2];
                    return changed;
                }
            }

            if (of.Width <= 64 && value.Type.Width <= 64) return Short(value, (UInt128)a[0], a.Length > 1 ? (UInt128)a[1] : 0, of.Width);
            BigInteger size = BigInteger.One << of.Width;
            BigInteger x = (UInt128)a[0], y = a.Length > 1 ? (UInt128)a[1] : 0;
            BigInteger signedX = Signed(x, of.Width), signedY = a.Length > 1 ? Signed(y, value.Arguments[1].Type.Width) : 0;
            return value.Operation switch
            {
                ModelOperation.Add => Bits(x + y),
                ModelOperation.Subtract => Bits(x - y),
                ModelOperation.Multiply => Bits(x * y),
                // What Lean gives for a division by zero. The model never asks for it: there the method has thrown already.
                ModelOperation.SignedDivide => Bits(signedY.IsZero ? 0 : signedX / signedY),
                ModelOperation.UnsignedDivide => Bits(y.IsZero ? 0 : x / y),
                ModelOperation.SignedRemainder => Bits(signedY.IsZero ? signedX : signedX % signedY),
                ModelOperation.UnsignedRemainder => Bits(y.IsZero ? x : x % y),
                ModelOperation.And => Bits(x & y),
                ModelOperation.Or => Bits(x | y),
                ModelOperation.Xor => Bits(x ^ y),
                ModelOperation.Complement => Bits(-x - 1),
                ModelOperation.Negate => Bits(-x),
                ModelOperation.ShiftLeft => Bits(x << (int)y),
                ModelOperation.SignedShiftRight => Bits(signedX >> (int)y),
                ModelOperation.UnsignedShiftRight => Bits(x >> (int)y),
                ModelOperation.SignExtend => Bits(signedX),
                ModelOperation.ZeroExtend or ModelOperation.Truncate => Bits(x),
                ModelOperation.SignedLess => signedX < signedY,
                ModelOperation.UnsignedLess => x < y,
                ModelOperation.SignedAddOverflows => Leaves(signedX + signedY),
                ModelOperation.SignedSubtractOverflows => Leaves(signedX - signedY),
                ModelOperation.SignedMultiplyOverflows => Leaves(signedX * signedY),
                ModelOperation.SignedDivideOverflows => Leaves(signedY.IsZero ? 0 : signedX / signedY),
                ModelOperation.UnsignedAddOverflows => x + y >= size,
                ModelOperation.UnsignedSubtractOverflows => x < y,
                ModelOperation.UnsignedMultiplyOverflows => x * y >= size,
                _ => throw new InvalidOperationException($"No calculation for {value.Operation}."),
            };

            object Bits(BigInteger number) => (UInt128)(((number % (BigInteger.One << value.Type.Width)) + (BigInteger.One << value.Type.Width)) % (BigInteger.One << value.Type.Width));
            bool Leaves(BigInteger number) => number < -(size / 2) || number >= size / 2;
            static BigInteger Signed(BigInteger number, int width) => number >> (width - 1) == 1 ? number - (BigInteger.One << width) : number;
        }

        /// <summary>As <c>Dotnet.sortBy</c> says it: each element, from the last one on, goes before the first one with a key that is not smaller. Halves find that one.</summary>
        private static object[] InOrder(KeyOrder order, bool isDown, object[] keys, object[] elements, ModelType key)
        {
            if (keys.Length != elements.Length) throw new InvalidOperationException("A model sorts an array with another number of keys.");
            var sorted = new List<int>(keys.Length);
            for (int i = keys.Length - 1; i >= 0; i--)
            {
                int first = 0, last = sorted.Count;
                while (first < last)
                {
                    int middle = (first + last) / 2;
                    (object one, object other) = isDown ? (keys[sorted[middle]], keys[i]) : (keys[i], keys[sorted[middle]]);
                    if (IsBeforeOrEqual(one, other)) last = middle;
                    else first = middle + 1;
                }
                sorted.Insert(first, i);
            }
            return [.. sorted.Select(i => elements[i])];

            bool IsBeforeOrEqual(object one, object other) => order switch
            {
                KeyOrder.Signed => Signed((UInt128)one) <= Signed((UInt128)other),
                KeyOrder.Unsigned => (UInt128)one <= (UInt128)other,
                KeyOrder.Bool => !(bool)one || (bool)other,
                KeyOrder.Double => double.IsNaN((double)one) || (double)one <= (double)other,
                KeyOrder.Single => float.IsNaN((float)one) || (float)one <= (float)other,
                _ => (decimal)one <= (decimal)other,
            };

            Int128 Signed(UInt128 number) => (Int128)(number << (128 - key.Width)) >> (128 - key.Width);
        }

        /// <summary>The same for at most 64 bits, where 128 are enough for every result.</summary>
        private static object Short(ModelValue value, UInt128 x, UInt128 y, int width)
        {
            Int128 signedX = Signed(x, width), signedY = value.Arguments.Count > 1 ? Signed(y, value.Arguments[1].Type.Width) : 0;
            UInt128 all = (UInt128.One << (value.Type.IsBits ? value.Type.Width : 1)) - 1;
            Int128 high = Int128.One << (width - 1);
            return value.Operation switch
            {
                ModelOperation.Add => (x + y) & all,
                ModelOperation.Subtract => (x - y) & all,
                ModelOperation.Multiply => (x * y) & all,
                ModelOperation.SignedDivide => (UInt128)(signedY == 0 ? 0 : signedX / signedY) & all,
                ModelOperation.UnsignedDivide => y == 0 ? 0 : x / y,
                ModelOperation.SignedRemainder => (UInt128)(signedY == 0 ? signedX : signedX % signedY) & all,
                ModelOperation.UnsignedRemainder => y == 0 ? x : x % y,
                ModelOperation.And => x & y,
                ModelOperation.Or => x | y,
                ModelOperation.Xor => x ^ y,
                ModelOperation.Complement => ~x & all,
                ModelOperation.Negate => (UInt128)(-(Int128)x) & all,
                ModelOperation.ShiftLeft => (x << (int)y) & all,
                ModelOperation.SignedShiftRight => (UInt128)(signedX >> (int)y) & all,
                ModelOperation.UnsignedShiftRight => x >> (int)y,
                ModelOperation.SignExtend => (UInt128)signedX & all,
                ModelOperation.ZeroExtend or ModelOperation.Truncate => x & all,
                ModelOperation.SignedLess => signedX < signedY,
                ModelOperation.UnsignedLess => x < y,
                ModelOperation.SignedAddOverflows => Leaves(signedX + signedY),
                ModelOperation.SignedSubtractOverflows => Leaves(signedX - signedY),
                ModelOperation.SignedMultiplyOverflows => Leaves(signedX * signedY),
                ModelOperation.SignedDivideOverflows => Leaves(signedY == 0 ? 0 : signedX / signedY),
                ModelOperation.UnsignedAddOverflows => x + y >> width != 0,
                ModelOperation.UnsignedSubtractOverflows => x < y,
                ModelOperation.UnsignedMultiplyOverflows => x * y >> width != 0,
                _ => throw new InvalidOperationException($"No calculation for {value.Operation}."),
            };

            bool Leaves(Int128 number) => number < -high || number >= high;
            static Int128 Signed(UInt128 number, int width) => (Int128)(number << (128 - width)) >> (128 - width);
        }
    }
}

/// <summary>How a model ended.</summary>
/// <param name="Result">What it gave, if it gave something.</param>
/// <param name="Exception">The full name of the exception's type, if it threw one.</param>
/// <param name="Ended">Whether it ended within the steps that it had.</param>
internal sealed record ModelEnd(object? Result, string? Exception, bool Ended)
{
    /// <summary>What a run cannot know, when it did not end because of that.</summary>
    public string? Why { get; init; }
}
