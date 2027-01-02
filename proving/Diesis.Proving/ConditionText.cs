// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;

namespace Diesis.Proving;

/// <summary>Writes the condition of a test back as C#, so that a person can compare it with the old test. It is only shown: what counts is the statement.</summary>
internal static class ConditionText
{
    /// <summary>Nothing longer than this helps a person.</summary>
    private const int Most = 300;

    /// <summary>The condition as one expression, or null when it has loops or something that has no short form.</summary>
    public static string? Of(MethodModel model)
    {
        return Of(model.Root, []) is { } whole && whole.Length <= Most ? whole : null;
    }

    private static string? Of(StepPlace place, Dictionary<ModelValue, string> known)
    {
        switch (place.Step)
        {
            case CallStep call:
                if (call.Method is not { } method || Call(method, [.. call.Arguments.Select(a => Text(a, known))]) is not { } text) return null;
                known[call.Result] = text;
                return Of(call.Rest, known);
            case ReturnStep { Result: { } result }:
                return Text(result, known);
            // What a test asks, one question after the other.
            case ChoiceStep choice when Ends(choice.Second, false):
                return Join(Text(choice.Condition, known), "&&", Of(choice.First, known), Ends(choice.First, true));
            case ChoiceStep choice when Ends(choice.First, false):
                return Join(Not(choice.Condition, known), "&&", Of(choice.Second, known), Ends(choice.Second, true));
            case ChoiceStep choice when Ends(choice.Second, true):
                return Join(Not(choice.Condition, known), "||", Of(choice.First, known), false);
            case ChoiceStep choice when Ends(choice.First, true):
                return Join(Text(choice.Condition, known), "||", Of(choice.Second, known), false);
            default:
                return null;
        }

        static bool Ends(StepPlace place, bool with) => place.Step is ReturnStep { Result: { } result } && result.Operation == (with ? ModelOperation.True : ModelOperation.False);

        static string? Join(string? first, string sign, string? rest, bool isLast)
            => first is null || rest is null ? null : isLast ? first : sign == "||" && rest.Contains("&&", StringComparison.Ordinal) ? $"{first} || ({rest})" : $"{first} {sign} {rest}";
    }

    /// <param name="method">What is called.</param>
    /// <param name="arguments">What it is given, <c>this</c> first. An empty text for an object that has no name.</param>
    public static string? Call(CilMethod method, string?[] arguments)
    {
        if (arguments.Contains(null)) return null;
        // The object that a constructor makes has no name yet, and is not always among them.
        string[] given = [.. arguments.OfType<string>()];
        if (method.IsConstructor && !(method.Parameters is [{ IsThis: true }, ..] && given.Length == method.Parameters.Count)) given = ["", .. given];
        else if (!method.IsStatic && given is ["", ..]) given[0] = method.TypeName[(method.TypeName.LastIndexOf('.') + 1)..];
        bool byTypes = CallText.ChoiceOf(method) == Choice.ByTypes;
        for (int i = 0; i < given.Length; i++)
        {
            CodeParameter parameter = method.Parameters[i];
            if (parameter.IsThis) continue;
            // Only a variable can be given with `ref`, and nobody here knows whether this is one.
            if (parameter.Way != ParameterWay.Value && (byTypes || parameter.Way != ParameterWay.In)) return null;
            if (byTypes) given[i] = CodeText.WithType(given[i], parameter.IsTested ? "object" : CodeText.TypeOf(parameter.Type));
        }
        return CallText.Of(method, given);
    }

    private static string? Text(ModelValue value, Dictionary<ModelValue, string> known)
    {
        if (known.TryGetValue(value, out string? text)) return text;
        switch (value.Operation)
        {
            case ModelOperation.Variable: return value.Name;
            case ModelOperation.True: return "true";
            case ModelOperation.False: return "false";
            case ModelOperation.Literal: return Number(value);
            case ModelOperation.Text when value.Type == ModelType.Characters: return value.Name is { } letters ? CodeText.Of(letters) : "null";
            case ModelOperation.IsNull: return Text(value.Arguments[0], known) is { } asked ? $"{asked} == null" : null;
            case ModelOperation.IsNone: return Text(value.Arguments[0], known) is { } perhaps ? $"{perhaps} == null" : null;
            case ModelOperation.Content: return Text(value.Arguments[0], known);
            case ModelOperation.Length when value.Arguments[0].Operation == ModelOperation.Units: return Text(value.Arguments[0].Arguments[0], known) is { } measured ? $"{measured}.Length" : null;
            case ModelOperation.Element when value.Arguments[0].Operation == ModelOperation.Units:
                return Text(value.Arguments[0].Arguments[0], known) is { } read && Text(value.Arguments[1], known) is { } at ? $"{read}[{at}]" : null;
            case ModelOperation.SignExtend or ModelOperation.ZeroExtend: return Text(value.Arguments[0], known);
            case ModelOperation.BoolNot: return Not(value.Arguments[0], known);
            case ModelOperation.Equal: return Two(value, "==", known);
            case ModelOperation.SignedLess: return Two(value, "<", known);
            case ModelOperation.BoolAnd: return Two(value, "&&", known);
            case ModelOperation.BoolOr: return Two(value, "||", known, inBrackets: true);
            case ModelOperation.Add: return Two(value, "+", known, inBrackets: true);
            case ModelOperation.Subtract: return Two(value, "-", known, inBrackets: true);
            case ModelOperation.Multiply: return Two(value, "*", known, inBrackets: true);
            case ModelOperation.And: return Two(value, "&", known, inBrackets: true);
            case ModelOperation.Or: return Two(value, "|", known, inBrackets: true);
            case ModelOperation.Xor: return Two(value, "^", known, inBrackets: true);
            case ModelOperation.Part when value.Arguments[0].Type.Record is { } record && Text(value.Arguments[0], known) is { } whole: return $"{whole}.{record.Fields[(int)value.Literal].Name}";
            default: return null;
        }
    }

    /// <summary>The opposite of a condition.</summary>
    private static string? Not(ModelValue value, Dictionary<ModelValue, string> known)
        => value.Operation switch
        {
            ModelOperation.BoolNot => Text(value.Arguments[0], known),
            ModelOperation.Equal => Two(value, "!=", known),
            ModelOperation.IsNone => Text(value.Arguments[0], known) is { } perhaps ? $"{perhaps} != null" : null,
            ModelOperation.IsNull => Text(value.Arguments[0], known) is { } asked ? $"{asked} != null" : null,
            ModelOperation.SignedLess or ModelOperation.UnsignedLess => Two(value, ">=", known),
            ModelOperation.BoolOr => Not(value.Arguments[0], known) is { } a && Not(value.Arguments[1], known) is { } b ? $"{a} && {b}" : null,
            ModelOperation.BoolAnd => Not(value.Arguments[0], known) is { } a && Not(value.Arguments[1], known) is { } b ? $"({a} || {b})" : null,
            _ => Text(value, known) is { } inner ? $"!({inner})" : null,
        };

    /// <summary>The sign of a type is not in the model. A number that would be a large one is taken for a small negative one.</summary>
    private static string Number(ModelValue value)
    {
        UInt128 half = UInt128.One << (value.Type.Width - 1);
        return value.Literal < half ? value.Literal.ToString(CultureInfo.InvariantCulture) : "-" + (half - (value.Literal - half)).ToString(CultureInfo.InvariantCulture);
    }

    private static string? Two(ModelValue value, string sign, Dictionary<ModelValue, string> known, bool inBrackets = false)
        => Text(value.Arguments[0], known) is { } a && Text(value.Arguments[1], known) is { } b ? inBrackets ? $"({a} {sign} {b})" : $"{a} {sign} {b}" : null;
}
