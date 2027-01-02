// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// What a dictionary has for a key depends on how it compares its keys, and nothing in its type tells. To write a pair, .NET asks the comparer too, and one of a project can fail or change something. A method that makes the dictionary itself knows it: one with a comparer of its own has no model. For one that comes from
/// somebody else, a theorem has to say it.
/// </summary>
internal sealed partial class MethodTranslator
{
    private const string OwnComparer = "a dictionary that may have a comparer of its own";

    /// <summary>The variables of the dictionaries that were made here, or in a method that was called, without a comparer.</summary>
    private readonly HashSet<int> _withUsualKeys = [];

    /// <summary>The parameters that are dictionaries in which the method, or one that it calls, looks for a key or writes one.</summary>
    private readonly SortedSet<int> _asksKeysOf = [];

    /// <summary>Whether it does so in one of which nobody here knows where it comes from.</summary>
    private bool _asksKeysOfOthers;

    /// <summary>Whether it was asked for any key who made the dictionary.</summary>
    private bool _asksForKeys;

    /// <summary>The calls for which this was asked. In any other one nothing is known about the dictionaries.</summary>
    private readonly HashSet<CallStep> _askedForKeys = [];

    /// <summary>Whether the result is a dictionary that was made without a comparer, whichever way the method took. Null as long as it has not come to an end.</summary>
    private bool? _givesUsualKeys;

    /// <summary>Whether the comparer of a dictionary is that of .NET.</summary>
    private bool HasUsualKeys(ModelValue? dictionary) => dictionary?.Place is { Path.IsEmpty: true } made && _withUsualKeys.Contains(made.Variable);

    /// <summary>Notes that the method has a dictionary ask its comparer.</summary>
    private void AskKeysOf(ModelValue? dictionary)
    {
        _asksForKeys = true;
        // Where there is no dictionary, nobody compares its keys.
        if (HasUsualKeys(dictionary) || dictionary == _null) return;
        if (dictionary?.Place is { } place && GivenThrough(place) is { } number && (place.Path.IsEmpty || place.Path.AsSpan().SequenceEqual(PathToContent(number).AsSpan()))) _asksKeysOf.Add(number);
        else _asksKeysOfOthers = true;
    }

    /// <summary>The same for a method that is called.</summary>
    private void AskKeysOf(MethodModel model, ModelValue?[] given)
    {
        foreach (int number in model.AsksKeysOf) AskKeysOf(given[number]);
        _asksForKeys |= model.AsksKeysOfOthers;
        _asksKeysOfOthers |= model.AsksKeysOfOthers;
    }

    private void RequireUsualKeysCanBeSaid(ModelValue?[] inputs)
    {
        // A net for code that is still to be written: today, whatever takes something from the model of another method asks for its keys.
        _asksKeysOfOthers |= (_values.HasLookups && !_asksForKeys) || NeedsUsualKeysIn(_root, _models, call => _askedForKeys.Contains(call) || call.Method!.Equals(_method));
        if ((_asksKeysOfOthers || _asksKeysOf.Count > 0) && inputs.All(static i => i is null)) throw Refuse(OwnComparer);
    }

    /// <summary>Whether a call somewhere below asks for the keys of any dictionary.</summary>
    /// <param name="root">Where to begin.</param>
    /// <param name="models">Gives the model of a method that is called.</param>
    /// <param name="isKnown">Whether nothing is to be asked about a call.</param>
    private static bool NeedsUsualKeysIn(StepPlace root, Func<CilMethod, MethodModel> models, Func<CallStep, bool> isKnown)
        => EveryPlace(root).Any(p => p.Step is CallStep { Method: { } callee } call && !isKnown(call) && models(callee).NeedsUsualKeys);
}
