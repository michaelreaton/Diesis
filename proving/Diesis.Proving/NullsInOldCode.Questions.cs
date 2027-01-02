// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// The parameters of code without <c>#nullable</c> about which the code asks whether they are null. Somebody gives null there, or the question would not stand in the code, and a model that left the answer out would say nothing of it. A method
/// can ask itself, hand the parameter to one of its assembly that asks, or ask in a lambda.
/// </summary>
internal sealed partial class NullsInOldCode
{
    private readonly Dictionary<MethodDefinitionHandle, QuestionsOfMethod> _questions = [];
    private readonly Dictionary<MethodDefinitionHandle, ulong> _askedBy = [];

    /// <summary>For each type that a person wrote, the methods that the compiler made of lambdas and local functions in it.</summary>
    private readonly Dictionary<TypeDefinitionHandle, List<MethodDefinitionHandle>> _hidden = [];
    private ILookup<TypeDefinitionHandle, MethodDefinitionHandle>? _allHidden;

    /// <param name="Arguments">The arguments about which the method itself asks.</param>
    /// <param name="Fields">The fields about which it asks.</param>
    /// <param name="Given">What it hands on.</param>
    private sealed record QuestionsOfMethod(ulong Arguments, ImmutableHashSet<FieldDefinitionHandle> Fields, List<Gift> Given);

    /// <summary>Something that a method hands to another one, or keeps in a field.</summary>
    /// <param name="Arguments">The arguments that it can be.</param>
    /// <param name="Fields">The fields of a lambda from which it can come.</param>
    /// <param name="Method">The method that gets it, and then the number of its argument.</param>
    /// <param name="Number">That number.</param>
    /// <param name="Field">The field in which it is kept.</param>
    private sealed record Gift(ulong Arguments, ImmutableHashSet<FieldDefinitionHandle> Fields, MethodDefinitionHandle? Method, int Number, FieldDefinitionHandle? Field);

    /// <summary>Whether a method asks if an argument is null. The object of the method has the number zero.</summary>
    public bool Asks(MethodDefinitionHandle method, int argument) => (AskedBy(method) & BitOf(argument)) != 0;

    private ulong AskedBy(MethodDefinitionHandle method)
    {
        if (_askedBy.TryGetValue(method, out ulong known)) return known;
        // What a method gives back is known when all of them have been looked at.
        _ = Fields;
        // All methods that can get an argument of this one. What is found here is only kept for this one: for the others there can be more.
        var all = new List<MethodDefinitionHandle> { method };
        var seen = new HashSet<MethodDefinitionHandle>(all);
        for (int i = 0; i < all.Count; i++)
        {
            foreach (Gift gift in QuestionsIn(all[i]).Given)
            {
                if (gift.Method is { } to && seen.Add(to)) all.Add(to);
                if (gift.Field is { } field && IsOfLambda(field)) all.AddRange(HiddenBeside(_metadata.GetFieldDefinition(field).GetDeclaringType()).Where(seen.Add));
            }
        }
        var arguments = all.ToDictionary(static m => m, m => QuestionsIn(m).Arguments);
        HashSet<FieldDefinitionHandle> fields = [.. all.SelectMany(m => QuestionsIn(m).Fields).Where(IsOfLambda)];
        for (bool hasMore = true; hasMore;)
        {
            hasMore = false;
            foreach (MethodDefinitionHandle from in all)
            {
                foreach (Gift gift in QuestionsIn(from).Given)
                {
                    // Every method can ask about a field of a lambda. About another field only the one that has put the argument there asks for the argument: for all others it is a field.
                    bool isAsked = gift.Method is { } to ? (arguments[to] & BitOf(gift.Number)) != 0 : fields.Contains(gift.Field!.Value) || QuestionsIn(from).Fields.Contains(gift.Field.Value);
                    if (!isAsked) continue;
                    hasMore |= (gift.Arguments & ~arguments[from]) != 0;
                    arguments[from] |= gift.Arguments;
                    foreach (FieldDefinitionHandle field in gift.Fields) hasMore |= fields.Add(field);
                }
            }
        }
        _askedBy.Add(method, arguments[method]);
        return arguments[method];
    }

    private QuestionsOfMethod QuestionsIn(MethodDefinitionHandle method)
    {
        if (_questions.TryGetValue(method, out QuestionsOfMethod? known)) return known;
        try
        {
            new Walk(this, method, Aim.Questions).Run();
        }
        catch (Exception problem) when (IsUnreadable(problem))
        {
            // Nobody knows what code asks that cannot be read.
            _questions[method] = new QuestionsOfMethod(ulong.MaxValue, [], []);
        }
        // A method without code asks nothing.
        _questions.TryAdd(method, new QuestionsOfMethod(0, [], []));
        return _questions[method];
    }

    /// <summary>The methods that the compiler made for the code of a type in which this one stands.</summary>
    private List<MethodDefinitionHandle> HiddenBeside(TypeDefinitionHandle type)
    {
        TypeDefinitionHandle outer = WrittenAround(type);
        if (_hidden.TryGetValue(outer, out List<MethodDefinitionHandle>? known)) return known;
        _allHidden ??= _metadata.MethodDefinitions.Where(m => _metadata.GetMethodDefinition(m) is var method && (_assembly.HasHiddenName(method.GetDeclaringType()) || _metadata.GetString(method.Name).StartsWith('<')))
            .ToLookup(m => WrittenAround(_metadata.GetMethodDefinition(m).GetDeclaringType()));
        _hidden.Add(outer, known = [.. _allHidden[outer]]);
        return known;
    }

    private TypeDefinitionHandle WrittenAround(TypeDefinitionHandle type)
    {
        while (_assembly.HasHiddenName(type) && _metadata.GetTypeDefinition(type).GetDeclaringType() is { IsNil: false } outer) type = outer;
        return type;
    }

    private sealed partial class Walk
    {
        private readonly List<Gift> _handed = [];
        private ulong _asked;
        private ImmutableHashSet<FieldDefinitionHandle> _askedFields = [];

        private void NoteQuestion(Value value)
        {
            _asked |= value.Arguments & _canBeNull;
            _askedFields = _askedFields.Union(value.Fields);
        }

        private void NoteHandedOver(Value value, MethodDefinitionHandle to, int number) => NoteHandedOver(value, to, number, null);

        private void NoteHandedOver(Value value, FieldDefinitionHandle to) => NoteHandedOver(value, null, 0, to);

        private void NoteHandedOver(Value value, MethodDefinitionHandle? method, int number, FieldDefinitionHandle? field)
        {
            var gift = new Gift(value.Arguments & _canBeNull, OfLambdas(value), method, number, field);
            if (gift.Arguments != 0 || gift.Fields.Count > 0) _handed.Add(gift);
        }

        private ImmutableHashSet<FieldDefinitionHandle> OfLambdas(Value value) => value.Fields.Count == 0 ? value.Fields : value.Fields.Where(nulls.IsOfLambda).ToImmutableHashSet();
    }

    /// <summary>Whether a field is a variable of a method that the compiler has laid into an object, since a lambda uses it as well.</summary>
    private bool IsOfLambda(FieldDefinitionHandle field) => _assembly.HasHiddenName(_metadata.GetFieldDefinition(field).GetDeclaringType());
}
