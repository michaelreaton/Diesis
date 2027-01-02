// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <remarks>
/// An object that is in a list, an array or a dictionary has two places in a model: the one in there, and the one that a variable still has. A new list with what another one has makes even more of them.
/// Nothing may write to such an object, so all these places say the same. But a called method can write to it and put back what was there, and look at another place in between. So wherever a called
/// method needs two places to be different, those out of a container are taken to be one, unless it is known that they are not.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>What is in the containers that must have nothing but objects that were made here. What a round of a loop hands to the next one is known only at the end.</summary>
    private readonly HashSet<ModelValue> _askedForNew = [];

    /// <summary>For a variable of a round, or of steps to which several ways lead, all that it can stand for.</summary>
    private readonly Dictionary<ModelValue, List<ModelValue>> _standsFor = [];

    /// <summary>What called methods have made that were given no array or object.</summary>
    private readonly HashSet<ModelValue> _madeOfNothingGiven = [];

    /// <summary>Whether an object, or what is in it, was taken out of a container or put into one. A static field has its place among those that were given away, but nothing has what is in it.</summary>
    private bool IsOutOfAContainer(ModelPlace place, CodeState state)
    {
        if (_givenAway.Contains(place.Variable) && !_staticFields.ContainsValue(place.Variable)) return true;
        for (int i = 0; i < place.Path.Length; i++)
            if (place.Path[i] is { Index: not null, IsPart: false } && TypeIn(place with { Path = place.Path[..(i + 1)] }, state) is not { HoldsReference: false }) return true;
        return false;
    }

    /// <summary>Whether an array or object is at a place, and not a number or a struct in one.</summary>
    private static bool IsObjectAt(ModelPlace place, CodeState state) => TypeIn(place, state) is { } there && ContentOf(there).IsReference;

    /// <summary>The type of what is at a place now. Null when that is not known.</summary>
    private static ModelType? TypeIn(ModelPlace place, CodeState state)
    {
        if (state.Variable(place.Variable) is not { } content) return null;
        ModelType type = content.Type;
        foreach (PlaceStep step in place.Path)
        {
            if (step.IsPart || (step.Index is null && !type.IsOptional)) type = step.In(type);
            else if (type.Element is { } element) type = element;
            else return null;
        }
        return type;
    }

    /// <summary>A called method needs two places to be different, and at least one of them is that of an object which is in a container.</summary>
    private void RequireApartInContainers(ModelPlace a, bool isOutA, ModelPlace b, bool isOutB, CodeState state, CilInstruction instruction)
    {
        // Two objects of which none can be of the type of the other one are two.
        if (TypeIn(a, state) is { } one && TypeIn(b, state) is { } other && ContentOf(one).IsReference && ContentOf(other).IsReference
            && !MayBeOneOrIn((ContentOf(one), TypeAt(_values.Address(a), instruction)), (ContentOf(other), TypeAt(_values.Address(b), instruction)))) return;
        if ((isOutA && isOutB) || _aside.Contains(a.Variable) || _aside.Contains(b.Variable)) throw Refuse(OnePlace, instruction);
        (ModelPlace inside, ModelPlace outside) = isOutA ? (a, b) : (b, a);
        // What is still in a variable of its own was never given to a container.
        if (outside.Variable >= FirstMade) return;
        // An object of the caller only comes into a container with all that another container has.
        if (inside.Variable < FirstMade) throw Refuse(OnePlace, instruction);
        _askedForNew.Add(state.Variable(inside.Variable) ?? throw Refuse("a variable that is read before it is written", instruction));
    }

    /// <summary>Whether two references can be to one thing, or one of them is a span that shows something in the other. Here an array is taken for a span.</summary>
    private bool MayBeOneOrIn((ModelType Type, CilType Code) one, (ModelType Type, CilType Code) other)
    {
        LoadedTypes types = _method.Assembly.Library.LoadedTypes;
        return CodeTypes.MayBeOne(one.Type, other.Type) || IsShownIn(one, other) || IsShownIn(other, one)
            || MayMeet(types, GroundOf(isWithin: false, isInABox: false, one.Type, one.Code), GroundOf(isWithin: false, isInABox: false, other.Type, other.Code));

        // A dictionary has no element that a reference leads to, but a pair.
        bool IsShownIn((ModelType Type, CilType Code) shown, (ModelType Type, CilType Code) whole)
            => shown.Type.Element is { } element && CodeTypes.PairOfDictionary(shown.Code) is null && CodeTypes.MayLeadInto(types, whole, (element, CodeTypes.ElementIn(shown.Code)));
    }

    private void RequireNewObjects()
    {
        if (!_askedForNew.All(content => HasOnlyNewObjects(content, []))) throw Refuse(OnePlace);
    }

    /// <summary>
    /// Whether all objects in the containers of a value were made here, or by a method that knows none of the caller. The value says how it was made, so this is not a list of the instructions that copy one
    /// container into another: what is not known to be new here is taken to be an object that others have.
    /// </summary>
    /// <param name="content">What is in a variable that has an array or object of its own. That one, and those in its fields, are new: a field is only given what nobody else has.</param>
    /// <param name="seen">What was asked before. A variable of a round may stand for something with itself in it, and has new objects when all the rest has.</param>
    private bool HasOnlyNewObjects(ModelValue content, HashSet<ModelValue> seen)
    {
        if (!HasContainer(content.Type) || !seen.Add(content)) return true;
        return content.Operation switch
        {
            ModelOperation.EmptyArray or ModelOperation.None => true,
            // The one way for an object into a container that is there already. It has to be a new one that nobody else has.
            ModelOperation.Push => HasOnlyNewObjects(content.Arguments[0], seen) && IsNewElement(content.Arguments[1]),
            ModelOperation.Whole or ModelOperation.Select or ModelOperation.Some or ModelOperation.Content or ModelOperation.Part => content.Arguments.All(a => HasOnlyNewObjects(a, seen)),
            ModelOperation.Element => HasOnlyNewObjects(content.Arguments[0], seen),
            ModelOperation.Variable => _madeOfNothingGiven.Contains(content) || (_standsFor.TryGetValue(content, out List<ModelValue>? all) && all.All(a => HasOnlyNewObjects(a, seen))),
            _ => false,
        };

        // An array or object, or the key of a dictionary with one. Nothing asks whether what is in a struct is new when the struct is added.
        bool IsNewElement(ModelValue element) => element.Type.LeadsToReference || !element.Type.HasReferences ? HasOnlyNewObjects(element, seen)
            : element is { Operation: ModelOperation.Whole, Type.Kind: ModelTypeKind.Tuple } && element.Arguments.All(IsNewElement);

        static bool HasContainer(ModelType type) => (type.Element is { } element && !type.IsOptional && (element.IsReference || element.HasReferences)) || (type.Element is { } inside && HasContainer(inside))
            || type.Parts.Any(static p => HasContainer(p.Type));
    }
}
