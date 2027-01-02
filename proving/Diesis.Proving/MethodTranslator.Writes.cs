// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <summary>An array or object that a method writes into or gives back, or what a <c>ref</c> refers to.</summary>
/// <param name="Parameter">The number of the parameter through which the method has it.</param>
/// <param name="Path">The numbers of the fields that lead there, from what is there on when the parameter may be null.</param>
internal readonly record struct WrittenPlace(int Parameter, ImmutableArray<int> Path)
{
    public bool Is(int parameter, ImmutableArray<int> path) => Parameter == parameter && Path.AsSpan().SequenceEqual(path.AsSpan());
}

/// <remarks>
/// Two parameters may be one object, and then a write through the one is seen through the other. The model does not know that, so it needs to be told that they are two. Whether something was written
/// cannot be seen from what is there in the end: a method can put the old value back, or end with an exception. So each write is noted when the code makes it.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Each write, on every way through the method.</summary>
    private readonly List<(ModelPlace Place, bool IsField)> _writes = [];

    /// <summary>What was there when the method was called and is written into. Known when all the code is read.</summary>
    private List<WrittenPlace> _writtenPlaces = [];

    /// <summary>Where the arrays and objects were that a field had before it was given another one.</summary>
    private readonly Dictionary<int, List<ModelPlace>> _asideFrom = [];

    /// <summary>
    /// What a field had goes on without it, because a variable still has it. From there it can come into the result, into another object or into a called method, where nobody sees that a second field of the
    /// caller may have it too. So it counts as written, with everything in it. Only what is dropped with the field does not.
    /// </summary>
    private void PutAside(int aside, ModelPlace field)
    {
        _aside.Add(aside);
        if (!_asideFrom.TryGetValue(aside, out List<ModelPlace>? from)) _asideFrom.Add(aside, from = []);
        from.Add(field);
        NoteWritesIn(field, TypeOfPlace(field));
    }

    private ModelType? TypeOfPlace(ModelPlace place)
    {
        int parameter = place.Variable - _parameters.Count - _localTypes.Length;
        if (parameter < 0 || parameter >= _parameters.Count) return null;
        ModelType type = TypeOfPlace(_parameters[parameter]);
        foreach (PlaceStep step in place.Path) type = step.In(type);
        return type;
    }

    /// <summary>Notes a write to an array or object and to each that is in it.</summary>
    private void NoteWritesIn(ModelPlace place, ModelType? type)
    {
        // What was made here, nobody else has.
        if (type is null) return;
        if (type.IsReference) NoteWrite(place, isField: false);
        if (type.IsOptional) NoteWritesIn(place.Below(0), type.Element);
        // An object in an array is never written to.
        else for (int i = 0; i < type.Parts.Count; i++) NoteWritesIn(place.Below(i), type.Parts[i].Type);
    }

    /// <summary>Notes a write to a place. What changes is the array or object in which the place is, or that is there itself.</summary>
    /// <param name="place">Where something else is afterwards.</param>
    /// <param name="isField">Whether a field gets another array or object. Then this one is not written into, but the object that has the field is.</param>
    private void NoteWrite(ModelPlace place, bool isField)
    {
        // What is written to a part of an array is written to the array.
        if (!_writes.Contains((place.Shown, isField))) _writes.Add((place.Shown, isField));
    }

    /// <summary>Where the caller has what a called method writes into or gives back.</summary>
    private ModelPlace InArgument(WrittenPlace found, ModelPlace argument, CodeState state)
    {
        ModelPlace place = ToContent(argument, state);
        return place with { Path = place.Path.AddRange(found.Path.Select(static f => new PlaceStep(f, null))) };
    }

    /// <summary>The caller may have a place for what can be null, and the array or object is one step further.</summary>
    private ModelPlace ToContent(ModelPlace place, CodeState state)
    {
        for (ModelType? at = state.Variable(place.Variable) is { } whole ? _values.At(whole, place.Path.AsSpan()).Type : null; at is { IsOptional: true }; at = at.Element) place = place.Below(0);
        return place;
    }

    /// <summary>
    /// Where this method has what the last call gave back, when that can be null. The ways with and without null part right behind the call, so nothing is written in between, and the one with something goes on
    /// with this place.
    /// </summary>
    private ModelPlace? _givenBack;

    /// <summary>The arrays and objects of its caller that the method gives back, over all ways. What can be null is noted as what is there when it is not.</summary>
    private readonly List<WrittenPlace> _givesBack = [];

    /// <summary>Whether it gives back something else on some way: a new array or object, or one of which the caller cannot tell where it has it.</summary>
    private bool _givesOther;

    /// <summary>Notes what a way through the method gives back.</summary>
    /// <param name="place">The array or object.</param>
    /// <param name="isOfType">Whether it has the type of the result, and not one derived from it.</param>
    /// <param name="isOptional">Whether null may be there. The place meant is that of what is there otherwise.</param>
    private void NoteGivenBack(ModelPlace place, bool isOfType, bool isOptional)
    {
        int parameter = place.Variable - _parameters.Count - _localTypes.Length;
        if (!isOfType || parameter < 0 || parameter >= _parameters.Count || place.Path.Any(static s => s.Index is not null))
        {
            _givesOther = true;
            return;
        }
        if (isOptional) place = place.Below(0);
        int start = 0;
        for (ModelType type = TypeOfPlace(_parameters[parameter]); type.IsOptional; type = type.Element!) start++;
        ImmutableArray<int> path = [.. place.Path.Skip(start).Select(static s => s.Field)];
        if (!_givesBack.Any(g => g.Is(parameter, path))) _givesBack.Add(new WrittenPlace(parameter, path));
    }

    /// <summary>The one array or object of the caller that the method gives back whenever it does not give null. Null when there is no such thing.</summary>
    private WrittenPlace? GivesBack() => !_givesOther && _givesBack.Count == 1 ? _givesBack[0] : null;

    /// <summary>What is written into, of all that was there when the method was called. It is known when all the code is read: a loop can write into what it puts aside further down.</summary>
    private List<WrittenPlace> FindWrittenPlaces()
    {
        var found = new List<WrittenPlace>();
        var seen = new HashSet<(int Variable, string Path, bool IsField)>();
        foreach ((ModelPlace place, bool isField) in _writes) Find(place, isField);
        return found;

        void Find(ModelPlace place, bool isField)
        {
            if (!seen.Add((place.Variable, string.Join('.', place.Path), isField))) return;
            if (_asideFrom.TryGetValue(place.Variable, out List<ModelPlace>? from))
                foreach (ModelPlace before in from) Find(before with { Path = before.Path.AddRange(place.Path) }, isField);

            // A struct that was given by its value is a copy, but the arrays and objects in it are those of the caller.
            bool isInStruct = place.Variable < _parameters.Count;
            int parameter = isInStruct ? place.Variable : place.Variable - _parameters.Count - _localTypes.Length;
            if (parameter < 0 || parameter >= _parameters.Count) return;
            ModelType type = TypeOfPlace(_parameters[parameter]);
            int start = 0;
            while (type.IsOptional) (type, start) = (type.Element!, start + 1);
            int whole = isInStruct ? -1 : start;
            for (int i = start; i < place.Path.Length; i++)
            {
                PlaceStep step = place.Path[i];
                type = step.In(type);
                if (type.IsReference && !(isField && i == place.Path.Length - 1)) whole = i + 1;
            }
            if (whole < 0) return;
            if (place.Path.Take(whole).Any(static s => s.Index is not null)) throw Refuse("a change of an object in an array");
            ImmutableArray<int> path = [.. place.Path.Take(whole).Skip(start).Select(static s => s.Field)];
            if (!found.Any(w => w.Is(parameter, path))) found.Add(new WrittenPlace(parameter, path));
        }
    }

    /// <summary>Notes what a called method writes into, also when it puts back what was there.</summary>
    private void NoteWritesOf(CilMethod callee, MethodModel model, ModelValue?[] given, CodeState state, CilInstruction instruction)
    {
        foreach (WrittenPlace written in model.WrittenPlaces)
        {
            if (given[written.Parameter] is not { } argument || argument == _null) continue;
            ModelPlace place = InArgument(written, argument.Place ?? throw Refuse("a change in an object that does not change"), state);
            RequireWritable(place, state, instruction);
            // What has another value is asked about when it is written here. This is another object with the same content, after which nothing has another value.
            if (!model.Written.Contains(written.Parameter)) RequireNothingReplaced(callee, place, TypeKnown(model, written), state, instruction);
            NoteChange(place, state);
            NoteWrite(place, isField: false);
            _changedByCalls.Add((TraceOf(place.Shown, state, instruction), instruction));
            if (!(callee.IsConstructor && written.Parameter == 0 && written.Path.IsEmpty && place.Path.IsEmpty && !CodeTypes.IsStruct(callee.Assembly, callee.DeclaringType))) _writtenByCalls.Add(place.Shown);
        }
    }

    /// <summary>
    /// The one question of everything that writes, here or in a called method. Nobody writes into what a static field has, into a text or a table of the code, and nobody through a <c>ReadOnlySpan&lt;T&gt;</c>: what is behind one may be
    /// known only to the one who made it. C# has no other word for such a write than <c>Unsafe</c> and <c>MemoryMarshal</c>. An empty one has no place to write to. What <see cref="IsNeverWritten"/> says, it says because this is asked.
    /// </summary>
    private void RequireWritable(ModelPlace place, CodeState state, CilInstruction instruction)
    {
        if (_staticFields.ContainsValue(place.Variable)) throw Refuse("a change in an array of a static field", instruction);
        if (_readOnly.Contains(place.Variable)) throw Refuse("a change in an object that does not change", instruction);
        if (_immutableArrays.Contains(place.Variable) && _values.Length(state.Variable(place.Variable)!) is var length && !(length.IsLiteral && length.Literal == 0)) throw Refuse("a change in a text or in a table of the code", instruction);
        if (place.IsReadOnly || _tables.Contains(place.Variable)) throw Refuse("a change through a ReadOnlySpan", instruction);
    }

    /// <summary>As what a method knows the array or object that it writes into. That can be a base class of what the caller has. Null when the model does not say it.</summary>
    private static ModelType? TypeKnown(MethodModel model, WrittenPlace written)
    {
        ModelType? type = model.Inputs[written.Parameter]?.Type;
        while (type is { IsOptional: true }) type = type.Element;
        foreach (int field in written.Path) type = type is null ? null : type.IsOptional ? type.Element : type.Parts[field].Type;
        return type;
    }
}
