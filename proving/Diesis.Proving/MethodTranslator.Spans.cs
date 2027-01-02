// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A span or <c>Memory&lt;T&gt;</c> over all of an array is the array: a variable with one has the same place, so what is written through one is read through the other. A span or memory
/// over a part of a mutable array is a copy of that part. That is right as long as nothing is written to the slice or to any array that could back it, so a method that slices a mutable
/// array and writes to a non-isolated array of that type has no such model. Fresh local arrays that are never sliced and immutable backing arrays (from strings or constant data) are disjoint.
/// For a method that has no model with copies, a part is a place in the array: where it begins, and how many elements it has. Whatever is written through it is written to the array.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>The types of the mutable arrays of which the method has a part, and the types of what it writes to.</summary>
    private readonly HashSet<ModelType> _partsOf = [], _changed = [];

    /// <summary>Whether a part of a mutable array is a place in it, and no copy.</summary>
    private bool _partsArePlaces;

    /// <summary>Whether the method takes a part of an array.</summary>
    private bool _hasParts;

    /// <summary>The types of the mutable arrays in which there is a place of a part.</summary>
    private readonly HashSet<ModelType> _placesOfParts = [];

    private const string PartGivenBack = "a part of an array that is given back", PartInSomething = "a part of an array in something that is given back";

    /// <summary>The variables for a span or memory to which a loop gives other parts of the same array: which array it is, and what stands for the part in a round.</summary>
    private readonly Dictionary<LoopStep, List<(int Number, ModelValue Array, ModelValue Start, ModelValue Count)>> _partsOfRounds = [];

    /// <summary>What the method writes to: the variable, and the type of all that is in it. Only at the end is it known of which variables a part was taken.</summary>
    private readonly List<(int Variable, ModelType Type)> _changedEntries = [];

    /// <summary>Variables created as slices, variables that had a slice taken from them, and variables backed by immutable data (strings, RVA constants, empty read-only spans).</summary>
    private readonly HashSet<int> _slices = [], _slicedFrom = [], _immutableArrays = [];

    /// <summary>The variables for read-only spans that a method without parameters gives, as <c>static ReadOnlySpan&lt;byte&gt; Days => [31, 28, ...]</c>. They are not made here.</summary>
    private readonly HashSet<int> _tables = [];

    /// <summary>A part of an array that is a copy in the model would not see a change. In which order the two happen is not asked. One that is a place sees it, but not after the method has given it back.</summary>
    private void RequireUnchangedParts()
    {
        // Who calls the method could change the array afterwards.
        if ((_partsOf.Count > 0 || _placesOfParts.Count > 0) && (CodeTypes.ElementOfSpan(_method.Signature.ReturnType) is not null || CodeTypes.ElementOfMemory(_method.Signature.ReturnType) is not null))
            throw Refuse(PartGivenBack);
        foreach ((int variable, ModelType type) in _changedEntries)
            if (!IsApart(variable, type)) _changed.Add(type);
        foreach (ModelType array in _partsOf)
            if (_changed.Any(changed => CodeTypes.Has(changed, array))) throw Refuse("a part of an array in a method that changes such an array");
    }

    /// <summary>
    /// A part of an array must not leave the method in anything either: not in its result, and not in what it writes to. Who calls it could change the array afterwards, and has a copy in the model.
    /// A part that is a place gets into nothing that the method writes to: no field, element or list is given something of which someone else has more.
    /// </summary>
    private void RequireNoPartLeaves(IEnumerable<int> written)
    {
        HashSet<ModelType> arrays = [.. _partsOf, .. _placesOfParts];
        if (arrays.Count == 0) return;
        CilType returns = _method.Signature.ReturnType;
        // An exception has nothing but its message.
        bool givesNone = returns.Is(PrimitiveTypeCode.Void) || IsExceptionType(returns);
        if ((!givesNone && CodeTypes.MayHavePart(returns, arrays)) || (_partsOf.Count > 0 && written.Any(i => CodeTypes.MayHavePart(_parameters[i].Type, _partsOf))))
            throw Refuse(PartInSomething);
    }

    /// <summary>
    /// Whether no part of an array can be a part of this one: an array that the method made, of which it took no part, and that is nowhere else. An array that gets into an object, a list or a static field
    /// has its place there from then on, and what is written to it is a change of that. So an object is never apart: a part may have been taken of an array before it came in.
    /// </summary>
    private bool IsApart(int variable, ModelType type)
        => variable >= FirstMade && type is { Kind: ModelTypeKind.Array, Element: { CanBeNull: false, HasReferences: false } }
            && !_slices.Contains(variable) && !_slicedFrom.Contains(variable) && !_givenAway.Contains(variable) && !_aside.Contains(variable);

    private void NoteChange(ModelPlace place, CodeState state)
    {
        if (state.Variable(place.Variable) is not { } content) return;
        // The elements of a list are in no array that a span is made of here. An array in one of its elements can be.
        CilType? list = place.Variable >= FirstMade ? _madeTypes[place.Variable] : place.Variable >= _parameters.Count + _localTypes.Length ? _parameters[place.Variable - _parameters.Count - _localTypes.Length].Type : null;
        if (list is not null && CodeTypes.ElementOfList(list) is not null && place.Path.IsEmpty) return;
        _changedEntries.Add((place.Variable, content.Type));
    }

    /// <summary>Makes a fresh variable holding an immutable backing array (such as characters of a <c>string</c> or constant file data).</summary>
    private void MakeImmutableSpan(ModelValue array, CilType type, CilInstruction instruction, CodeState state)
    {
        // It shows what is there.
        NeedsNoRoom();
        Make(array, type, instruction, state);
        _immutableArrays.Add(state.Stack[^1].Place!.Variable);
    }

    /// <summary>The array of a span or memory: a method is called on the variable with it, and an array, span or memory may be on the stack itself.</summary>
    private ModelValue SpanOf(ModelValue value, CodeState state, CilInstruction instruction)
    {
        if (value.Place is { Path.IsEmpty: true } place && place.Variable < _parameters.Count + _localTypes.Length)
            value = state.Variable(place.Variable) ?? throw Refuse("a variable that is read before it is written", instruction);
        ModelValue content = Read(state, value, instruction);
        if (content.Type.Kind != ModelTypeKind.Array || TypeAt(value, instruction) is not { } type
            || (type.Kind != CilTypeKind.Array && CodeTypes.ElementOfSpan(type) is null && CodeTypes.ElementOfMemory(type) is null))
            throw Refuse("a span of something else than an array", instruction);
        // An array of texts can be taken for one of objects, and then .NET makes no span of it.
        return content.Type.Element is { CanBeNull: false, HasReferences: false } ? value : throw Refuse("a span of objects", instruction);
    }

    /// <summary>Converts an array (or <c>null</c>, which .NET turns into an empty span/memory) into a span/memory place.</summary>
    private ModelValue NullOrSpanOf(ModelValue value, CilType resultType, CodeState state, CilInstruction instruction)
    {
        if (value != _null) return ExactSpanOf(value, resultType, state, instruction);
        Make(_values.EmptyArray(EmptyElementOf(resultType, instruction)), resultType, instruction, state);
        return Pop(state, instruction);
    }

    /// <summary>The same for an array, of which .NET makes a span or memory that can be written only when it is exactly of the type of the elements. For one that can only be read, .NET does not ask.</summary>
    private ModelValue ExactSpanOf(ModelValue value, CilType resultType, CodeState state, CilInstruction instruction)
    {
        ModelValue span = SpanOf(value, state, instruction);
        if (CanBeWritten(resultType) && TypeAt(span, instruction).Kind == CilTypeKind.Array) RequireExactArray(span, Read(state, span, instruction), instruction);
        return span;
    }

    private static bool CanBeWritten(CilType type) => type.Element?.Text is "System.Span`1" or "System.Memory`1";

    private ModelType EmptyElementOf(CilType resultType, CilInstruction instruction)
    {
        CilType? elementCil = CodeTypes.ElementOfSpan(resultType) ?? CodeTypes.ElementOfMemory(resultType);
        if (elementCil is null) throw Refuse("a span of something else than an array", instruction);
        ModelType element = TypeOf(elementCil, instruction);
        return element is { CanBeNull: false, HasReferences: false } ? element : throw Refuse("a span of objects", instruction);
    }

    /// <summary>Whether a span or memory, which may be a part itself, is over characters or numbers that nobody can change.</summary>
    private bool IsImmutable(ModelValue span) => span.Place is { } place && _immutableArrays.Contains(place.Variable);

    private static bool IsReadOnlySpan(CilType type) => type is { Kind: CilTypeKind.Generic, Element.Text: "System.ReadOnlySpan`1" };

    /// <summary>A part of an array.</summary>
    private bool PartOf(ModelValue span, ModelValue start, ModelValue? length, CilType type, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        ModelValue content = Read(state, span, instruction);
        bool sourceImmutable = IsImmutable(span);
        if (!_partsArePlaces || span.Place is not { } array) return PartOfContent(content, sourceImmutable, span.Place, start, length, type, instruction, state, ref place);
        if (!IsPartOf(content, start, ref length, instruction, ref place)) return false;
        if (place is null) return true;
        if (!sourceImmutable) _placesOfParts.Add(content.Type);
        NeedsNoRoom();
        Push(state, _values.Address(_values.PartOf(array, start, length)));
        return true;
    }

    /// <summary>Whether a variable of the code is for a span or memory, so that a loop can give it another part of the same array.</summary>
    private bool MayBeAnotherPart(int number)
        => _partsArePlaces && _open is null && number < _parameters.Count + _localTypes.Length && (number < _parameters.Count ? _parameters[number].Type : _localTypes[number - _parameters.Count]) is var type
            && (CodeTypes.ElementOfSpan(type) is not null || CodeTypes.ElementOfMemory(type) is not null);

    /// <summary>What such a variable has in each round: a part of the array, of which two numbers are handed from round to round.</summary>
    private ModelValue PartInRound(ModelPlace before, int number, CodeState state, LoopStep loop, Func<ModelPlace, int, ImmutableArray<int>, ModelValue> inside)
    {
        ModelValue array = inside(before.Shown, number, []);
        (ModelValue start, ModelValue count) = PartAt(before, state);
        ModelValue first = InRound(start), many = InRound(count);
        if (!_partsOfRounds.TryGetValue(loop, out var parts)) _partsOfRounds.Add(loop, parts = []);
        parts.Add((number, array, first, many));
        return _values.Address(_values.PartOf(array.Place!, first, many));

        ModelValue InRound(ModelValue value)
        {
            ModelValue variable = VariableFor(value.Type, null, value);
            _standsFor.Add(variable, [value]);
            loop.State.Add(new LoopVariable(variable, value, number, []));
            return variable;
        }
    }

    /// <summary>Where a part begins and how many elements it has. An array is a part of itself.</summary>
    private (ModelValue Start, ModelValue Count) PartAt(ModelPlace place, CodeState state)
        => place.Path is [.., { IsPart: true } step] ? (step.Index!, step.Count!) : (_values.Literal(32, 0), _values.Length(_values.At(state.Variable(place.Variable)!, place.Path.AsSpan())));

    /// <summary>Whether two places are parts of one array of which one begins where the other ends, or after that.</summary>
    private bool AreApartInOne(ModelPlace a, ModelPlace b)
    {
        return a.Path is [.., { IsPart: true } first] && b.Path is [.., { IsPart: true } second] && a.Shown.IsIn(b.Shown) && b.Shown.IsIn(a.Shown) && (IsBefore(first, second) || IsBefore(second, first));

        bool IsBefore(PlaceStep one, PlaceStep other)
            => _values.Sum(one.Index!, one.Count!) is var end && (end == other.Index || (end.IsLiteral && other.Index!.IsLiteral && end.Literal <= other.Index.Literal));
    }

    /// <summary>The numbers of these parts for the next round.</summary>
    private Dictionary<ModelValue, ModelValue> PartsOfNextRound(LoopStep loop, CodeState state, StepPlace place)
    {
        var next = new Dictionary<ModelValue, ModelValue>();
        if (!_partsOfRounds.TryGetValue(loop, out var parts)) return next;
        foreach ((int number, ModelValue array, ModelValue start, ModelValue count) in parts)
        {
            if (state.Variable(number)?.Place is not { } now || SeenFrom(loop, _values.Address(now.Shown), place) != array) throw Refuse("a loop that changes which array or object a variable has");
            if (state.Variable(now.Variable) is null) throw Refuse("a variable that is read before it is written");
            (next[start], next[count]) = PartAt(now, state);
        }
        return next;
    }

    /// <summary>Asks whether there is such a part. .NET asks both questions about numbers without a sign.</summary>
    private bool IsPartOf(ModelValue content, ModelValue start, [NotNull] ref ModelValue? length, CilInstruction instruction, ref StepPlace? place)
    {
        ModelValue size = _values.Length(content);
        if (start.Type != ModelType.Bits32 || (length is not null && length.Type != ModelType.Bits32)) throw Refuse("an index of another size", instruction);
        ModelValue rest = _values.Binary(ModelOperation.Subtract, size, start), outside = _values.Compare(ModelOperation.UnsignedLess, size, start);
        if (length is not null) outside = _values.Or(outside, _values.Compare(ModelOperation.UnsignedLess, rest, length));
        length ??= rest;
        _hasParts = true;
        return Fails(outside, "System.ArgumentOutOfRangeException", ref place);
    }

    /// <summary>A part of a value that may be a <c>null</c> array (which .NET treats as an empty array) or a span/array place.</summary>
    private bool PartOfNullOrSpan(ModelValue raw, ModelValue start, ModelValue? length, CilType type, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (raw == _null)
        {
            // Of null there is only the empty part, whatever the two numbers are called.
            ModelValue empty = _values.EmptyArray(EmptyElementOf(type, instruction));
            if (!IsPartOf(empty, start, ref length, instruction, ref place)) return false;
            if (place is null) return true;
            // In a loop, the one variable for it and for a part of an array can be written to.
            if (CanBeWritten(type)) Make(empty, type, instruction, state);
            else MakeImmutableSpan(empty, type, instruction, state);
            return true;
        }
        return PartOf(ExactSpanOf(raw, type, state, instruction), start, length, type, instruction, state, ref place);
    }

    private bool PartOfContent(ModelValue content, bool sourceImmutable, ModelPlace? source, ModelValue start, ModelValue? length, CilType type, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (!IsPartOf(content, start, ref length, instruction, ref place)) return false;
        if (place is null) return true;
        NeedsNoRoom();
        Make(_values.PartOf(content, start, length), type, instruction, state);
        int sliceVar = state.Stack[^1].Place!.Variable;
        _slices.Add(sliceVar);
        if (sourceImmutable)
        {
            _immutableArrays.Add(sliceVar);
        }
        else
        {
            _partsOf.Add(content.Type);
            if (source is { } array) _slicedFrom.Add(array.Variable);
            NoteCopyOfPart(sliceVar, source, state, instruction);
        }
        return true;
    }

    /// <summary>A constructor of a span. What it makes is on the stack afterwards.</summary>
    private bool NewSpan(CilMethod constructor, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        CilType type = constructor.Parameters[0].Type;
        CilType[] types = [.. constructor.Signature.ParameterTypes];
        switch (types.Length)
        {
            case 1 when types[0].Kind == CilTypeKind.Array:
                Push(state, NullOrSpanOf(Pop(state, instruction), type, state, instruction));
                return true;
            case 3 when types[0].Kind == CilTypeKind.Array && types[1].Is(PrimitiveTypeCode.Int32) && types[2].Is(PrimitiveTypeCode.Int32):
                ModelValue count = PopNumber(state, instruction), start = PopNumber(state, instruction);
                return PartOfNullOrSpan(Pop(state, instruction), start, count, type, instruction, state, ref place);
            // So the compiler writes numbers of one byte.
            case 2 when types[0].Text == "void*" && state.Stack.Count >= 2 && _data.TryGetValue(state.Stack[^2], out FieldDefinitionHandle field):
                ModelValue length = PopNumber(state, instruction);
                Pop(state, instruction);
                CilType listed = type.Arguments[0];
                ModelType element = TypeOf(listed, instruction);
                if (!length.IsLiteral || length.Literal > (ulong)SizeOfData(field, instruction)) throw Refuse("a span over memory", instruction);
                MakeImmutableSpan(_values.Elements(element, ElementsAt(field, listed, element, (int)length.Literal, instruction)), type, instruction, state);
                return true;
            case 2 when types[0].Text == "void*":
                SpanOfMemory(type, instruction, state);
                return true;
            default:
                throw Refuse($"the method {constructor.Display}", instruction);
        }
    }

    private bool IsMemoryAt(ModelValue address, CilInstruction instruction) => CodeTypes.ElementOfMemory(TypeAt(address, instruction)) is not null;

    /// <summary>
    /// A field is given another <c>Memory&lt;T&gt;</c>. On the stack, a reference to the field and a copy of what was in it look alike, and only the copy keeps the old one. No variable has such
    /// a reference: <c>stloc</c> refuses it.
    /// </summary>
    private void RequireNoMemoryOnStack(ModelPlace field, CodeState state, CilInstruction instruction)
    {
        if (state.Stack.Any(v => v.Place is { } at && at.IsIn(field) && IsMemoryAt(v, instruction))) throw Refuse("a reference to a Memory", instruction);
    }

    /// <summary>Whether this is a variable of the code to which another array, span or object can be assigned: whoever calls the method does not see that.</summary>
    private bool CanBeGivenAnother(int variable)
        => variable < _parameters.Count + _localTypes.Length
            && (variable >= _parameters.Count || !(_parameters[variable].IsThis || _parameters[variable].IsTested || _method.Signature.ParameterTypes[variable - (_method.IsStatic ? 0 : 1)].IsPlace));

    /// <summary>A variable or field with a span or a <c>Memory&lt;T&gt;</c> gets <c>default</c>, which has no elements.</summary>
    private void MakeEmpty(CilType named, CilInstruction instruction, CodeState state)
    {
        ModelValue into = Pop(state, instruction);
        ModelType elem = EmptyElementOf(named, instruction);
        bool isSpan = CodeTypes.ElementOfSpan(named) is not null;
        if (into.Place is not { } place || (isSpan && !place.Path.IsEmpty)) throw Refuse(isSpan ? "a reference to a span" : "a reference to a Memory", instruction);
        if (place.Path.IsEmpty)
        {
            if (!CanBeGivenAnother(place.Variable)) throw Refuse(isSpan ? "a reference to a span" : "a reference to a Memory", instruction);
            CilType declared = place.Variable < _parameters.Count ? _parameters[place.Variable].Type : _localTypes[place.Variable - _parameters.Count];
            if ((isSpan ? CodeTypes.ElementOfSpan(declared) : CodeTypes.ElementOfMemory(declared)) is null || TypeOf(named, instruction) != TypeOf(declared, instruction))
                throw Refuse("a value of another type than its place", instruction);
            Make(_values.EmptyArray(elem), named, instruction, state);
            state.Variable(place.Variable) = Pop(state, instruction);
            return;
        }
        if (CodeTypes.ElementOfMemory(TypeAt(into, instruction)) is null || TypeOf(named, instruction) != Read(state, into, instruction).Type)
            throw Refuse("a value of another type than its place", instruction);
        RequireWritable(place, state, instruction);
        RequireNoMemoryOnStack(place, state, instruction);
        if (HoldersOf(place, state))
        {
            int aside = MadeAt(instruction, state);
            PutAside(aside, place);
            _madeTypes[aside] = TypeAt(_values.Address(place), instruction);
            state.Variable(aside) = _values.At(state.Variable(place.Variable)!, place.Path.AsSpan());
            Move(place, new ModelPlace(aside, []), state);
        }
        Write(state, _values.Address(place), _values.EmptyArray(elem), instruction, WriteKind.Field);
    }

    /// <summary>A constructor of <c>Memory&lt;T&gt;</c> or <c>ReadOnlyMemory&lt;T&gt;</c> from an array. What it makes is on the stack afterwards.</summary>
    private bool NewMemoryValue(CilMethod constructor, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        CilType type = constructor.Parameters[0].Type;
        CilType[] types = [.. constructor.Signature.ParameterTypes];
        switch (types.Length)
        {
            case 1 when types[0].Kind == CilTypeKind.Array:
                Push(state, NullOrSpanOf(Pop(state, instruction), type, state, instruction));
                return true;
            case 3 when types[0].Kind == CilTypeKind.Array && types[1].Is(PrimitiveTypeCode.Int32) && types[2].Is(PrimitiveTypeCode.Int32):
                ModelValue count = PopNumber(state, instruction), start = PopNumber(state, instruction);
                return PartOfNullOrSpan(Pop(state, instruction), start, count, type, instruction, state, ref place);
            default:
                throw Refuse($"the method {constructor.Display}", instruction);
        }
    }

    /// <summary>How many bytes of the file a field stands for.</summary>
    private int SizeOfData(FieldDefinitionHandle field, CilInstruction instruction)
    {
        CilType type = _assembly.Metadata.GetFieldDefinition(field).DecodeSignature(_assembly.Types, CilContext.None);
        if (type.Kind == CilTypeKind.Primitive && TypeOf(type, instruction) is { IsBits: true } number) return number.Width / 8;
        if (type.Kind != CilTypeKind.Named) throw Refuse("code that cannot be read", instruction);
        (CodeAssembly home, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
        TypeLayout layout = home.Metadata.GetTypeDefinition(handle).GetLayout();
        return layout.Size > 0 ? layout.Size : throw Refuse("code that cannot be read", instruction);
    }

    /// <summary>A call that makes a span or memory, or of a method of one. Null when it is of something else.</summary>
    private bool? CallOfSpan(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.Assembly.Name != "System.Private.CoreLib") return null;
        CilType[] types = [.. callee.Signature.ParameterTypes];
        CilType returns = callee.Signature.ReturnType;
        if (callee is { TypeName: "System.Runtime.CompilerServices.RuntimeHelpers", Name: "CreateSpan", TypeArguments: [var constant] })
        {
            if (!_data.TryGetValue(Pop(state, instruction), out FieldDefinitionHandle field)) throw Refuse("a span over memory", instruction);
            ModelType element = TypeOf(constant, instruction);
            int bytes = SizeOfData(field, instruction), size = SizeOf(element, constant, instruction);
            if (bytes % size != 0) throw Refuse("code that cannot be read", instruction);
            MakeImmutableSpan(_values.Elements(element, ElementsAt(field, constant, element, bytes / size, instruction)), returns, instruction, state);
            return true;
        }
        if (callee.TypeName == "System.MemoryExtensions")
            return CallOfMemoryExtensions(callee, types, returns, instruction, state, ref place);

        bool isSpan = callee.TypeName.StartsWith("System.Span<", StringComparison.Ordinal) || callee.TypeName.StartsWith("System.ReadOnlySpan<", StringComparison.Ordinal);
        bool isMemory = !isSpan && (callee.TypeName.StartsWith("System.Memory<", StringComparison.Ordinal) || callee.TypeName.StartsWith("System.ReadOnlyMemory<", StringComparison.Ordinal));
        if (!isSpan && !isMemory) return null;

        if (callee.IsStatic)
        {
            if (callee.Name == "get_Empty" && types.Length == 0)
            {
                CilType elementCil = (isSpan ? CodeTypes.ElementOfSpan(returns) : CodeTypes.ElementOfMemory(returns))!;
                ModelType element = TypeOf(elementCil, instruction);
                if (element is not { CanBeNull: false, HasReferences: false }) throw Refuse("a span of objects", instruction);
                if (callee.TypeName.StartsWith("System.ReadOnly", StringComparison.Ordinal))
                    MakeImmutableSpan(_values.EmptyArray(element), returns, instruction, state);
                else
                    Make(_values.EmptyArray(element), returns, instruction, state);
                return true;
            }
            if (callee.Name == "op_Implicit" && types.Length == 1
                && (types[0].Kind == CilTypeKind.Array || (isSpan ? CodeTypes.ElementOfSpan(types[0]) is not null : CodeTypes.ElementOfMemory(types[0]) is not null)))
            {
                // Of null for an array .NET makes an empty one. A span is a struct, and only damaged code has null for it.
                if (types[0].Kind != CilTypeKind.Array && state.Stack.Count > 0 && state.Stack[^1] == _null) throw Refuse("null in place of a span", instruction);
                Push(state, NullOrSpanOf(Pop(state, instruction), returns, state, instruction));
                return true;
            }
            throw Refuse($"the method {callee.Display}", instruction);
        }

        if (callee.IsConstructor)
        {
            // It is called on the variable that gets the span or memory.
            if (state.Stack.Count <= types.Length || state.Stack[^(types.Length + 1)].Place is not { Path.IsEmpty: true } into || !CanBeGivenAnother(into.Variable))
                throw Refuse(isSpan ? "a reference to a span" : "a reference to a Memory", instruction);
            bool ok = isSpan ? NewSpan(callee, instruction, state, ref place) : NewMemoryValue(callee, instruction, state, ref place);
            if (!ok) return false;
            if (place is null) return true;
            ModelValue made = Pop(state, instruction);
            Pop(state, instruction);
            state.Variable(into.Variable) = made;
            return true;
        }

        CilType selfType = callee.Parameters[0].Type;
        CilType selfElem = (isSpan ? CodeTypes.ElementOfSpan(selfType) : CodeTypes.ElementOfMemory(selfType))!;

        switch (callee.Name, types.Length)
        {
            case ("get_Length", 0):
                Push(state, _values.Length(Read(state, Self(), instruction)));
                return true;
            case ("get_IsEmpty", 0):
                Push(state, _values.FromBool(_values.Equal(_values.Length(Read(state, Self(), instruction)), _values.Literal(32, 0))));
                return true;
            case ("get_Span", 0) when isMemory:
                Push(state, Self());
                return true;
            case ("get_Item", 1) when isSpan && types[0].Is(PrimitiveTypeCode.Int32):
            {
                ModelValue index = PopNumber(state, instruction);
                Push(state, Self());
                Push(state, index);
                if (ElementPlace(state, instruction, ref place) is not { } element) return false;
                Push(state, IsReadOnlySpan(selfType) ? _values.Address(element.Place! with { IsReadOnly = true }) : element);
                return true;
            }
            case ("Slice", 1 or 2) when types.All(static t => t.Is(PrimitiveTypeCode.Int32)):
            {
                ModelValue? count = types.Length == 2 ? PopNumber(state, instruction) : null;
                ModelValue start = PopNumber(state, instruction);
                return PartOf(Self(), start, count, selfType, instruction, state, ref place);
            }
            case ("ToArray", 0):
            {
                ModelValue content = Read(state, Self(), instruction);
                RequireRoom(HasFew(content) || IsOfOneArray(content, isThere: true), AnyLength, instruction);
                Make(content, returns, instruction, state);
                NoteExactType(state);
                return true;
            }
            case ("ToString", 0) when selfElem.Is(PrimitiveTypeCode.Char):
                PushText(Read(state, Self(), instruction), state, instruction);
                return true;
            case ("Clear", 0) when isSpan:
            {
                ModelValue span = Self(), content = Read(state, span, instruction);
                Write(state, span, _values.Fill(content, Cleared(content.Type.Element!, instruction)), instruction);
                return true;
            }
            case ("Fill", 1) when isSpan:
            {
                ModelValue raw = Pop(state, instruction);
                ModelValue span = Self(), content = Read(state, span, instruction);
                ModelValue filled = Narrow(state, raw, selfElem, instruction);
                if (filled.Type != content.Type.Element) throw Refuse("a value of another type than its place", instruction);
                Write(state, span, _values.Fill(content, filled), instruction);
                return true;
            }
            case ("CopyTo", 1):
            {
                ModelValue destination = SpanOf(Pop(state, instruction), state, instruction);
                ModelValue source = Self();
                return CopySpan(source, destination, instruction, state, ref place);
            }
            case ("TryCopyTo", 1):
            {
                ModelValue destination = SpanOf(Pop(state, instruction), state, instruction);
                ModelValue source = Self();
                TryCopySpan(source, destination, instruction, state);
                return true;
            }
            default:
                throw Refuse($"the method {callee.Display}", instruction);
        }

        ModelValue Self() => SpanOf(Pop(state, instruction), state, instruction);
    }

    private bool? CallOfMemoryExtensions(CilMethod callee, CilType[] types, CilType returns, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee is { Name: "AsSpan", TypeArguments.Count: 1 } && types.Length is >= 1 and <= 3 && types[0].Kind == CilTypeKind.Array && types.Skip(1).All(static t => t.Is(PrimitiveTypeCode.Int32)))
        {
            ModelValue? count = types.Length == 3 ? PopNumber(state, instruction) : null, start = types.Length >= 2 ? PopNumber(state, instruction) : null;
            ModelValue raw = Pop(state, instruction);
            if (start is not null) return PartOfNullOrSpan(raw, start, count, returns, instruction, state, ref place);
            Push(state, NullOrSpanOf(raw, returns, state, instruction));
            return true;
        }
        if (callee is { Name: "AsSpan", TypeArguments.Count: 0 } && types.Length is >= 1 and <= 3 && IsString(types[0]) && types.Skip(1).All(static t => t.Is(PrimitiveTypeCode.Int32)))
        {
            ModelValue? count = types.Length == 3 ? PopNumber(state, instruction) : null, start = types.Length >= 2 ? PopNumber(state, instruction) : null;
            ModelValue units = _values.Units(PopText(state, instruction));
            if (start is not null) return PartOfContent(units, sourceImmutable: true, source: null, start, count, returns, instruction, state, ref place);
            MakeImmutableSpan(units, returns, instruction, state);
            return true;
        }
        if (callee is { Name: "Reverse", TypeArguments.Count: 1 } && types is [var only] && CodeTypes.ElementOfSpan(only) is not null)
        {
            ModelValue span = SpanOf(Pop(state, instruction), state, instruction);
            Write(state, span, _values.Reverse(Read(state, span, instruction)), instruction);
            return true;
        }
        if (callee is { Name: "Sort", TypeArguments.Count: 1 } && types is [var numbers] && CodeTypes.ElementOfSpan(numbers) is { } number)
        {
            if (OrderOf(number) is not { } order || order == KeyOrder.Decimal) throw Refuse($"the method {callee.Display}", instruction);
            ModelValue span = SpanOf(Pop(state, instruction), state, instruction), content = Read(state, span, instruction);
            if (content.Type.Element != TypeOf(number, instruction)) throw Refuse("a value of another type than its place", instruction);
            // `Array.Sort` hands its elements to the same method of .NET.
            Write(state, span, order is KeyOrder.Double or KeyOrder.Single ? _values.Calculate(RealFunction.Of(content.Type.Element!, "sort"), content) : _values.Sort(order, false, content, content), instruction);
            return true;
        }
        if (callee is { Name: "AsMemory", TypeArguments.Count: 1 } && types.Length is >= 1 and <= 3 && types[0].Kind == CilTypeKind.Array && types.Skip(1).All(static t => t.Is(PrimitiveTypeCode.Int32)))
        {
            ModelValue? count = types.Length == 3 ? PopNumber(state, instruction) : null, start = types.Length >= 2 ? PopNumber(state, instruction) : null;
            ModelValue raw = Pop(state, instruction);
            if (start is not null) return PartOfNullOrSpan(raw, start, count, returns, instruction, state, ref place);
            Push(state, NullOrSpanOf(raw, returns, state, instruction));
            return true;
        }
        if (callee is { Name: "AsMemory", TypeArguments.Count: 0 } && types.Length is >= 1 and <= 3 && IsString(types[0]) && types.Skip(1).All(static t => t.Is(PrimitiveTypeCode.Int32)))
        {
            ModelValue? count = types.Length == 3 ? PopNumber(state, instruction) : null, start = types.Length >= 2 ? PopNumber(state, instruction) : null;
            ModelValue units = _values.Units(PopText(state, instruction));
            if (start is not null) return PartOfContent(units, sourceImmutable: true, source: null, start, count, returns, instruction, state, ref place);
            MakeImmutableSpan(units, returns, instruction, state);
            return true;
        }
        if (callee.TypeArguments.Count == 0 && types.Length == 3
            && IsCharReadOnlySpan(types[0]) && IsCharReadOnlySpan(types[1]) && types[2].Text == "System.StringComparison"
            && callee.Name is "Equals" or "StartsWith" or "EndsWith" or "Contains" or "IndexOf" or "LastIndexOf" or "CompareTo")
        {
            ModelValue comparison = Pop(state, instruction);
            bool ignoresCase = IgnoresCase(callee, comparison, instruction);
            ModelValue second = SpanOf(Pop(state, instruction), state, instruction);
            ModelValue first = SpanOf(Pop(state, instruction), state, instruction);
            if (place is null) return false;
            if (callee.Name == "CompareTo")
            {
                Push(state, _values.Calculate(RealFunction.Order(TextOrder.Spans, ignoresCase), Read(state, first, instruction), Read(state, second, instruction)));
                return true;
            }
            if (ignoresCase)
            {
                CompareSpansIgnoringCase(callee, Read(state, first, instruction), Read(state, second, instruction), instruction, state, ref place);
                return true;
            }
            string targetName = callee.Name switch
            {
                "Equals" => "SequenceEqual",
                "Contains" => "IndexOf",
                _ => callee.Name,
            };
            CilMethod target = FindCharSpanSearch(callee.Assembly, targetName) ?? throw Refuse($"the method {callee.Display}", instruction);
            ModelValue result = Search(target, [Read(state, first, instruction), Read(state, second, instruction)], instruction, ref place);
            Push(state, callee.Name == "Contains"
                ? _values.FromBool(_values.Not(_values.Equal(result, _values.Literal(32, NotFound))))
                : result.Type == ModelType.Bool ? _values.FromBool(result) : result);
            return true;
        }
        if (callee.TypeArguments is [var elemArg] && types.Length >= 3
            && types[^1] is { Kind: CilTypeKind.Generic, Element.Text: EqualityComparer } cmpType
            && cmpType.Arguments[0].SameAs(elemArg)
            && TrySearchElement(elemArg) is not null
            && FindSpanSearchWithoutComparer(callee) is { } noComparer)
        {
            ModelValue comparer = Pop(state, instruction);
            // For texts, the comparer of .NET compares as `StringComparer.Ordinal` does.
            if (comparer != _null && comparer != _comparer && !(comparer == _ordinal && IsString(elemArg))) throw Refuse("a comparer that is not that of .NET", instruction);
            int argCount = types.Length - 1;
            var args = new ModelValue[argCount];
            for (int i = argCount - 1; i >= 0; i--)
            {
                ModelValue raw = Pop(state, instruction);
                args[i] = CodeTypes.ElementOfSpan(types[i]) is not null
                    ? Read(state, SpanOf(raw, state, instruction), instruction)
                    : Narrow(state, raw, elemArg, instruction);
            }
            if (place is null) return false;
            ModelValue result = Search(noComparer, args, instruction, ref place);
            Push(state, result.Type == ModelType.Bool ? _values.FromBool(result) : result);
            return true;
        }
        if (CallOfMemoryTrim(callee, types, returns, instruction, state, ref place) is { } trimmed)
            return trimmed;
        if (CallOfAsciiMemoryInvariant(callee, types, instruction, state, ref place) is { } asciiCased)
            return asciiCased;
        return null;

        static bool IsCharReadOnlySpan(CilType type)
            => CodeTypes.ElementOfSpan(type) is { } elem && elem.Is(PrimitiveTypeCode.Char);
    }

    private static CilMethod? FindSpanSearchWithoutComparer(CilMethod callee)
    {
        CodeAssembly core = callee.Assembly;
        CilType[] wanted = [.. callee.Signature.ParameterTypes.Take(callee.Signature.ParameterTypes.Length - 1)];
        foreach (MethodDefinitionHandle handle in core.Metadata.GetTypeDefinition(callee.DeclaringType).GetMethods())
        {
            MethodDefinition def = core.Metadata.GetMethodDefinition(handle);
            if ((def.Attributes & MethodAttributes.Static) == 0 || core.Metadata.GetString(def.Name) != callee.Name || def.GetGenericParameters().Count != 1) continue;
            var candidate = new CilMethod(core, handle, callee.Context);
            if (candidate.Signature.ParameterTypes.Length != wanted.Length) continue;
            bool match = true;
            for (int i = 0; i < wanted.Length; i++)
                if (!candidate.Signature.ParameterTypes[i].SameAs(wanted[i])) { match = false; break; }
            if (match && SpanSearchModel(candidate) is not null) return candidate;
        }
        return null;
    }

    /// <summary>The method of <c>MemoryExtensions</c> with this name for two spans of characters.</summary>
    private static CilMethod? FindCharSpanSearch(CodeAssembly core, string name)
    {
        if (!core.TryFindType("System.MemoryExtensions", out TypeDefinitionHandle type)) return null;
        CilType charType = core.Types.GetPrimitiveType(PrimitiveTypeCode.Char);
        var context = new CilContext([], [charType]);
        foreach (MethodDefinitionHandle handle in core.Metadata.GetTypeDefinition(type).GetMethods())
        {
            MethodDefinition def = core.Metadata.GetMethodDefinition(handle);
            if ((def.Attributes & MethodAttributes.Static) == 0 || core.Metadata.GetString(def.Name) != name || def.GetGenericParameters().Count != 1) continue;
            var candidate = new CilMethod(core, handle, context);
            if (candidate.Signature.ParameterTypes is [var a, var b]
                && a.Kind == CilTypeKind.Generic && a.Element!.Text == "System.ReadOnlySpan`1" && a.Arguments[0].Is(PrimitiveTypeCode.Char)
                && b.Kind == CilTypeKind.Generic && b.Element!.Text == "System.ReadOnlySpan`1" && b.Arguments[0].Is(PrimitiveTypeCode.Char))
                return candidate;
        }
        return null;
    }

    private bool CopySpan(ModelValue source, ModelValue destination, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        ModelValue srcContent = Read(state, source, instruction), dstContent = Read(state, destination, instruction);
        if (srcContent.Type != dstContent.Type) throw Refuse("a copy into an array of another type", instruction);
        ModelValue srcLen = _values.Length(srcContent);
        ModelValue tooShort = _values.Compare(ModelOperation.UnsignedLess, _values.Length(dstContent), srcLen);
        if (!Fails(tooShort, "System.ArgumentException", ref place)) return false;
        if (place is not null) Write(state, destination, _values.Copy(srcContent, _values.Literal(32, 0), dstContent, _values.Literal(32, 0), srcLen), instruction);
        return true;
    }

    private void TryCopySpan(ModelValue source, ModelValue destination, CilInstruction instruction, CodeState state)
    {
        ModelValue srcContent = Read(state, source, instruction), dstContent = Read(state, destination, instruction);
        if (srcContent.Type != dstContent.Type) throw Refuse("a copy into an array of another type", instruction);
        ModelValue srcLen = _values.Length(srcContent);
        ModelValue fits = _values.Not(_values.Compare(ModelOperation.UnsignedLess, _values.Length(dstContent), srcLen));
        ModelValue copied = _values.Copy(srcContent, _values.Literal(32, 0), dstContent, _values.Literal(32, 0), srcLen);
        Write(state, destination, _values.Select(fits, copied, dstContent), instruction);
        Push(state, _values.FromBool(fits));
    }
}
