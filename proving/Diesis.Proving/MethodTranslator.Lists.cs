// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A <c>List&lt;T&gt;</c>, and what an interface such as <c>IReadOnlyList&lt;T&gt;</c> gives to read from, is the array of its elements. The few methods that are modeled have
/// their meaning here and not from their code, since that is about how a list grows. <c>CompiledCodeTests</c> runs each of them beside its model.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>The variables with a part of an object that does not change. They are there so that a method can be called on it.</summary>
    private readonly HashSet<int> _readOnly = [];

    /// <summary>The parts of the code that a <c>finally</c> belongs to, and the variables with the enumerator that is given back there.</summary>
    private readonly List<(int First, int End, int Local)> _regions = [];

    // ---- the finally of a foreach ---------------------------------------------------------

    /// <summary>The variable whose enumerator a <c>finally</c> gives back, or -1 when it does anything else.</summary>
    private int EnumeratorIn(IEnumerable<CilInstruction> handler)
    {
        int local = -1;
        foreach (CilInstruction instruction in handler)
        {
            switch (instruction.Operation)
            {
                case ILOpCode.Nop or ILOpCode.Brfalse or ILOpCode.Brfalse_s or ILOpCode.Constrained or ILOpCode.Endfinally:
                    break;
                case >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3:
                    if (!IsOnly(instruction.Operation - ILOpCode.Ldloc_0)) return -1;
                    break;
                case ILOpCode.Ldloc or ILOpCode.Ldloc_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                    if (!IsOnly((int)instruction.Operand)) return -1;
                    break;
                case ILOpCode.Callvirt:
                    if (Resolve(instruction) is not { TypeName: "System.IDisposable", Name: "Dispose", Assembly.Name: "System.Private.CoreLib" }) return -1;
                    break;
                default:
                    return -1;
            }
        }
        return local;

        bool IsOnly(int number)
        {
            if (local >= 0 && local != number) return false;
            local = number;
            return number < _localTypes.Length && CodeTypes.IsEnumerator(_localTypes[number]);
        }
    }

    /// <summary>What a way out of blocks with a <c>finally</c> does there: the enumerators are not used any more.</summary>
    private void LeaveRegions(CilInstruction leave, CodeState state)
    {
        foreach ((int first, int end, int local) in _regions)
        {
            int from = OriginOf(leave.Offset), to = OriginOf((int)leave.Operand);
            if (from < first || from >= end || (to >= first && to < end)) continue;
            if (state.Locals[local]?.Place is { } place && place.Variable >= FirstMade) state.Variable(place.Variable) = null;
            state.Locals[local] = null;
        }
    }

    // ---- enumerators ----------------------------------------------------------------------

    private ModelValue EnumeratorAt(ModelValue list, ModelValue next, ModelValue isOpen) => _values.Whole(ModelType.Enumerator, [list, next, isOpen]);

    private static IEnumerable<ModelValue> EnumeratorsOf(CodeState state)
        => state.Arguments.Concat(state.Locals).Concat(state.Places).Concat(state.Stack).OfType<ModelValue>().Where(static v => v.Type == ModelType.Enumerator);

    private static ModelPlace ListOf(ModelValue enumerator) => enumerator.Arguments[0].Place!;

    /// <summary>Whether the last step of an enumerator found an element, or it has not made one.</summary>
    private bool IsOpen(ModelValue enumerator, StepPlace place) => Known(_values.Part(enumerator, 2), place) == _values.True;

    // ---- calls ----------------------------------------------------------------------------

    /// <summary>The code reads a field of an object that is a value, or calls a method of it.</summary>
    private void FollowValue(ModelValue value, CilInstruction instruction)
    {
        NotNull(value, instruction);
        _followsFields |= value.Type.CanBeNull && value.Operation != ModelOperation.Variable;
    }

    private CilMethod Resolve(CilInstruction instruction)
    {
        try
        {
            CilMethod called = CilMethod.Resolve(_assembly, Token(instruction), _method.Context);
            _assembly.Library.LoadedTypes.Require(called);
            return called;
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    private CilMethod ResolveForDelegate(CilInstruction instruction)
    {
        // The delegate of a static method of an interface runs that of the type which stands for the type parameter.
        CilType? constrained = _constrained;
        _constrained = null;
        try
        {
            return CilMethod.ResolveForDelegate(constrained, _assembly, Token(instruction), _method.Context);
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    /// <summary>A new list, or a new dictionary: for that, there is no type of its elements.</summary>
    private bool NewList(CilMethod constructor, CilType? listed, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        ModelType element = TypeOf(constructor.Parameters[0].Type, instruction).Element!;
        ModelValue content = _values.EmptyArray(element);
        CilType[] types = [.. constructor.Signature.ParameterTypes];
        // .NET compares texts by the numbers of their characters with `StringComparer.Ordinal`, as it does without a comparer. What tells the two dictionaries apart is the property `Comparer`, which has no model.
        if (listed is null && types is [.., { Kind: CilTypeKind.Generic, Element.Text: EqualityComparer } last])
        {
            ModelValue comparer = Pop(state, instruction);
            if (comparer != _null && !(comparer == _ordinal && IsString(last.Arguments[0]))) throw Refuse($"the method {constructor.Display}", instruction);
            types = types[..^1];
        }
        switch (types)
        {
            case []:
                NeedsNoRoom();
                break;
            case [var only] when only.Is(PrimitiveTypeCode.Int32):
                ModelValue capacity = PopNumber(state, instruction);
                // .NET takes room for as many at once.
                RequireRoom(IsShort(capacity), AnyLength, instruction);
                if (!(capacity.IsLiteral && capacity.Literal <= int.MaxValue)
                    && !Fails(_values.Compare(ModelOperation.SignedLess, capacity, _values.Literal(32, 0)), "System.ArgumentOutOfRangeException", ref place)) return false;
                break;
            case [var only] when listed is not null && CodeTypes.ElementOfList(only) is not null:
                content = Read(state, Pop(state, instruction), instruction);
                if (content.Type.Element != element) throw Refuse("a value of another type than its place", instruction);
                // It gets as long as the other one.
                NeedsNoRoom();
                break;
            default:
                throw Refuse($"the method {constructor.Display}", instruction);
        }
        Make(content, constructor.Parameters[0].Type, instruction, state);
        // One with another comparer got no further than the choices above.
        if (listed is null) _withUsualKeys.Add(PlaceMadeAt(instruction));
        return true;
    }

    /// <summary>A list or dictionary gets another content. It is asked whether there is room, unless whoever changes it says that it gets no longer.</summary>
    private void Change(CodeState state, ModelValue list, ModelValue content, CilInstruction instruction, bool isNoLonger = false)
    {
        if (isNoLonger) NeedsNoRoom();
        else RequireRoomForMore(content, instruction);
        Write(state, list, content, instruction);
    }

    /// <summary>A call of a method of a list or of an enumerator. Null when it is of something else.</summary>
    private bool? CallOfList(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.TypeName == "System.Collections.IEnumerator" && callee.Name == "MoveNext" && callee.Assembly.Name == "System.Private.CoreLib") return MoveNext(instruction, state, place);
        if (callee.IsStatic || callee.Context.OfType.Count == 0) return null;
        CilType type = callee.Parameters[0].Type;
        if (CodeTypes.IsEnumerator(type))
        {
            return callee.Name switch
            {
                "MoveNext" => MoveNext(instruction, state, place),
                "get_Current" => Current(type.Arguments[0], instruction, state, place),
                _ => throw Refuse($"the method {callee.Display}", instruction),
            };
        }
        if (CodeTypes.ElementOfList(type) is not { } listed) return null;

        int count = callee.Signature.ParameterTypes.Length;
        if (state.Stack.Count < count + 1) throw Refuse("an empty stack", instruction);
        ModelValue list = state.Stack[^(count + 1)];
        ModelValue content = Read(state, list, instruction);
        if (content.Type.Kind != ModelTypeKind.Array || content.Type != TypeOf(type, instruction)) throw Refuse("a value of another type than its place", instruction);
        ModelType element = content.Type.Element!;
        if (element.IsReference && callee.Name is "set_Item" or "Clear") throw Refuse("a change in a list of objects that can change", instruction);
        const string outside = "System.ArgumentOutOfRangeException";
        switch (callee.Name)
        {
            case "get_Count":
                Pop(state, instruction);
                Push(state, _values.Length(content));
                return true;
            case "get_Item":
            {
                ModelValue index = PopNumber(state, instruction);
                Pop(state, instruction);
                if (!Fails(_values.Not(_values.InRange(index, content)), outside, ref place)) return false;
                if (element.CanBeNull) PushElement(state, _values.Address(list.Place!.Below(new PlaceStep(0, index))), instruction);
                else Push(state, Widen(_values.Element(content, index), listed, instruction));
                return true;
            }
            case "set_Item":
            {
                ModelValue value = NarrowTo(Pop(state, instruction));
                ModelValue index = PopNumber(state, instruction);
                Pop(state, instruction);
                if (!Fails(_values.Not(_values.InRange(index, content)), outside, ref place)) return false;
                Change(state, list, _values.SetElement(content, index, value), instruction, isNoLonger: true);
                return true;
            }
            case "Add":
            {
                ModelValue value = Pop(state, instruction);
                value = element.IsReference ? GiveAway(value, element, instruction, state) : NarrowTo(value);
                Pop(state, instruction);
                Change(state, list, _values.Push(content, value), instruction);
                return true;
            }
            case "AddRange" when callee.Signature.ParameterTypes is [var only] && CodeTypes.ElementOfList(only) is not null:
            {
                // Also when it is the list itself: what it has now is added.
                ModelValue others = Read(state, Pop(state, instruction), instruction);
                if (others.Type != content.Type) throw Refuse("a value of another type than its place", instruction);
                if (element.IsReference || element.HasReferences) throw Refuse("an array or object that others have in a list or dictionary", instruction);
                Pop(state, instruction);
                Change(state, list, _values.Append(content, others), instruction);
                return true;
            }
            case "Sort" when count == 0 && element.IsFloating:
                Pop(state, instruction);
                Change(state, list, _values.Calculate(RealFunction.Of(element, "sort"), content), instruction, isNoLonger: true);
                return true;
            case "Sort" when count == 0 && OrderOf(listed) is { } order and not (KeyOrder.Double or KeyOrder.Single or KeyOrder.Decimal):
                Pop(state, instruction);
                Change(state, list, _values.Sort(order, false, content, content), instruction, isNoLonger: true);
                return true;
            case "Clear":
                Pop(state, instruction);
                Change(state, list, _values.EmptyArray(element), instruction, isNoLonger: true);
                return true;
            case "Reverse" when count == 0:
                if (element.IsReference || element.HasReferences) throw Refuse("a change in a list of objects that can change", instruction);
                Pop(state, instruction);
                Change(state, list, _values.Reverse(content), instruction, isNoLonger: true);
                return true;
            case "IndexOf" or "LastIndexOf" or "Contains" when count == 1:
            {
                ModelValue wanted = IsString(listed) ? PopText(state, instruction) : NarrowTo(Pop(state, instruction));
                Pop(state, instruction);
                if (place is null) return false;
                ModelValue number = NumberOf(callee.Name == "LastIndexOf" ? "LastIndexOf" : "IndexOf", callee, listed, content, wanted, instruction, ref place);
                Push(state, callee.Name == "Contains" ? _values.FromBool(_values.Not(_values.Equal(number, _values.Literal(32, NotFound)))) : number);
                return true;
            }
            case "ToArray":
                NeedsNoRoom();
                Pop(state, instruction);
                Make(content, callee.Signature.ReturnType, instruction, state);
                NoteExactType(state);
                return true;
            case "GetEnumerator":
            {
                Pop(state, instruction);
                ModelValue enumerator = EnumeratorAt(list, _values.Literal(32, 0), _values.True);
                // That of a list is a struct. Through an interface it is an object.
                if (callee.Signature.ReturnType.IsReference) Make(enumerator, callee.Signature.ReturnType, instruction, state);
                else Push(state, enumerator);
                return true;
            }
            default:
                throw Refuse($"the method {callee.Display}", instruction);
        }

        ModelValue NarrowTo(ModelValue value) => Narrow(state, value, listed, instruction) is var narrow && narrow.Type == element ? narrow : throw Refuse("a value of another type than its place", instruction);
    }

    /// <summary>A call of one of the methods of <c>System.Array</c> that have a model. They are loops with a known meaning. Null when it is of anything else.</summary>
    private bool? CallOfArray(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.TypeName != "System.Array" || callee.Assembly.Name != "System.Private.CoreLib") return null;
        CilType[] types = [.. callee.Signature.ParameterTypes];
        int count = types.Length + (callee.IsStatic ? 0 : 1);
        if (state.Stack.Count < count) throw Refuse("an empty stack", instruction);
        ModelValue first = count > 0 ? state.Stack[^count] : _null;
        const string outside = "System.ArgumentOutOfRangeException";
        switch (callee.Name, types.Length)
        {
            case ("Fill", 2 or 4) when callee.TypeArguments is [var element]:
            {
                (ModelValue? start, ModelValue? many) = types.Length == 4 ? PopPair() : default;
                ModelValue value = Pop(state, instruction);
                ModelValue content = Elements(first);
                value = Narrow(state, value, element, instruction);
                if (value.Type != content.Type.Element) throw Refuse("a value of another type than its place", instruction);
                RequireExactArray(first, content, instruction);
                Pop(state, instruction);
                if (start is null || many is null)
                {
                    Write(state, first, _values.Fill(content, value), instruction);
                    return true;
                }
                ModelValue length = _values.Length(content);
                if (!Fails(_values.Compare(ModelOperation.UnsignedLess, length, start), outside, ref place)) return false;
                if (place is null) return true;
                if (!Fails(_values.Compare(ModelOperation.UnsignedLess, _values.Binary(ModelOperation.Subtract, length, start), many), outside, ref place)) return false;
                if (place is not null) Write(state, first, _values.Copy(_values.Fill(_values.NewArray(value.Type, many), value), _values.Literal(32, 0), content, start, many), instruction);
                return true;
            }
            case ("Clear", 1):
                Pop(state, instruction);
                Write(state, first, _values.Fill(Elements(first), Cleared(Elements(first).Type.Element!, instruction)), instruction);
                return true;
            case ("Clear", 3) when types[1].Is(PrimitiveTypeCode.Int32) && types[2].Is(PrimitiveTypeCode.Int32):
            {
                (ModelValue start, ModelValue many) = PopPair();
                Pop(state, instruction);
                ModelValue content = Elements(first), nothing = Cleared(content.Type.Element!, instruction);
                if (!Fails(_values.Or(_values.Or(IsNegative(start), IsNegative(many)), IsShorter(content, start, many)), "System.IndexOutOfRangeException", ref place)) return false;
                if (place is null) return true;
                bool isAll = start.IsLiteral && start.Literal == 0 && many == _values.Length(content);
                Write(state, first, isAll ? _values.Fill(content, nothing) : _values.Copy(_values.Fill(_values.NewArray(nothing.Type, many), nothing), _values.Literal(32, 0), content, start, many), instruction);
                return true;
            }
            case ("Reverse", 1):
                Pop(state, instruction);
                Write(state, first, _values.Reverse(Elements(first)), instruction);
                return true;
            case ("Reverse", 3):
            {
                (ModelValue start, ModelValue many) = PopPair();
                Pop(state, instruction);
                ModelValue content = Elements(first);
                if (!Fails(_values.Or(IsNegative(start), IsNegative(many)), outside, ref place)) return false;
                if (place is null) return true;
                if (!Fails(IsShorter(content, start, many), "System.ArgumentException", ref place)) return false;
                if (place is null) return true;
                ModelValue part = _values.Copy(content, start, _values.NewArray(content.Type.Element!, many), _values.Literal(32, 0), many);
                Write(state, first, _values.Copy(_values.Reverse(part), _values.Literal(32, 0), content, start, many), instruction);
                return true;
            }
            case ("IndexOf" or "LastIndexOf", 2) when callee.TypeArguments is [var element]:
            {
                ModelValue wanted = Wanted(element);
                Pop(state, instruction);
                ModelValue content = Elements(first);
                if (place is null) return false;
                Push(state, NumberOf(callee.Name, callee, element, content, wanted, instruction, ref place));
                return true;
            }
            case ("IndexOf", 3 or 4) when callee.TypeArguments is [var element]:
            {
                if (place is null) return false;
                ModelValue? told = types.Length == 4 ? PopNumber(state, instruction) : null;
                ModelValue start = PopNumber(state, instruction), wanted = Wanted(element);
                Pop(state, instruction);
                ModelValue content = Elements(first), length = _values.Length(content), rest = _values.Binary(ModelOperation.Subtract, length, start);
                ModelValue isOutside = _values.Compare(ModelOperation.UnsignedLess, length, start);
                if (told is not null) isOutside = _values.Or(isOutside, _values.Compare(ModelOperation.UnsignedLess, rest, told));
                if (!Fails(isOutside, outside, ref place)) return false;
                if (place is null) return true;
                ModelValue many = told ?? rest;
                ModelValue part = _values.Copy(content, start, _values.NewArray(content.Type.Element!, many), _values.Literal(32, 0), many);
                ModelValue number = NumberOf("IndexOf", callee, element, part, wanted, instruction, ref place), none = _values.Literal(32, NotFound);
                Push(state, _values.Select(_values.Equal(number, none), none, _values.Binary(ModelOperation.Add, start, number)));
                return true;
            }
            case ("Copy", 3) when types[2].Is(PrimitiveTypeCode.Int32):
            {
                ModelValue many = PopNumber(state, instruction);
                ModelValue into = Pop(state, instruction);
                Pop(state, instruction);
                return CopyElements(first, _values.Literal(32, 0), into, _values.Literal(32, 0), many, ref place);
            }
            case ("Copy", 5) when types[1].Is(PrimitiveTypeCode.Int32) && types[3].Is(PrimitiveTypeCode.Int32) && types[4].Is(PrimitiveTypeCode.Int32):
            {
                ModelValue many = PopNumber(state, instruction);
                ModelValue at = PopNumber(state, instruction);
                ModelValue into = Pop(state, instruction);
                ModelValue start = PopNumber(state, instruction);
                Pop(state, instruction);
                return CopyElements(first, start, into, at, many, ref place);
            }
            case ("CopyTo", 2) when !callee.IsStatic && types[1].Is(PrimitiveTypeCode.Int32):
            {
                ModelValue at = PopNumber(state, instruction);
                ModelValue into = Pop(state, instruction);
                Pop(state, instruction);
                return CopyElements(first, _values.Literal(32, 0), into, at, _values.Length(Elements(first)), ref place);
            }
            // .NET sorts the bytes of the array as numbers of the type in the call. The compiler takes the type of the elements.
            case ("Sort", 1) when callee.TypeArguments is [var named] && Elements(first).Type.Element != TypeOf(named, instruction):
                throw Refuse("a value of another type than its place", instruction);
            case ("Sort", 1) when callee.TypeArguments is [{ Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Double or PrimitiveTypeCode.Single } element]:
                Pop(state, instruction);
                Write(state, first, _values.Calculate(RealFunction.Of(CodeTypes.Of(element), "sort"), Elements(first)), instruction);
                return true;
            // Of whole numbers, those that are equal are the same, so it does not matter how .NET sorts them.
            case ("Sort", 1) when callee.TypeArguments is [var sorted] && OrderOf(sorted) is { } order and not (KeyOrder.Double or KeyOrder.Single or KeyOrder.Decimal):
                Pop(state, instruction);
                Write(state, first, _values.Sort(order, false, Elements(first), Elements(first)), instruction);
                return true;
            case ("Fill" or "Clear" or "Copy" or "CopyTo" or "Sort" or "IndexOf" or "LastIndexOf", _):
                throw Refuse($"the method {callee.Display}", instruction);
            default:
                return null;
        }

        ModelValue Wanted(CilType element) => IsString(element) ? PopText(state, instruction) : Narrow(state, Pop(state, instruction), element, instruction);

        (ModelValue, ModelValue) PopPair()
        {
            ModelValue many = PopNumber(state, instruction);
            return (PopNumber(state, instruction), many);
        }

        ModelValue Elements(ModelValue array)
        {
            ModelValue content = Read(state, array, instruction);
            if (content.Type.Kind != ModelTypeKind.Array || TypeAt(array, instruction).Kind != CilTypeKind.Array) throw Refuse("an element of something else than an array", instruction);
            if (content.Type.Element!.IsReference || content.Type.HasReferences) throw Refuse("a new array of objects", instruction);
            return content;
        }

        bool CopyElements(ModelValue from, ModelValue start, ModelValue into, ModelValue at, ModelValue many, ref StepPlace? place)
        {
            ModelValue source = Elements(from), content = Elements(into);
            // An int[] can be copied into a long[], and .NET makes longer numbers of them then.
            if (source.Type != content.Type || !TypeAt(from, instruction).Element!.SameAs(TypeAt(into, instruction).Element!)) throw Refuse("a copy into an array of another type", instruction);
            // What one array has fits into itself.
            if (from != into) RequireExactArray(into, content, instruction);
            // .NET is done with the first array before it looks at the place in the second one.
            if (!Fails(_values.Or(IsNegative(many), IsNegative(start)), outside, ref place)) return false;
            ModelValue tooLong = IsShorter(source, start, many), negative = IsNegative(at);
            if (negative != _values.False)
            {
                if (place is null) return true;
                if (!Fails(tooLong, "System.ArgumentException", ref place)) return false;
                if (place is null) return true;
                if (!Fails(negative, outside, ref place)) return false;
                tooLong = _values.False;
            }
            if (place is null) return true;
            if (!Fails(_values.Or(tooLong, IsShorter(content, at, many)), "System.ArgumentException", ref place)) return false;
            // Where both are one array, .NET copies as if it had put the elements aside first.
            if (place is not null) Write(state, into, _values.Copy(source, start, content, at, many), instruction);
            return true;
        }

        ModelValue IsNegative(ModelValue number)
        {
            if (number.Type != ModelType.Bits32) throw Refuse("an index of another size", instruction);
            return (number.IsLiteral && number.Literal <= int.MaxValue) || number.Operation == ModelOperation.Length ? _values.False : _values.Compare(ModelOperation.SignedLess, number, _values.Literal(32, 0));
        }

        // Whether an array ends before a part of it does. Neither number is negative, so their sum is below 2 to the 32nd.
        ModelValue IsShorter(ModelValue array, ModelValue from, ModelValue many)
        {
            ModelValue end = from.IsLiteral && from.Literal == 0 ? many : _values.Binary(ModelOperation.Add, from, many);
            return end == _values.Length(array) ? _values.False : _values.Compare(ModelOperation.UnsignedLess, _values.Length(array), end);
        }
    }

    private bool IsDictionary(CilMethod method, CilInstruction instruction)
    {
        if (method.IsStatic || method.Context.OfType.Count != 2) return false;
        try
        {
            return CodeTypes.PairOfDictionary(method.Parameters[0].Type) is not null;
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    /// <summary>
    /// A call of a method of a dictionary. A model has the pairs that were written, in their order: a dictionary is what these writes have made of an empty one. What is found for a key
    /// depends on the comparer, and behind the interface on a class that can do anything. Null when it is a call of something else.
    /// </summary>
    private bool? CallOfDictionary(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (!IsDictionary(callee, instruction)) return null;
        CilType type = callee.Parameters[0].Type;
        bool isOfInterface = type.Element!.Text != "System.Collections.Generic.Dictionary`2";
        if (callee.Name is not ("set_Item" or "get_Item" or "ContainsKey" or "TryGetValue" or "Add") || (isOfInterface && callee.Name != "set_Item")) throw Refuse($"the method {callee.Display}", instruction);
        (CilType keys, CilType values) = CodeTypes.PairOfDictionary(type)!.Value;
        ModelValue? value = callee.Name is "set_Item" or "Add" or "TryGetValue" ? Pop(state, instruction) : null;
        ModelValue key = Pop(state, instruction);
        ModelValue dictionary = Peek(state, instruction);
        ModelType pair = TypeOf(type, instruction).Element!;
        ModelType kept = pair.Parts[1].Type;
        if (pair.Parts[0].Type == ModelType.Text) key = Key(key);
        else key = Narrow(state, key, keys, instruction);
        // Nobody has an object of a dictionary here that somebody could change, nor null where a class says that there is none.
        if (callee.Name is "get_Item" or "TryGetValue" && (kept.HoldsReference || kept.BeginsWithNull)) throw Refuse("an array or object that is found in a dictionary", instruction);
        if (callee.Name is "set_Item" or "Add") value = kept.IsReference ? GiveAway(value!, kept, instruction, state) : Narrow(state, value!, values, instruction);
        Pop(state, instruction);
        ModelValue content = Read(state, dictionary, instruction);
        if (content.Type != ModelType.ArrayOf(pair)) throw Refuse("a value of another type than its place", instruction);
        // To write a pair, .NET asks the comparer as well, and one of a project can fail or change something.
        AskKeysOf(dictionary);
        if (callee.Name == "set_Item")
        {
            Put();
            return true;
        }

        ModelValue found = _values.Lookup(content, key), isMissing = _values.IsNone(found);
        switch (callee.Name)
        {
            case "Add":
                if (!Fails(_values.Not(isMissing), "System.ArgumentException", ref place)) return false;
                if (place is not null) Put();
                return true;
            case "get_Item":
                if (!Fails(isMissing, "System.Collections.Generic.KeyNotFoundException", ref place)) return false;
                Push(state, Widen(_values.Content(found), values, instruction));
                return true;
            case "TryGetValue":
                if (TypeOf(TypeAt(value!, instruction), instruction) != kept) throw Refuse("a value of another type than its place", instruction);
                // For a key that is not there, C# gives the zero of the type, and so does this.
                Write(state, value!, _values.Content(found), instruction);
                break;
        }
        Push(state, _values.FromBool(_values.Not(isMissing)));
        return true;

        void Put()
        {
            if (value!.Type != kept) throw Refuse("a value of another type than its place", instruction);
            Change(state, dictionary, _values.Push(content, _values.Tuple([key, value])!), instruction);
        }

        // Lean has no text with half of a letter.
        ModelValue Key(ModelValue text) => text.Operation != ModelOperation.Text ? throw Refuse("a key that is no text written in the code", instruction)
            : IsWellFormed(text.Name!) ? _values.Text(ModelType.Text, text.Name!) : throw Refuse("a key with half of a letter", instruction);
    }

    private static bool IsWellFormed(string text)
    {
        for (int i = 0; i < text.Length; i++)
        {
            if (!char.IsSurrogate(text[i])) continue;
            if (i + 1 == text.Length || !char.IsSurrogatePair(text[i], text[i + 1])) return false;
            i++;
        }
        return true;
    }

    /// <summary>
    /// The comparison that .NET has for every type: the compiler uses it in <c>Equals</c> of a record, and generic code does. For a number, a <c>bool</c> or a text it is that of the type itself, and two texts that are null are
    /// equal. A struct or a class that has an <c>Equals</c> for its own type, as every record has, is asked that. For any other class .NET asks whether both are one object, and no model says that.
    /// </summary>
    private bool? CallOfComparer(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.Assembly.Name != "System.Private.CoreLib" || callee.Context.OfType is not [var type] || callee.Assembly.NameOf(callee.DeclaringType) != "System.Collections.Generic.EqualityComparer`1") return null;
        ModelType compared = TypeOf(type, instruction);
        bool isValue = compared.IsBits || compared == ModelType.Bool || compared == ModelType.Decimal || IsString(type);
        CilMethod? own = isValue ? null : OwnEquality(callee.Assembly, compared, type) ?? throw Refuse($"the method {callee.Display}", instruction);
        if (callee.Name == "get_Default")
        {
            Push(state, _comparer);
            return true;
        }
        if (callee.Name != "Equals" || callee.Signature.ParameterTypes.Length != 2) throw Refuse($"the method {callee.Display}", instruction);
        ModelValue b = Compared(), a = Compared();
        if (Pop(state, instruction) != _comparer) throw Refuse("a comparer that is not that of .NET", instruction);
        if (own is null)
        {
            Push(state, _values.FromBool(compared == ModelType.Decimal ? Calculate(compared, "eq", instruction, a, b) : _values.Equal(a, b)));
            return true;
        }

        if (CodeTypes.IsStruct(own.Assembly, own.DeclaringType))
        {
            Make(a, type, instruction, state);
        }
        else
        {
            // With null on one side .NET knows the answer without a call.
            bool isA = Exists(a, state, instruction), isB = Exists(b, state, instruction);
            if (!isA || !isB)
            {
                Push(state, _values.FromBool(_values.Bool(isA == isB)));
                return true;
            }

            // A class below can have another method for the interface, also when this one is not virtual.
            if (ContentOf((a.Place is null ? a : Read(state, a, instruction)).Type) != compared) throw Refuse(AnotherMethod, instruction);
            TakeAsExact(a, compared.Record!, instruction);
            Push(state, a);
        }
        Push(state, b);
        return Call(own, false, instruction, state, ref place, isInstead: true);

        ModelValue Compared() => IsString(type) ? PopText(state, instruction) : own is null || compared.Record!.IsObject == false ? Narrow(state, Pop(state, instruction), type, instruction) : Pop(state, instruction);
    }

    /// <summary>What a struct or a class has for <c>IEquatable</c> of itself. Null when it has nothing, and for every other type.</summary>
    private static CilMethod? OwnEquality(CodeAssembly core, ModelType compared, CilType type)
    {
        if (compared.Record is not { IsInterface: false, Definition: { } from } || !core.TryFindType("System.IEquatable`1", out TypeDefinitionHandle equatable)) return null;
        MethodDefinitionHandle asked = core.Metadata.GetTypeDefinition(equatable).GetMethods().Single();
        return CilMethod.InsteadOf(from.Assembly, from.Type, type.Arguments, new CilMethod(core, asked, new CilContext([type], [])));
    }

    private bool MoveNext(CilInstruction instruction, CodeState state, StepPlace? place)
    {
        ModelValue at = Pop(state, instruction);
        ModelValue enumerator = EnumeratorIn(at, instruction, state);
        if (place is null) return false;
        if (!IsOpen(enumerator, place)) throw Refuse("a step of an enumerator after its end", instruction);
        ModelValue next = _values.Part(enumerator, 1);
        ModelValue isThere = _values.InRange(next, Read(state, enumerator.Arguments[0], instruction));
        state.Variable(at.Place!.Variable) = EnumeratorAt(enumerator.Arguments[0], _values.Binary(ModelOperation.Add, next, _values.Literal(32, 1)), isThere);
        Push(state, _values.FromBool(isThere));
        return true;
    }

    private bool Current(CilType type, CilInstruction instruction, CodeState state, StepPlace? place)
    {
        ModelValue enumerator = EnumeratorIn(Pop(state, instruction), instruction, state);
        if (place is null) return false;
        // The number of the element is the one that the last step looked at.
        if (_values.Part(enumerator, 1) is not { Operation: ModelOperation.Add } next || !IsOpen(enumerator, place)) throw Refuse("the element of an enumerator that may have none", instruction);
        ModelValue element = _values.Element(Read(state, enumerator.Arguments[0], instruction), next.Arguments[0]);
        if (element.Type != TypeOf(type, instruction)) throw Refuse("a value of another type than its place", instruction);
        if (element.Type.CanBeNull) PushElement(state, _values.Address(ListOf(enumerator).Below(new PlaceStep(0, next.Arguments[0]))), instruction);
        else Push(state, Widen(element, type, instruction));
        return true;
    }

    private ModelValue EnumeratorIn(ModelValue at, CilInstruction instruction, CodeState state)
    {
        ModelPlace place = PlaceOf(at, instruction);
        ModelValue? enumerator = place.Path.IsEmpty ? state.Variable(place.Variable) : null;
        return enumerator?.Type == ModelType.Enumerator ? enumerator : throw Refuse("an enumerator that is not known", instruction);
    }
}
