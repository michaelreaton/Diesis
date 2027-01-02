// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What a model says of a call when nobody knows what it does.</summary>
/// <remarks>
/// It says <c>m.unknown</c>: any result, any exception, or no end at all, and a memory of which only that is known which no code can change. The answer is a function of the whole memory and of all that is given to the call. The memory after
/// it is never one that was there before, so nothing says that a second call gives the same.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    /// <param name="name">What the call is named.</param>
    /// <param name="called">The method.</param>
    /// <param name="given">What it is given.</param>
    /// <param name="instruction">Where the call is.</param>
    /// <param name="state">What there is before it.</param>
    /// <param name="at">Where steps are written.</param>
    /// <param name="on">The type that decides which method it is: a type parameter for a static one, or one of a library whose file is not there.</param>
    /// <param name="decidedBy">When only objects decide what the method does that it is given, their numbers among <paramref name="given"/> and their types. Each of these, and whatever stands before it, is one object.</param>
    private void CallUnknown(string name, CilMethod called, MemorySlot[] given, CilInstruction instruction, MemoryState state, ref StepPlace? at, CilType? on = null, (int Index, CilType? Type)[]? decidedBy = null)
    {
        // `new T()` in C# is a call of this method.
        bool isNewOfAny = called is { Name: "CreateInstance", TypeName: "System.Activator", TypeArguments: [{ Kind: CilTypeKind.AnyClass }], Signature.ParameterTypes.Length: 0 };
        bool isNew = instruction.Operation == ILOpCode.Newobj;
        CilType type = isNew ? MemoryCode.TypeOf(called) : called.Signature.ReturnType;
        CilType[] parameters = [.. MemoryCode.ParametersOf(called).Skip(isNew ? 1 : 0).Select(static p => p.Type)];
        // The method of a struct is given the place of it.
        if (on is not null && !called.IsStatic) parameters[0] = _method.Assembly.Types.GetByReferenceType(on);
        if (instruction.Operation == ILOpCode.Callvirt && !called.IsStatic && given[0].Kind == StackKind.Object && !AskForObject(given[0].Single, state, ref at)) return;
        AskForNoCopies(called, given, instruction, state);
        AskForFinished(given, state);
        if (HasTwoHandlers(parameters.Append(type).Where(static t => t.IsPlace || CodeTypes.IsStruct(t)).Select(t => LayoutOf(t, instruction)))) throw Refuse(TwoHandlers, instruction);
        if (ArgumentsOf(parameters, given, instruction, state, ref at) is not { } arguments) return;
        // It may start a thread that does something with whatever it is given, or with what anybody can reach by a static field. A method of .NET has nothing but the first.
        bool calculates = !isNew && !isNewOfAny && OnlyCalculates(called, instruction);
        if (!calculates && (!called.Assembly.IsPartOfDotnet || (!called.IsStatic && !isNew) || !parameters.Append(type).All(t => IsForNobodyElse(t, 0)))) _conditions.Add(ConditionKind.OneThread);
        ModelValue? result = AddCall(called, arguments, LayoutOf(type, instruction), name, instruction, state, ref at, WrittenBy(parameters, arguments, instruction, state), on, calculates, givenTypes: parameters, decidedBy: decidedBy);
        if ((!isNew && !isNewOfAny) || CodeTypes.IsStruct(type)) return;
        // `new` gives an object, and one of exactly this class.
        _new.Add(result!);
        _classesOfValues.TryAdd(result!, type);
    }

    /// <summary>The methods whose address the code of this method takes.</summary>
    private readonly Dictionary<ModelValue, CilMethod> _addressOfCode = [];

    /// <summary>A call by an address that this method has taken itself.</summary>
    private void CallMethodAt(CilMethod called, MemorySlot[] given, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (_code.NameOfUnknown(called) is { } unknown) CallUnknown(unknown, called, given, instruction, state, ref at);
        else CallKnown(called, given, instruction, state, ref at);
    }

    /// <summary>A call of the code at an address. Nobody knows which code that is.</summary>
    private void CallByAddress(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        CodeOrigin origin = _code.OriginOf(instruction);
        CodeAssembly from = origin.Method.Assembly;
        if (CilStack.TokenOf(instruction) is not { Kind: HandleKind.StandaloneSignature } token) throw Refuse("a damaged token", instruction);
        MethodSignature<CilType> signature = from.Metadata.GetStandaloneSignature((StandaloneSignatureHandle)token).DecodeMethodSignature(from.Types, origin.Method.Context);
        Surroundings.Entry? asks = Surroundings.BehindAddressIn(origin.Method);
        if (signature.ParameterTypes.Append(signature.ReturnType).Any(AnyClass.IsIn)) throw Refuse("a call by an address with a type that is not known", instruction);
        if ((!from.Library.IsOfProgram(from) && asks is null) || signature.Header.IsInstance || signature.Header.CallingConvention == SignatureCallingConvention.VarArgs) throw Refuse("a call by an address", instruction);
        MemorySlot address = Pop(state, instruction);
        var given = new MemorySlot[signature.ParameterTypes.Length + 1];
        for (int i = given.Length - 2; i >= 0; i--) given[i] = Pop(state, instruction);
        given[^1] = address;
        if (address.Leaves is [{ } code] && _addressOfCode.TryGetValue(code, out CilMethod? known) && known.IsStatic && known.Signature.ParameterTypes.Select(static p => p.Text).SequenceEqual(signature.ParameterTypes.Select(static p => p.Text)))
        {
            CallMethodAt(known, given[..^1], instruction, state, ref at);
            return;
        }
        if (asks is { Effect: Surroundings.Effect.Number })
        {
            foreach (MemorySlot one in given) Tell(one, instruction, state);
            MemoryLayout returns = LayoutOf(signature.ReturnType, instruction);
            Push(state, OnStack(returns, [_values.Resize(Answer(asks.Asks, state), returns.Leaves[0].Width, signed: false)], instruction));
            return;
        }
        CilType number = from.Types.GetPrimitiveType(PrimitiveTypeCode.IntPtr);
        if (ArgumentsOf([.. signature.ParameterTypes, number], given, instruction, state, ref at) is not { } arguments) return;
        _conditions.Add(ConditionKind.OneThread);
        string name = $"the code at an address, as {NameOf(signature.ReturnType)}({string.Join(", ", signature.ParameterTypes.Select(NameOf))})";
        AddCall(_method, arguments, LayoutOf(signature.ReturnType, instruction), name, instruction, state, ref at);

        string NameOf(CilType type) => type.Is(PrimitiveTypeCode.Void) ? type.Text : from.Library.NameOf(MemoryLayouts.Unmarked(type)) ?? throw Refuse("a type that nobody can tell from others", instruction);
    }

    /// <summary>A condition of a <c>catch</c> that .NET has asked earlier, and that may have changed something. Nobody knows its answer, nor what it did with all that it has in its hands.</summary>
    private void CallCondition(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (!_begin.HasFlag(Beginning.IsTold)) throw new NeedsBegin(Beginning.IsTold);
        CilType[] types = _code.GivenAt(instruction);
        var given = new MemorySlot[types.Length];
        for (int i = given.Length - 1; i >= 0; i--) given[i] = Pop(state, instruction);
        if (ArgumentsOf(types, given, instruction, state, ref at) is not { } arguments) return;
        _conditions.Add(ConditionKind.OneThread);
        AddCall(_method, arguments, LayoutOf(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Boolean), instruction), "the condition of a catch", instruction, state, ref at);
    }

    /// <summary>The types of .NET whose methods work only with the numbers that they are given. None of them keeps anything, asks for the culture or runs other code.</summary>
    private static readonly HashSet<string> s_calculating =
    [
        "System.Math", "System.MathF", "System.Decimal", "System.Double", "System.Single", "System.Half", "System.Int128", "System.UInt128", "System.BitConverter", "System.Convert", "System.TimeSpan", "System.Numerics.BitOperations", "System.Numerics.Complex",
    ];

    /// <summary>Whether a method of .NET only calculates: it gets numbers and gives numbers. It can throw, as a division by zero does, and nobody knows the number, but it changes nothing.</summary>
    private bool OnlyCalculates(CilMethod called, CilInstruction instruction)
    {
        if (!called.Assembly.IsPartOfDotnet) return false;
        string type = called.Assembly.NameOf(called.DeclaringType);
        bool isInstruction = type.StartsWith("System.Runtime.Intrinsics.", StringComparison.Ordinal);
        if (!isInstruction && !s_calculating.Contains(type)) return false;
        // These bring a place into the cache of the processor, and do not even ask whether there is one.
        if (isInstruction && called.Name.StartsWith("Prefetch", StringComparison.Ordinal)) return true;
        // Of its own value, a number of .NET only reads.
        return called.Signature.ParameterTypes.Append(called.Signature.ReturnType).All(IsOfNumbers) && (called.IsStatic || (!isInstruction && called.Name != ".ctor"));

        bool IsOfNumbers(CilType one) => one.Is(PrimitiveTypeCode.Void) || (!one.IsPlace && !one.Text.EndsWith('*') && LayoutOf(one, instruction).Cells.All(static c => c >= 0));
    }

    /// <summary>Ends the way with what nobody knows: the rest of the method cannot be followed from here. It depends on all that the method has in its hands.</summary>
    /// <param name="offset">Where the rest begins.</param>
    /// <param name="why">Why it cannot be followed.</param>
    /// <param name="way">The number of the way when several end at one place. Each can have something else in its hands.</param>
    /// <param name="state">What there is.</param>
    /// <param name="at">Where the way ends.</param>
    private void EndUnknown(int offset, NotModeledException why, int way, MemoryState state, StepPlace at)
    {
        _conditions.Add(ConditionKind.OneThread);
        ModelValue[] given = [state.Memory, .. _names.Values, .. state.Variables.Concat(state.Stack).Where(static s => s is not null).SelectMany(static s => s!.Moved is { } moved ? [.. s.Leaves, moved.From] : s.Leaves).Where(static l => l is not null).Select(static l => l!)];
        ModelValue result = _values.Variable(_result, null), memory = _values.Variable(ModelType.Memory, "m"), exception = _values.Variable(ModelType.Bits64, "e"), after = _values.Variable(ModelType.Memory, "m");
        StepPlace next = at.Below(), failed = at.Below();
        string name = _method.Assembly.Library.NameOf(_method) ?? throw new NotModeledException("a method that nobody can tell from others", _method.Display);
        string from = offset.ToString(CultureInfo.InvariantCulture) + (way == 0 ? "" : $" on way {(way + 1).ToString(CultureInfo.InvariantCulture)}");
        at.Step = new MemoryCallStep(_method, given, result, memory, next, exception, after, failed) { Unknown = $"what {name} does from {from} on, because of {why.Construct}", IsRest = true, Written = null, Origin = new CodeOrigin(_code.Method, offset) };
        next.Step = new ReturnStep(_values.EndValue(_result, _returns.Leaves.Length == 0 ? null : result, WithoutFrame(memory, state)));
        failed.Step = new ReturnStep(_values.EndThrows(_result, exception, WithoutFrame(after, state)));
    }

    /// <summary>Ends all ways that lead to a block where they cannot be brought together.</summary>
    private void EndBefore(int block, List<StepPlace> places, NotModeledException why)
    {
        int way = 0, offset = _blocks.Instructions(block).First().Offset;
        foreach (StepPlace place in places.Distinct())
            if (IsThere(place) && place.Step is MemoryJump jump && jump.Target == block) EndUnknown(offset, why, way++, jump.State, place);
    }

    /// <summary>The objects to which a call gets references with which one can write. .NET never writes to a text behind any other reference.</summary>
    /// <returns>Null when nobody can say which they are: a reference can lead to a place where another one stands.</returns>
    private List<ModelValue>? WrittenBy(CilType[] parameters, List<ModelValue> arguments, CilInstruction instruction, MemoryState state)
    {
        var written = new List<ModelValue>();
        int at = 1;
        foreach (CilType parameter in parameters)
        {
            CilType type = MemoryLayouts.Unmarked(parameter);
            MemoryLayout layout = LayoutOf(type, instruction);
            bool isReference = type.IsPlace || type.Text.EndsWith('*');
            if (isReference && (type.Element is not { } element || (!element.Is(PrimitiveTypeCode.Void) && LayoutOf(element, instruction).HasPlaces))) return null;
            if (type is not { Kind: CilTypeKind.Generic, Text: var text } || !text.StartsWith("System.ReadOnlySpan<", StringComparison.Ordinal))
                for (int i = 0; i < layout.Leaves.Length; i++)
                    if (IsObjectOrCell(layout, i) && IsObjectOrCell(layout, i + 1) && !written.Contains(arguments[at + i])) written.Add(arguments[at + i]);
            at += layout.Leaves.Length;
        }
        // The variables of a method are no text, and neither is an object that was made here as something else.
        written.RemoveAll(o => o.IsLiteral || IsNoText(o, state));
        return written;
    }

    private bool IsNoText(ModelValue number, MemoryState state)
        => (ExactOf(number, state) is { } exact && !exact.Is(PrimitiveTypeCode.String)) || (number.Operation == ModelOperation.Calculate && RealFunction.All[(int)number.Literal].Name == "Dotnet.Memory.top");

    /// <summary>Whether whoever is given a value of a type can do nothing with it on another thread that anybody could see: it has numbers and texts in it, and nothing that has code or that others have as well.</summary>
    private bool IsForNobodyElse(CilType type, int depth)
    {
        type = MemoryLayouts.Unmarked(type);
        if (type.Is(PrimitiveTypeCode.String)) return true;
        if (type.IsPlace || type.Text.EndsWith('*')) return type.Element is { } element && !type.Text.EndsWith('*') && IsForNobodyElse(element, depth + 1);
        MemoryLayout layout = _layouts.Of(type);
        if (layout.IsObject || layout.IsUnknown || depth > 4) return false;
        return layout.Fields.Values.All(f => IsForNobodyElse(f.Layout.Type, depth + 1));
    }
}
