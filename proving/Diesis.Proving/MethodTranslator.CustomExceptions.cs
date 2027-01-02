// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <remarks>
/// Exceptions of a program's own types are accepted when their constructor chain (up to <c>System.Exception</c> in the core library) is pure, non-throwing, acyclic, and touches only
/// <c>this</c>, local variables, <c>System.SR</c> message lookups, and non-throwing string helpers. Pure helpers that construct and return an exception (or <c>null</c>) are inlined at
/// their call sites so <c>throw Make(...)</c> and <c>if (Make(...) is { } e) throw e;</c> have exact models, while returning an exception from a modeled method itself stays refused.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Resolved defining assembly and type handle for each exception full name seen in this method.</summary>
    private readonly Dictionary<string, (CodeAssembly Assembly, TypeDefinitionHandle Type)> _exceptionTypes = [];

    /// <summary>One value per exception type name, since a model never distinguishes two instances of the same exception type.</summary>
    private readonly Dictionary<string, ModelValue> _madeExceptions = [];

    /// <summary>Maximum number of factory return leaves expanded at one call site.</summary>
    private const int MostFactoryLeaves = 64;

    /// <summary>Whether a type definition derives from <c>System.Exception</c> in <c>System.Private.CoreLib</c>.</summary>
    internal static bool IsExceptionType(CodeAssembly assembly, TypeDefinitionHandle handle)
    {
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle)>();
        (CodeAssembly currentAsm, TypeDefinitionHandle currentHandle) = (assembly, handle);
        while (seen.Add((currentAsm, currentHandle)))
        {
            if (currentAsm.Name == "System.Private.CoreLib" && currentAsm.NameOf(currentHandle) == "System.Exception")
                return true;
            EntityHandle baseHandle = currentAsm.Metadata.GetTypeDefinition(currentHandle).BaseType;
            if (baseHandle.IsNil || baseHandle.Kind is not (HandleKind.TypeDefinition or HandleKind.TypeReference))
                return false;
            try
            {
                (currentAsm, currentHandle) = currentAsm.Resolve(baseHandle);
            }
            catch (NotModeledException)
            {
                return false;
            }
        }
        return false;
    }

    internal static bool IsExceptionType(CilType type)
    {
        if (type.Kind != CilTypeKind.Named || type.Assembly is null) return false;
        try
        {
            (CodeAssembly asm, TypeDefinitionHandle handle) = type.Assembly.Resolve(type.Handle);
            return IsExceptionType(asm, handle);
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>The name that .NET gives the type of an exception: with a plus before the name of a nested type.</summary>
    private static string ReflectedName(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        TypeDefinitionHandle outer = definition.GetDeclaringType();
        return outer.IsNil ? assembly.NameOf(type) : $"{ReflectedName(assembly, outer)}+{assembly.Metadata.GetString(definition.Name)}";
    }

    /// <summary>
    /// A model knows an exception by its name alone. So a name may stand for one type only: neither for two of different assemblies, nor for one of the program that is named like one of .NET, which
    /// a division or an index throws.
    /// </summary>
    private void NameException(string fullName, (CodeAssembly Assembly, TypeDefinitionHandle Type) type)
    {
        if ((_exceptionTypes.TryGetValue(fullName, out (CodeAssembly Assembly, TypeDefinitionHandle Type) known) && known != type)
            || (type.Assembly.Name != "System.Private.CoreLib" && _assembly.Library.Load("System.Private.CoreLib").TryFindType(fullName, out _)))
            throw Refuse("an exception with the name of another", default);
        _exceptionTypes[fullName] = type;
    }

    private ModelValue MakeExceptionValue(string fullName, (CodeAssembly Assembly, TypeDefinitionHandle Type)? type)
    {
        if (type is { } resolved) NameException(fullName, resolved);
        if (!_madeExceptions.TryGetValue(fullName, out ModelValue? value))
            _madeExceptions.Add(fullName, value = _values.Variable(ModelType.NewException(fullName), null));
        return value;
    }

    /// <summary>Sentinel returned in a <see cref="ReturnStep"/> of an exception-returning helper when it returns <c>null</c>.</summary>
    private ModelValue NullExceptionValue() => _values.Variable(ModelType.NewException(""), null);

    private bool NewException(CilMethod constructor, CilInstruction instruction, CodeState state)
    {
        TypeDefinition def = constructor.Assembly.Metadata.GetTypeDefinition(constructor.DeclaringType);
        if (def.GetGenericParameters().Count > 0 || HasSerializationParameter(constructor))
            throw Refuse("an exception with a type of its own", instruction);
        CilType[] types = [.. constructor.Signature.ParameterTypes];
        var given = new int[types.Length];
        for (int i = types.Length - 1; i >= 0; i--) given[i] = MostOfPart(Pop(state, instruction), types[i]);
        if (!IsPureExceptionConstructor(constructor, given))
            throw Refuse("an exception with a type of its own", instruction);
        RequireRoom(_mostInException <= MostInShort, AnyText, instruction);
        Push(state, MakeExceptionValue(ReflectedName(constructor.Assembly, constructor.DeclaringType), (constructor.Assembly, constructor.DeclaringType)));
        return true;
    }

    private static bool HasSerializationParameter(CilMethod method)
        => method.Signature.ParameterTypes.Any(static p => p.Text == "System.Runtime.Serialization.SerializationInfo");

    // ---- exception factories (throw Make(...)) --------------------------------------------

    /// <summary>
    /// Handles a call to a helper whose return type derives from <c>System.Exception</c>. If the helper is pure and acyclic, its decision tree is spliced into the caller and each
    /// return leaf continues translating the rest of the current block.
    /// </summary>
    private bool TryCallExceptionFactory(CilInstruction instruction, CodeState state, int block, int index, StepPlace place)
    {
        CilMethod callee;
        try
        {
            callee = _constrained is { } type ? CilMethod.ResolveIn(type, _assembly, Token(instruction), _method.Context)
                : CilMethod.Resolve(_assembly, Token(instruction), _method.Context);
            _assembly.Library.LoadedTypes.Require(callee);
        }
        catch (NotModeledException)
        {
            return false;
        }
        if (callee.IsConstructor || !IsExceptionType(callee.Signature.ReturnType)) return false;

        _constrained = null;
        if (instruction.Operation == ILOpCode.Callvirt && callee.IsOverridable) callee = Overriding(callee, instruction, state);

        IReadOnlyList<CodeParameter> parameters = callee.Parameters;
        var given = new ModelValue?[parameters.Count];
        for (int i = given.Length - 1; i >= 0; i--)
        {
            ModelValue argument = Pop(state, instruction);
            if (IsFunction(argument))
            {
                given[i] = Narrow(state, argument, parameters[i].Type, instruction);
                continue;
            }
            given[i] = parameters[i].IsTested ? ToTest(state, argument, parameters[i], instruction) : IsPerhapsNull(parameters[i], argument) ? argument : Taken(i, argument);
        }
        for (int i = 0; i < given.Length; i++)
            if (given[i] is { } argument && IsPerhapsNull(parameters[i], argument) && !IsOptional(parameters[i])) given[i] = Taken(i, argument);

        ModelValue Taken(int number, ModelValue argument)
        {
            if (parameters[number].IsThis && argument.Type.CanBeNull) FollowValue(argument, instruction);
            else if (parameters[number].IsPlace) PlaceOf(argument, instruction);
            return parameters[number].IsPlace ? argument : Narrow(state, argument, parameters[number].Type, instruction);
        }
        if (given.Any(static g => g is not null && IsFunction(g)))
        {
            callee = WithFunctions(callee, given, instruction);
            parameters = callee.Parameters;
        }
        if (IsItself(callee, instruction)) throw Refuse("a recursive method that gives back an exception", instruction);

        if (OnItsClass(callee, given.Length > 0 ? given[0] : null, instruction, state) is { } below)
        {
            callee = below;
            parameters = callee.Parameters;
        }
        MethodModel model = ModelOfOneThatKeepsNothing(callee, instruction);
        if (model.UsesThrowOnlyMessages && !_inThrowOnly) throw Refuse("a message of an exception that is not thrown", instruction);
        // Whoever calls this method has to throw what it gives as well.
        _usedThrowOnlyMessages |= model.UsesThrowOnlyMessages;
        _restsOnInterfaces |= model.SteadyInterfaces.Count > 0;
        AskKeysOf(model, given);
        if (model.Written.Count > 0 || model.WrittenPlaces.Count > 0) throw Refuse("an exception from a method that changes state", instruction);
        RequireRoom(model, instruction);
        foreach (PlacesApart asked in model.Apart) RequireApart(callee, asked, given, state, instruction);

        var arguments = new Dictionary<ModelValue, ModelValue>();
        var handed = new List<ModelType>();
        for (int i = 0; i < given.Length; i++)
        {
            if (parameters[i].IsPlace && given[i] is { } address)
            {
                if (parameters[i] is { IsOnlyWritten: true, IsThis: false }) continue;
                ModelValue there = address.Place is null ? address : Read(state, address, instruction);
                if (parameters[i].IsThis) there = AsBase(there, CodeTypes.OfThis(callee), instruction, handed) ?? throw Refuse("a method of a base class", instruction);
                NoteUse(address, state, instruction);
                if (model.Inputs[i] is { } place1) arguments.Add(place1, there);
            }
            else if (model.Inputs[i] is { } input)
            {
                arguments.Add(input, given[i]!);
            }
        }
        RequireAnswers(model, given, [.. arguments.Values], state, instruction);
        for (int i = 0; i < given.Length; i++)
            if (model.Inputs[i] is { } input && arguments.TryGetValue(input, out ModelValue? argument)) arguments[input] = HandedOver(argument, parameters[i], input.Type, handed, instruction);
        RequireClasses(model, false, handed, instruction);
        if (model.FollowsFields && NullsIn([.. arguments.Values]).Count > 0) throw Refuse("the use of a field that may be null", instruction);
        _followsFields |= model.FollowsFields;

        if (HasLoop(model.Root)) throw Refuse("an exception from a method with a loop", instruction);

        int budget = MostFactoryLeaves;
        (CilInstruction Instruction, CodeState State)? callBefore = _before;
        SpliceFactory(model.Root, model, arguments, state, block, index + 1, place, instruction, callBefore, ref budget);
        return true;
    }

    private void SpliceFactory(
        StepPlace node, MethodModel model, Dictionary<ModelValue, ModelValue> values, CodeState state,
        int block, int nextIndex, StepPlace currentPlace, CilInstruction instruction,
        (CilInstruction Instruction, CodeState State)? callBefore, ref int budget)
    {
        switch (node.Step)
        {
            case ReturnStep ret:
            {
                if (--budget < 0) throw Refuse("an exception from a method with too many branches", instruction);
                CodeState branchState = state.Copy();
                ModelValue pushed = ret.Result is { Type.Kind: ModelTypeKind.Exception, Type.Name.Length: > 0 } ex
                    ? MakeExceptionValue(ex.Type.Name, TryGetExceptionType(model, ex.Type.Name))
                    : _null;
                Push(branchState, pushed);
                if (HasEffect(model)) branchState.Effects++;
                Follow(block, branchState, currentPlace, nextIndex);
                return;
            }
            case ThrowStep fail:
                _ended[instruction.Offset] = _operands;
                _before = callBefore;
                Raise(fail.Exception, currentPlace, fail.Type ?? TryGetExceptionType(model, fail.Exception));
                return;
            case ChoiceStep choice:
            {
                ModelValue cond = Known(_values.Copy(choice.Condition, new Dictionary<ModelValue, ModelValue>(values)), currentPlace);
                if (cond == _values.True)
                {
                    SpliceFactory(choice.First, model, values, state, block, nextIndex, currentPlace, instruction, callBefore, ref budget);
                    return;
                }
                if (cond == _values.False)
                {
                    SpliceFactory(choice.Second, model, values, state, block, nextIndex, currentPlace, instruction, callBefore, ref budget);
                    return;
                }
                StepPlace first = currentPlace.Below(), second = currentPlace.Below();
                currentPlace.Step = new ChoiceStep(cond, first, second);
                SpliceFactory(choice.First, model, new Dictionary<ModelValue, ModelValue>(values), state, block, nextIndex, first, instruction, callBefore, ref budget);
                SpliceFactory(choice.Second, model, new Dictionary<ModelValue, ModelValue>(values), state, block, nextIndex, second, instruction, callBefore, ref budget);
                return;
            }
            case CallStep call:
            {
                if (_handled.Count > 0)
                {
                    if (call.Method is not null)
                    {
                        RequireNothingCaught(ThrownBy(_models(call.Method)), instruction);
                    }
                    else if (call.Function is not null)
                    {
                        RequireNothingCaught(OfCalculations.Select(static name => (name, ((CodeAssembly, TypeDefinitionHandle)?)null)), instruction);
                    }
                }
                var copyMap = new Dictionary<ModelValue, ModelValue>(values);
                ModelValue[] subArgs = [.. call.Arguments.Select(a => _values.Copy(a, copyMap))];
                ModelValue fresh = _values.Variable(call.Result.Type, null);
                StepPlace next = currentPlace.Below();
                currentPlace.Step = new CallStep(call.Method, subArgs, fresh, next) { Function = call.Function };
                var nextValues = new Dictionary<ModelValue, ModelValue>(values) { [call.Result] = fresh };
                SpliceFactory(call.Rest, model, nextValues, state, block, nextIndex, next, instruction, callBefore, ref budget);
                return;
            }
            case JoinStep join:
                SpliceFactory(join.Rest, model, values, state, block, nextIndex, currentPlace, instruction, callBefore, ref budget);
                return;
            case GoStep go:
            {
                var copyMap = new Dictionary<ModelValue, ModelValue>(values);
                var nextValues = new Dictionary<ModelValue, ModelValue>(values);
                for (int i = 0; i < go.Join.Parameters.Count; i++)
                    nextValues[go.Join.Parameters[i]] = _values.Copy(go.Arguments[i], copyMap);
                SpliceFactory(go.Join.Joined, model, nextValues, state, block, nextIndex, currentPlace, instruction, callBefore, ref budget);
                return;
            }
            default:
                throw Refuse("an exception from a method with a loop", instruction);
        }
    }

    private static (CodeAssembly Assembly, TypeDefinitionHandle Type)? TryGetExceptionType(MethodModel model, string name)
        => model.ExceptionTypes is not null && model.ExceptionTypes.TryGetValue(name, out var resolved) ? resolved : null;

    private static bool HasLoop(StepPlace root)
    {
        var open = new Stack<StepPlace>([root]);
        while (open.TryPop(out StepPlace? place))
        {
            if (place.Step is LoopStep) return true;
            foreach (StepPlace next in place.Step.Places) open.Push(next);
        }
        return false;
    }
}
