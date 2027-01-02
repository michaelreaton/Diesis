// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Calls: of methods with a model of their own, of constructors, and of methods of .NET that are known here.</summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>A call with what it is given, <c>this</c> first.</summary>
    private sealed record MemoryCall(CilInstruction Instruction, CilMethod Method, MemorySlot[] Given)
    {
        /// <summary>What stands for the type parameters of the method.</summary>
        public CilType TypeArgument => Method.TypeArguments[0];
    }

    private void Call(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        CilMethod called = _code.MethodAt(instruction) ?? throw Refuse("a call of nothing", instruction);
        bool isNew = instruction.Operation == ILOpCode.Newobj;
        if (called.Signature.Header.CallingConvention == SignatureCallingConvention.VarArgs) throw Refuse("a method with a variable number of arguments", instruction);
        var given = new MemorySlot[called.Signature.ParameterTypes.Length + (called.IsStatic || isNew ? 0 : 1)];
        for (int i = given.Length - 1; i >= 0; i--) given[i] = Pop(state, instruction);
        int self = given.Length - called.Signature.ParameterTypes.Length;
        for (int i = self; i < given.Length; i++)
            if (given[i] is { Kind: StackKind.Native, Single: var address } && !(address.IsLiteral && address.Literal == 1) && called.Signature.ParameterTypes[i - self] is var wanted && (wanted.IsPlace || IsPointer(wanted))) given[i] = PointerTo(address, state);
        if (_code.NameOfUnknown(instruction) is { } unknown)
        {
            if (given is [{ Kind: StackKind.Object } on, ..] && ExactOf(on.Single, state) is { } exact && _code.RunsFor(instruction, called, exact) is { } runs)
            {
                // A method of a struct works on what is in the box.
                if (CodeTypes.IsStruct(runs.Assembly, runs.DeclaringType)) given[0] = PlaceAt(on.Single, Number(0), Number(0), LayoutOf(exact, instruction)) with { IsInObject = true };
                if (_code.IsUnknown(runs)) CallUnknown(ProgramBorder.NameOf(runs, isNew: false, isOfAnyClass: false), runs, given, instruction, state, ref at);
                else CallKnown(runs, given, instruction, state, ref at);
            }
            else CallUnknown(unknown, called, given, instruction, state, ref at, _code.DecidesUnknown(instruction));
            return;
        }
        CallKnown(called, given, instruction, state, ref at);
    }

    private void CallKnown(CilMethod called, MemorySlot[] given, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        bool isNew = instruction.Operation == ILOpCode.Newobj;
        // The constructor of `object` does nothing, but with `new` it is an object.
        AskForNoCopies(called, given, instruction, state);
        if (!(isNew && called.TypeName == "System.Object") && MeaningOf(called) is { } meaning)
        {
            // Those of Unsafe work with the reference itself, and ask when they use what stands there.
            if (called.Assembly.NameOf(called.DeclaringType) != "System.Runtime.CompilerServices.Unsafe" || called.Name is "IsNullRef")
            {
                for (int i = 0; i < given.Length; i++)
                {
                    if (Sure(given[i], state, ref at) is not { } sure) return;
                    given[i] = sure;
                }
            }

            if (instruction.Operation == ILOpCode.Callvirt && !called.IsStatic && given[0].Kind == StackKind.Object && !AskForObject(given[0].Single, state, ref at)) return;
            _asking = new MemoryCall(instruction, called, given);
            meaning(this, _asking, state, ref at);
            _asking = null;
            return;
        }
        if (isNew || called.Signature.ReturnType.IsReference) AskForFinished(given, state);
        if (isNew)
        {
            NewObject(new MemoryCall(instruction, called, given), state, ref at);
            return;
        }
        if (instruction.Operation == ILOpCode.Callvirt && !called.IsStatic)
        {
            if (called.IsOverridable) throw new InvalidOperationException("A virtual call was not written as questions for the class.");
            if (given[0].Kind != StackKind.Object) throw Refuse("a value that is no object where one has to be", instruction);
            if (!AskForObject(given[0].Single, state, ref at)) return;
        }
        if (called.IsAbstract) throw Refuse("a call of a method without code", instruction);
        CallMethod(called, given, instruction, state, ref at);
    }

    /// <summary>Writes the call of a method that has a model of its own.</summary>
    private void CallMethod(CilMethod called, MemorySlot[] given, CilInstruction instruction, MemoryState state, ref StepPlace? at, bool wraps = false)
    {
        if (!wraps && ThrownBy(called) is { } thrown)
        {
            Raise(thrown, state, at!);
            at = null;
            return;
        }
        if (ArgumentsOf([.. MemoryCode.ParametersOf(called).Select(static p => p.Type)], given, instruction, state, ref at) is not { } arguments) return;
        ModelValue result = AddCall(called, arguments, LayoutOf(called.Signature.ReturnType, instruction), null, instruction, state, ref at, wraps: wraps);
        if (state.Stack is not [.., { Kind: StackKind.Object, Leaves: [{ } number] } top] || number != result) return;
        NoteClass(result, _method.Assembly.Library.ClassesGiven.GivenBy(called), given, state);
        NoteSealed(top, state);
    }

    /// <summary>The objects that the call is given that is written now.</summary>
    private readonly List<MemorySlot> _givenNow = [];

    /// <summary>What a call is given. It gets the memory as well, but that one only from who writes the call: the characters of a handler become a text in it here.</summary>
    /// <returns>Null when the way ends here.</returns>
    private List<ModelValue>? ArgumentsOf(CilType[] types, MemorySlot[] given, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout[] parameters = [.. types.Select(t => LayoutOf(t, instruction))];
        _givenNow.Clear();
        for (int i = 0; i < given.Length; i++)
        {
            if (For(parameters[i], given[i], state, ref at) is not { } sure) return null;
            given[i] = sure;
            PassOn(sure, parameters[i]);
            if (sure.Kind == StackKind.Object) _givenNow.Add(sure);
        }
        var arguments = new List<ModelValue>();
        for (int i = 0; i < given.Length; i++)
        {
            ModelValue?[] parts = Narrow(given[i], parameters[i], instruction);
            // Who gets a span goes from one element to the next.
            if (parameters[i] is { IsStruct: true, HasPlaces: true } of)
                for (int leaf = 0; leaf + 2 < parts.Length; leaf++)
                    if (of.Cells[of.Leaves[leaf].Cell] == MemoryLayout.PlaceCell && of.Leaves[leaf].Offset == 0 && parts[leaf] is { } on && parts[leaf + 1] is { } cell) AskForRow(on, cell, state);
            arguments.AddRange(Written(parts, state, instruction));
        }
        return arguments;
    }

    /// <summary>Writes a call and goes on behind it.</summary>
    /// <param name="called">The method.</param>
    /// <param name="arguments">What it is given besides the memory.</param>
    /// <param name="returns">What it gives.</param>
    /// <param name="unknown">Its name when nobody knows what it does.</param>
    /// <param name="instruction">Where it is.</param>
    /// <param name="state">What there is before it.</param>
    /// <param name="at">Where steps are written.</param>
    /// <param name="written">For an unknown call, the objects to which it may write even when they are texts. Null for any.</param>
    /// <param name="on">The type parameter that decides which method it is.</param>
    /// <param name="keepsAll">For an unknown call, whether it only calculates.</param>
    /// <param name="wraps">Whether .NET puts an exception that comes out of it into another one.</param>
    /// <param name="givenTypes">The types of what it is given. Null for those of the parameters of the method.</param>
    /// <param name="decidedBy">For an unknown call, which of the parameters decide what it does, when only these do.</param>
    /// <returns>The variable with what it gives.</returns>
    private ModelValue AddCall(CilMethod called, List<ModelValue> arguments, MemoryLayout returns, string? unknown, CilInstruction instruction, MemoryState state, ref StepPlace? at, IReadOnlyList<ModelValue>? written = null, CilType? on = null, bool keepsAll = false, bool wraps = false, IReadOnlyList<CilType>? givenTypes = null, (int Index, CilType? Type)[]? decidedBy = null)
    {
        ModelType type = ResultOf(returns);
        ModelValue result = _values.Variable(type, null), memory = _values.Variable(ModelType.Memory, "m"), exception = _values.Variable(ModelType.Bits64, "e"), after = _values.Variable(ModelType.Memory, "m");
        _exceptions.Add(exception);
        StepPlace next = at!.Below(), failed = at.Below();
        KeepPins(called, arguments, state);
        // One model speaks for all classes that can stand for a type parameter, and is given their names.
        (CilMethod model, IReadOnlyList<CilType> types) = AnyClass.Shared(called);
        if (unknown is null && _method.Arrivals is { } its)
        {
            model = its.With(model);
            types = [.. types, .. its.GivenTo(model, _method)];
        }
        ModelValue[] all = [state.Memory, .. (on is null ? types : types.Prepend(on)).Select(t => NameIn(t, instruction)), .. arguments];
        at.Step = new MemoryCallStep(model, all, result, memory, next, exception, after, failed) { IsForOneClass = _code.IsForOneClass(instruction) || (unknown is null && _code.NameOfUnknown(instruction) is not null), Unknown = unknown, Asks = unknown is null || ProgramBorder.IsOfAnyClass(unknown) ? null : Surroundings.AskedOutside(called), IsNew = unknown is not null && instruction.Operation == ILOpCode.Newobj, Written = written, KeepsAll = keepsAll, IsByAddress = instruction.Operation == ILOpCode.Calli, IsOfNoMethod = instruction.Operation is ILOpCode.Calli or ILOpCode.Ckfinite,
            DecidedBy = decidedBy is null ? null : [.. decidedBy.Select(d => (all.Length - arguments.Count + d.Index, d.Type))], Origin = _code.OriginOf(instruction), Types = types, GivenTypes = givenTypes, ForClass = _code.ClassFor(instruction), ForCode = _code.CodeFor(instruction), Asked = unknown is null || !called.Equals(_code.MethodAt(instruction)) ? null : _code.AskedBefore(instruction) ?? (on is null ? null : new AskedFor(on, [], [])) };
        foreach (MemorySlot one in _givenNow) NoteSeen(at.Step, one, state);
        _givenNow.Clear();
        if (wraps) ThrowAround(exception, after, state, failed);
        else Throw(exception, after, state, failed, isOfCall: true);
        state.GoOnWith(memory);
        at = next;
        // A struct without a field is a value as well.
        if (returns.Type.Is(PrimitiveTypeCode.Void)) return result;
        MemorySlot given = OnStack(returns, returns.Leaves.Length == 1 ? [result] : [.. Enumerable.Range(0, returns.Leaves.Length).Select(i => _values.Part(result, i))], instruction);
        // A method with a model has the condition itself when it gives a struct, or a reference to one, that may lie partly over another one. Of any other method nobody knows that.
        Push(state, unknown is null ? given with { Source = new ValueSource(null, returns), Slot = ReferredBy(returns.Type), IsSlotGiven = true } : given);
        return result;
    }

    private void NewObject(MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CilType type = MemoryCode.TypeOf(call.Method);
        (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, call.Method.Assembly);
        if (CodeTypes.IsDelegate(assembly, handle))
        {
            NewDelegate(type, call, state, ref at);
            return;
        }
        // Of one that leaves the method at once, its class is enough. Its text is for a reader, and .NET may take it from its resources. Some constructors do more than to keep what they are given: that of AggregateException throws when there is no list.
        if (IsExceptionOfNet(type) && IsThrownOut(call) && OnlyKeeps(call.Method, 0))
        {
            Push(state, OnObject(type, AddUnknown(type, call.Instruction, state)));
            return;
        }
        MakeObject(type, assembly, handle, call, state, ref at);
    }

    /// <param name="type">The class.</param>
    /// <param name="assembly">The assembly that has it.</param>
    /// <param name="handle">Its number there.</param>
    /// <param name="call">The constructor, and what it is given.</param>
    /// <param name="state">What there is.</param>
    /// <param name="at">Where steps are written.</param>
    /// <param name="wraps">Whether an exception of the constructor is put into another one.</param>
    private void MakeObject(CilType type, CodeAssembly assembly, TypeDefinitionHandle handle, MemoryCall call, MemoryState state, ref StepPlace? at, bool wraps = false)
    {
        // The runtime makes these itself, with a size that is not in the type.
        if (assembly.Name == "System.Private.CoreLib" && assembly.NameOf(handle) is "System.String" or "System.Array" or "System.Object[]") throw Refuse($"new {type.Text}", call.Instruction);
        // The collector runs it on another thread.
        if (assembly.HasFinalizer(handle)) _conditions.Add(ConditionKind.OneThread);
        ModelValue made = New(state);
        IsOfClass(made, type, state);
        MemoryLayout layout = ObjectLayout(type, call.Instruction);
        ModelValue name = NameIn(type, call.Instruction), cells = _values.Cells(MemoryLayout.TextOf(layout.Cells));
        state.Memory = layout.Begin == 0 ? Of("addObject", state.Memory, name, cells) : Of("addObjectFrom", state.Memory, name, Number(layout.Begin), cells);
        MemorySlot number = OnObject(type, made);
        // The constructor of `object` does nothing.
        if (!(call.Method.Assembly.Name == "System.Private.CoreLib" && call.Method.TypeName == "System.Object")) CallMethod(call.Method, [number, .. call.Given], call.Instruction, state, ref at, wraps);
        if (at is null) return;
        Push(state, number);
    }

    /// <summary>Whether an exception is thrown where it was made, and no block of the method is there to look at it. What it is given has to be texts and numbers, as <see cref="KnowField"/> takes it for granted.</summary>
    private bool IsThrownOut(MemoryCall call)
        => call.Given.Zip(call.Method.Signature.ParameterTypes).All(static g => IsNumber(g.Second) || g.Second.Is(PrimitiveTypeCode.String) || IsNoObject(g.First))
            && _code.Instructions.Exists(i => i.Offset == call.Instruction.Next && i.Operation == ILOpCode.Throw) && !_code.HandlersAt(call.Instruction.Next, isOfCall: false).Any();

    private static bool IsNoObject(MemorySlot given) => given is { Kind: StackKind.Object, Leaves: [{ IsLiteral: true, Literal: var number }] } && number == 0;

    /// <summary>
    /// Before a field of an exception of .NET is used: when nobody knows what is in it, it has something from now on. An exception that another method has thrown, or the runtime, is known by its class only. Its texts and numbers are answers that
    /// nobody knows. No other exception is in it, since one with such a thing has a constructor that is followed.
    /// </summary>
    /// <returns>Whether there is something in the field now.</returns>
    private bool KnowField(ModelValue exception, MemorySlot place, MemoryField field, CilInstruction instruction, MemoryState state)
    {
        MemoryLayout layout = field.Layout;
        bool isText = layout.IsObject && layout.Type.Is(PrimitiveTypeCode.String), isEmpty = layout.IsObject && field.Name is "_innerException" or "_data", isNumber = layout is { IsBytes: true, IsStruct: false, Leaves: [{ Kind: LeafKind.Number, Width: <= 64 }] };
        bool isBytes = layout.IsObject && layout.Type is { Kind: CilTypeKind.Array, Element: { } element } && element.Is(PrimitiveTypeCode.Byte);
        if (!isText && !isEmpty && !isNumber && !isBytes) return false;
        // In its own constructor, all fields are there.
        if (_method is { IsConstructor: true, IsStatic: false } && exception == _this) return true;
        if (Inside(state.Memory, place, layout) == _values.True) return true;
        ModelValue cell = place.Leaves[1]!, content = Number(0);
        if (!isEmpty && instruction.Operation != ILOpCode.Stfld) Tell(exception, state);
        if (isNumber)
        {
            if (instruction.Operation != ILOpCode.Stfld) content = Answer($"the number in the field {field.Name} of an exception", state);
            state.Memory = Of("learnNumber", state.Memory, exception, cell, Number((ulong)layout.Size), LowBits(content, layout.Size));
            return true;
        }
        if (isText && instruction.Operation != ILOpCode.Stfld)
        {
            ModelValue isNull = Says($"whether the field {field.Name} of an exception is null", state);
            content = _values.Select(isNull, Number(0), Of("givenText", state.Memory));
            state.Memory = Of("giveText", state.Memory);
        }
        if (isBytes && instruction.Operation != ILOpCode.Stfld)
        {
            // What the system keeps for its report about the end of a program.
            ModelValue isNull = Says($"whether the field {field.Name} of an exception is null", state), length = Answer($"how long the field {field.Name} of an exception is", state);
            content = _values.Select(isNull, Number(0), AddUnknownBytes(layout.Type, length, instruction, state));
        }
        state.Memory = Of("learnObject", state.Memory, exception, cell, content);
        return true;
    }

    /// <summary>Throws the <c>TargetInvocationException</c> of reflection, which has another exception in it.</summary>
    private void ThrowAround(ModelValue inner, ModelValue memory, MemoryState state, StepPlace at)
    {
        const string Name = "System.Reflection.TargetInvocationException";
        CilType type = CoreType(Name);
        ModelValue made = Of("next", memory);
        int cell = ObjectLayout(type, _now).Fields.Values.Single(static f => f.Name == "_innerException").Cell;
        Throw(made, Of("learnObject", Of("addThrown", memory, NameIn(type, _now)), made, Number((ulong)cell), inner), state, at, type, isOfCall: true);
    }

    private ModelValue LowBits(ModelValue number, int bytes) => bytes == 8 ? number : _values.Resize(_values.Resize(number, 8 * bytes, signed: false), 64, signed: false);

    private MemorySlot OnObject(CilType type, ModelValue number) => new(StackKind.Object, [number]) { Layout = _layouts.Of(type) };

    /// <summary>A new array of bytes, of which nobody knows what stands in it. Its length is the lowest 30 bits of a number.</summary>
    private ModelValue AddUnknownBytes(CilType type, ModelValue length, CilInstruction instruction, MemoryState state)
    {
        ModelValue count = _values.Binary(ModelOperation.And, _values.Resize(length, 32, signed: false), _values.Literal(32, 0x3fffffff)), array = AddArray(type.Element!, count, instruction, state);
        state.Memory = Of("forget", state.Memory, array, Number(0), Number(0), _values.Resize(count, 64, signed: false));
        return array;
    }

    /// <summary>A new object of a class, in which nobody knows what stands.</summary>
    private ModelValue AddUnknown(CilType type, CilInstruction instruction, MemoryState state)
    {
        ModelValue made = New(state);
        IsOfClass(made, type, state);
        state.Memory = Of("addThrown", state.Memory, NameIn(type, instruction));
        return made;
    }

    // ---- exceptions -----------------------------------------------------------------------

    /// <summary>The fields of an exception to which .NET writes when it is thrown.</summary>
    private const string FirstWritten = "_stackTrace", LastWritten = "_xcode";

    /// <summary>The memory after .NET has noted in an exception where it was thrown.</summary>
    private ModelValue Thrown(ModelValue memory, ModelValue exception)
    {
        CodeAssembly core = _method.Assembly.Library.Load("System.Private.CoreLib");
        if (!core.TryFindType("System.Exception", out TypeDefinitionHandle type)) throw new NotModeledException("an exception", _method.Display);
        MemoryField[] fields = [.. _layouts.OfObject(CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, type, 0))).Fields.Values];
        int first = fields.Single(static f => f.Name == FirstWritten).Cell, last = fields.Single(static f => f.Name == LastWritten).Cell;
        return Of("forgetCells", memory, exception, _values.CellNumber((ulong)first, FirstWritten), Number((ulong)(last - first + 1)));
    }

    /// <summary>Whether a type is a class of exceptions that comes with .NET.</summary>
    public static bool IsExceptionOfNet(CilType type)
    {
        if (type.Kind != CilTypeKind.Named) return false;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
        return IsWrittenByRuntime(assembly, handle);
    }

    /// <summary>
    /// Whether the constructor of an exception of .NET only keeps what it is given, and takes a text from the resources at most. That of <c>AggregateException</c> goes through a list, which can be code of the program, and throws when there is
    /// none.
    /// </summary>
    private static bool OnlyKeeps(CilMethod constructor, int depth)
    {
        if (depth > 10 || constructor.Address == 0 || constructor.IsOpen || !constructor.Assembly.IsPartOfDotnet) return false;
        MethodBodyBlock body = constructor.Assembly.BodyAt(constructor.Address);
        return body.ExceptionRegions.Length == 0 && CilCode.Read(body.GetILReader(), constructor.Display).TrueForAll(i => i.Operation switch
        {
            ILOpCode.Nop or ILOpCode.Ret or ILOpCode.Dup or ILOpCode.Pop or ILOpCode.Ldstr or (>= ILOpCode.Ldnull and <= ILOpCode.Ldc_r8) or (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3) or ILOpCode.Ldarg_s or ILOpCode.Ldarg => true,
            // A field of its own.
            ILOpCode.Stfld or ILOpCode.Ldfld => CilStack.TokenOf(i) is { Kind: HandleKind.FieldDefinition } field
                && constructor.Assembly.Metadata.GetFieldDefinition((FieldDefinitionHandle)field).GetDeclaringType() == constructor.DeclaringType,
            ILOpCode.Call => CilMethod.Resolve(constructor.Assembly, CilStack.TokenOf(i), constructor.Context) is var called && called.TypeName switch
            {
                "System.SR" => called.Name.StartsWith("get_", StringComparison.Ordinal),
                "System.Object" => called.Name == ".ctor",
                "System.Exception" when called.Name == "set_HResult" => true,
                // It asks the runtime for the text.
                "System.OutOfMemoryException" or "System.InsufficientMemoryException" when called.Name == "GetDefaultMessage" => true,
                // The code of a property of its own.
                _ => (called.Name == ".ctor" || (called.DeclaringType == constructor.DeclaringType && called.Assembly == constructor.Assembly && !called.IsStatic && called.IsSpecialName)) && OnlyKeeps(called, depth + 1),
            },
            _ => i.IsBranch && i.Operand > i.Offset,
        });
    }

    /// <summary>
    /// The class of the exception when a method of .NET does nothing but to throw one, as in <c>ThrowHelper</c>. What such a method does before that is to make the text of the message.
    /// </summary>
    /// <remarks>A method that the runtime replaces has such code, too, and does something else.</remarks>
    private static CilType? ThrownBy(CilMethod method) => method.Signature.ReturnType.Is(PrimitiveTypeCode.Void) && !MemoryCode.IsReplaced(method) ? ExceptionOf(method, ILOpCode.Throw, 0, null) : null;

    /// <param name="method">The method that throws the exception or makes it.</param>
    /// <param name="end">How its code ends.</param>
    /// <param name="depth">How many methods this one was called by.</param>
    /// <param name="given">For each parameter, whether it is a number or a text. Anything else says itself how it is written into a message, and that can be a method of the program, which can throw another exception. Null for what the types say.</param>
    private static CilType? ExceptionOf(CilMethod method, ILOpCode end, int depth, bool[]? given)
    {
        // What the runtime replaces does something else than its code: that often only throws.
        if (!method.Assembly.IsPartOfDotnet || !method.IsStatic || method.Address == 0 || method.IsOpen || method.IsIntrinsic || depth > 4) return null;
        MethodBodyBlock body = method.Assembly.BodyAt(method.Address);
        if (body.ExceptionRegions.Length > 0) return null;
        CilInstruction[] code = [.. CilCode.Read(body.GetILReader(), method.Display).Where(static i => i.Operation != ILOpCode.Nop)];
        if (code.Length < 2 || code[^1].Operation != end || code[^2].Operation is not (ILOpCode.Newobj or ILOpCode.Call)) return null;
        given ??= [.. method.Signature.ParameterTypes.Select(static p => p.Is(PrimitiveTypeCode.String) || IsNumber(p))];
        var stack = new List<bool>();
        foreach (CilInstruction one in code.AsSpan(..^2))
        {
            switch (one.Operation)
            {
                case (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3) or ILOpCode.Ldarg_s:
                    stack.Add(given[CilStack.ArgumentOf(one)!.Value]);
                    break;
                case ILOpCode.Ldnull or ILOpCode.Ldstr or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8):
                    stack.Add(true);
                    break;
                case ILOpCode.Box:
                    break;
                case ILOpCode.Call when CilMethod.Resolve(method.Assembly, CilStack.TokenOf(one), method.Context) is { Assembly: var home, TypeName: "System.SR" or "System.ThrowHelper", ReturnsText: true } text && home == method.Assembly:
                    if (!Take(text).TrueForAll(static isWritten => isWritten)) return null;
                    stack.Add(true);
                    break;
                default:
                    return null;
            }
        }
        CilMethod last = CilMethod.Resolve(method.Assembly, CilStack.TokenOf(code[^2]), method.Context);
        if (code[^2].Operation == ILOpCode.Call) return ExceptionOf(last, ILOpCode.Ret, depth + 1, [.. Take(last)]);
        CilType type = MemoryCode.TypeOf(last);
        return IsExceptionOfNet(type) && OnlyKeeps(last, 0) ? type : null;

        List<bool> Take(CilMethod called)
        {
            int count = called.Signature.ParameterTypes.Length;
            List<bool> taken = stack[^count..];
            stack.RemoveRange(stack.Count - count, count);
            return taken;
        }
    }

    // ---- what is known here ---------------------------------------------------------------

    private delegate void Meaning(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at);

    /// <summary>Whether a call has a meaning that does not come from the code of the method.</summary>
    public static bool HasMeaning(CilMethod called) => MeaningOf(called) is not null || ThrownBy(called) is not null;

    /// <summary>Whether the meaning of a method that a class can replace is only for an object of exactly the class that the method stands in. A call asks for that class first.</summary>
    public static bool IsForOneClass(CilMethod called) => called is { Assembly.Name: "System.Private.CoreLib", TypeName: ClassOfCultures } || IsOfEncoding(called) || (called.IsOverridable && Surroundings.Of(called) is not null);

    /// <summary>What a method of .NET does that has no code, or that the runtime replaces.</summary>
    private static Meaning? MeaningOf(CilMethod called)
    {
        if (MeaningOfSurroundings(called) is { } asks) return asks;
        if (called.Foreign is { } foreign) return MeaningOfForeign(called, foreign.Library, foreign.Function);
        // Each assembly of .NET has its own.
        if (called is { Assembly.IsPartOfDotnet: true, TypeName: "System.SR", ReturnsText: true, IsStatic: true } && called.Signature.ParameterTypes.All(static p => p.Is(PrimitiveTypeCode.String))) return SomeText;
        if (called is { Assembly.IsPartOfDotnet: true, TypeName: "System.SR", Name: "Format", ReturnsText: true, IsStatic: true, TypeArguments.Count: 0 } && called.Signature.ParameterTypes.All(static p => p.Is(PrimitiveTypeCode.String) || p.Is(PrimitiveTypeCode.Object))) return TextOfMessage;
        if (called is { Assembly.IsPartOfDotnet: true, TypeName: "System.SR", Name: "Format", ReturnsText: true, IsStatic: true } && called.Signature.ParameterTypes is [{ Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.String }, var row] && IsRowOfObjects(row)) return TextOfMessageWithRow;
        // A number as a text depends on the culture, which may be asked for here for the first time. As in a text with holes, it is a text of which nobody says what is in it.
        if (called is { Assembly: { IsPartOfDotnet: true, Name: "System.Runtime.Numerics" }, TypeName: "System.Numerics.BigInteger", Name: "ToString", ReturnsText: true } && called.Signature.ParameterTypes.All(static p => p.Is(PrimitiveTypeCode.String))) return TextOfBigInteger;
        if (called.Assembly.Name != "System.Private.CoreLib") return null;
        int count = called.Signature.ParameterTypes.Length;
        CilType? first = count > 0 ? called.Signature.ParameterTypes[0] : null;
        string type = called.Assembly.NameOf(called.DeclaringType);
        if (type.StartsWith(InstructionsOfX86, StringComparison.Ordinal) && called.IsStatic) return MeaningOfInstruction(called, type[InstructionsOfX86.Length..], count);
        bool isOfVector = type is LongVectors or LongVectors + "`1" || (type.StartsWith(Vectors, StringComparison.Ordinal) && char.IsAsciiDigit(type[Vectors.Length]));
        if (isOfVector && called.IsStatic) return MeaningOfVector(called, type, count);
        if (isOfVector && !called.IsStatic && called.Name == "Equals" && count == 1 && VectorOf(first!) is not null) return EqualVectors;
        return type switch
        {
            "System.Threading.Interlocked" => MeaningOfInterlocked(called, count),
            "System.Threading.Monitor" => MeaningOfMonitor(called, count),
            "System.Threading.ObjectHeader" when called.Name == "TryAcquireThinLock" && count == 2 => TryLock,
            "System.Buffers.SharedArrayPool`1" when called.Name == "Return" => GiveArrayBack,
            "System.Math" or "System.MathF" or "System.Double" or "System.Single" => MeaningOfMath(called),
            "System.BitConverter" => MeaningOfBits(called, count),
            "System.ObjectDisposedException" when called.Name == "ThrowIf" && count == 2 => ThrowIfDisposed,
            "System.Environment" => called.Name switch
            {
                "get_SystemPageSize" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t._values.Calculate(RealFunction.Named("Dotnet.Processor.pageSize"))),
                // Before .NET 11 it stands in no field.
                "get_CurrentManagedThreadId" when called.Address == 0 => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t.Of("threadNumber", s.Memory)),
                "get_TickCount64" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int64, t.Answer("the time in milliseconds", s)),
                "get_TickCount" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t._values.Resize(t.Answer("the time in milliseconds", s), 32, signed: false)),
                _ => null,
            },
            "System.Runtime.InteropServices.Marshal" when called.TypeArguments.Count == 1 => called.Name switch
            {
                "UnsafeAddrOfPinnedArrayElement" => AddressOfElement,
                "SizeOf" when count == 0 && IsSameForSystem(called.TypeArguments[0]) => SizeForSystem,
                _ => null,
            },
            "System.Threading.Thread" => MeaningOfThread(called, count),
            "System.Runtime.DependentHandle" => MeaningOfDependentHandle(called, count),
            "System.AppContext" when called.Name == "TryGetHostPropertyValue" && count == 2 => GiveSetting,
            "System.Activator" when called.Name == "CreateInstance" && count == 0 && called.TypeArguments.Count == 1 => called.TypeArguments[0].Kind == CilTypeKind.AnyClass ? SaysNothing : NewByReflection,
            "System.Delegate" or "System.MulticastDelegate" => MeaningOfDelegate(called, count),
            "System.Exception" when called.Name == "GetClassName" => NameOfClass,
            "System.Exception" => MeaningOfException(called),
            "System.Runtime.InteropServices.GCHandle" => MeaningOfHandle(called, count),
            "System.Runtime.InteropServices.Marshal" when called.Name == "IsPinnable" && count == 1 => IsPinnable,
            "System.Object" => called.Name switch
            {
                ".ctor" => static (MemoryTranslator _, MemoryCall _, MemoryState _, ref StepPlace? _) => { },
                "GetType" => TypeOfObject,
                "ReferenceEquals" => SameObject,
                "MemberwiseClone" when count == 0 => CopyOfObject,
                _ => null,
            },
            "System.Runtime.CompilerServices.Unsafe" => MeaningOfUnsafe(called, count, first),
            "System.Runtime.InteropServices.MemoryMarshal" => called.Name switch
            {
                "GetArrayDataReference" when count == 1 && called.TypeArguments.Count == 1 => FirstElement,
                _ => null,
            },
            "System.Type" or "System.RuntimeType" => MeaningOfType(called, count),
            "System.Reflection.MemberInfo" when called.Name is "get_Name" or "get_DeclaringType" or "get_Module" && !called.IsStatic => MeaningOfType(called, count),
            "System.Reflection.IntrospectionExtensions" when called.Name == "GetTypeInfo" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (t.Fails(t.IsNull(c.Given[0].Single), "System.ArgumentNullException", s, ref at) && t.TypeIn(c, 0, s, ref at) is { } same) Push(s, t.OnObject(t.CoreType(ClassOfTypes), same));
            },
            "System.Runtime.CompilerServices.RuntimeHelpers" => called.Name switch
            {
                // Two objects are one or not, and what their bytes are says nothing about them.
                "IsBitwiseEquatable" when !CodeTypes.IsStruct(called.TypeArguments[0]) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => t.PushBool(s, t._values.False),
                "IsBitwiseEquatable" when IsWholeNumber(called.TypeArguments[0]) || called.TypeArguments[0].Text == "System.Text.Rune" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => t.PushBool(s, t._values.True),
                // A type that says itself when two values are equal is asked.
                "IsBitwiseEquatable" when SaysWhatIsEqual(called.TypeArguments[0], called.Assembly) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => t.PushBool(s, t._values.False),
                "EnumEquals" when called.TypeArguments.Count == 1 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    if (t.Compare(ILOpCode.Ceq, c.Given[0], c.Given[1], c.Instruction, s, ref at) is { } same) t.PushBool(s, same);
                },
                // Whether the compiler knows the value depends on where it puts the method.
                "IsKnownConstant" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, KnownConstants.AreTheSame(t._code.OriginOf(c.Instruction).Method) ? t._values.False : t.Says("whether the compiler knows a value", s)),
                "CreateSpan" when called.TypeArguments.Count == 1 => SpanOfData,
                "InitializeArray" when count == 2 => ArrayOfData,
                "GetHashCode" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t._values.Calculate(RealFunction.Named("Dotnet.identityHash"), c.Given[0].Single)),
                "TryGetHashCode" when count == 1 => HashCodeIfAny,
                "TryEnsureSufficientExecutionStack" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => t.PushBool(s, t.Says(RoomOnStack, s)),
                "EnsureSufficientExecutionStack" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? at) => t.Fails(t._values.Not(t.Says(RoomOnStack, s)), "System.InsufficientExecutionStackException", s, ref at),
                // An array has it, and a text.
                "ObjectHasComponentSize" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    if (t.AskForObject(c.Given[0].Single, s, ref at)) t.PushBool(s, t.HasElements(c.Given[0].Single, s, c.Instruction));
                },
                "IsReferenceOrContainsReferences" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t._values.Bool(t.LayoutOf(c.TypeArgument, c.Instruction).HasReferences)),
                _ => null,
            },
            "System.String" => called.Name switch
            {
                "get_Length" => TextLength,
                "get_Chars" => Character,
                "GetRawStringData" or "GetPinnableReference" => FirstCharacter,
                "Equals" or "StartsWith" or "EndsWith" when count > 1 && called.Signature.ParameterTypes is [.., { Primitive: PrimitiveTypeCode.String }, { Text: "System.StringComparison" }] => CompareTexts,
                "FastAllocateString" when count == 1 => BlankText,
                "op_Equality" or "op_Inequality" or "Equals" => MeaningOfTextEquality(called),
                "Concat" when called.Signature.ParameterTypes.All(static p => p.Is(PrimitiveTypeCode.String)) => JoinTexts,
                "Format" => MeaningOfFormat(called),
                "op_Implicit" when count == 1 && first!.Is(PrimitiveTypeCode.String) => SpanOfText,
                _ => MeaningOfLetters(called, count),
            },
            ClassOfFormattable or ClassThatMakesFormattable or ClassThatMakesFormattable + ".ConcreteFormattableString" => MeaningOfFormattable(called, count),
            Interpolation => MeaningOfHandler(called, count),
            ClassOfEnums => MeaningOfEnum(called, count),
            ClassOfEncodings or ClassOfUtf8 or ClassOfUtf8 + ".UTF8EncodingSealed" or "System.Text.ASCIIEncoding" or "System.Text.ASCIIEncoding.ASCIIEncodingSealed" or "System.Text.Latin1Encoding" or "System.Text.Latin1Encoding.Latin1EncodingSealed" or ClassOfUtf16 => MeaningOfEncoding(called),
            "System.Number" => MeaningOfNumbers(called, count),
            "System.DateTime" or "System.DateTimeOffset" or "System.DateOnly" or "System.TimeOnly" or "System.TimeSpan" => MeaningOfWrittenDate(called, count),
            "System.Convert" or "System.HexConverter" or "System.Buffers.Text.Base64" or "System.Buffers.Text.Base64Url" => MeaningOfBytesAsText(called, count),
            "System.MemoryExtensions" when called.Name == "AsSpan" && count == 1 && first!.Is(PrimitiveTypeCode.String) => SpanOfText,
            "System.Char" or ClassOfLetters => MeaningOfLetters(called, count),
            "System.Globalization.Ordinal" => MeaningOfOrdinal(called, count),
            "System.Globalization.OrdinalCasing" or "System.Globalization.CharUnicodeInfo" => MeaningOfTableOfLetters(called, count),
            ClassOfOrder => MeaningOfOrder(called, count),
            ClassOfBuilders => MeaningOfBuilder(called, count),
            HandlerOfBuilder => MeaningOfBuilderHandler(called),
            "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" => MeaningOfWrittenNumber(called, count),
            "System.Numerics.BitOperations" when called.Name == "Crc32C" && count == 2 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
            {
                MemoryLayout data = t.LayoutOf(c.Method.Signature.ParameterTypes[1], c.Instruction);
                Push(s, StackKind.Int32, t._values.Calculate(RealFunction.Named($"Dotnet.BitOperations.crc32C{data.Leaves[0].Width}"), c.Given[0].Single, t.Narrow(c.Given[1], data, c.Instruction)[0]!));
            },
            "System.Numerics.BitOperations" when first?.Primitive is PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.UInt64 or PrimitiveTypeCode.UIntPtr && count == 1 => called.Name switch
            {
                "PopCount" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushCount("popCount", c, s),
                "LeadingZeroCount" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushCount("leadingZeros", c, s),
                "TrailingZeroCount" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushCount("trailingZeros", c, s),
                "Log2" => Logarithm,
                _ => null,
            },
            "System.Threading.Volatile" => called.Name switch
            {
                "Read" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    t._conditions.Add(ConditionKind.OneThread);
                    t.Load(t.PlaceIn(c, 0), t.LayoutOf(c.Method.Signature.ReturnType, c.Instruction), c.Instruction, s, ref at);
                },
                // In which order other threads see what this one writes.
                "ReadBarrier" or "WriteBarrier" => static (MemoryTranslator t, MemoryCall _, MemoryState _, ref StepPlace? _) => t._conditions.Add(ConditionKind.OneThread),
                "Write" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    t._conditions.Add(ConditionKind.OneThread);
                    t.Store(t.PlaceIn(c, 0), t.LayoutOf(c.Method.Signature.ParameterTypes[1], c.Instruction), c.Given[1], c.Instruction, s, ref at);
                },
                _ => null,
            },
            "System.Buffer" or "System.SpanHelpers" => MeaningOfBuffer(called, count),
            // .NET looks for a few characters in three ways, and takes the quickest one for the lengths. All of them find the same, and this one goes from character to character.
            "System.Buffers.ProbabilisticMap" when called.Name == "ShouldUseSimpleLoop" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => t.PushBool(s, t._values.True),
            "System.Diagnostics.Debugger" when called.Name == "NotifyOfCrossThreadDependency" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                // A debugger is told that this thread waits now for another one, which has the lock.
                if (t._code.OriginOf(c.Instruction).Method is { Assembly.Name: RunMemory.CoreLibrary, TypeName: "System.Threading.Lock", Name: "TryEnterSlow" }) OnlyWithOthers(t, c, s, ref at);
                else t.CallAsItIs(c, s, ref at);
            },
            "System.Threading.Lock" when called.Name == "SignalWaiterIfNecessary" => OnlyWithOthers,
            "System.Span`1" => MeaningOfSpan(called),
            "System.MemoryExtensions" when called.Name == "Overlaps" && count == 2 && called.TypeArguments.Count == 1 && !called.IsOpen && first is { Kind: CilTypeKind.Generic, Element.Text: "System.ReadOnlySpan`1" } && called.Assembly.Library.MemoryLayouts.Of(called.TypeArguments[0]).IsBytes => AreOverEachOther,
            "System.Array" => MeaningOfArray(called, count),
            "System.Runtime.GCSettings" when called.Name == "SetLOHCompactionMode" => Nothing,
            ClassOfCultures or ClassOfNumberFormats or ClassOfDateFormats => MeaningOfCulture(called, count),
            "System.GC" => called.Name switch
            {
                "GetMaxGeneration" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t._values.Calculate(RealFunction.Named("Dotnet.oldestGeneration"))),
                "GetMemoryInfo" when count == 2 => NumbersOfCollector,
                "AllocateUninitializedArray" or "AllocateArray" when count == 2 => NewArrayOfCollector,
                "GetAllocatedBytesForCurrentThread" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int64, t.Answer("how many bytes this thread has allocated", s)),
                "KeepAlive" => Nothing,
                // When the collector ends an object, another thread does it.
                "SuppressFinalize" or "ReRegisterForFinalize" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    t._conditions.Add(ConditionKind.OneThread);
                    t.Fails(t.IsNull(t.ObjectIn(c)), "System.ArgumentNullException", s, ref at);
                },
                _ => null,
            },
            _ => null,
        };
    }

    /// <summary><c>Unsafe.As</c> with two types: the same place, as one of another type.</summary>
    private static void AsOfAnotherType(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout from = t.LayoutOf(call.Method.TypeArguments[0], call.Instruction), to = t.LayoutOf(call.Method.TypeArguments[1], call.Instruction);
        if (!from.CanBeTakenAs(to)) throw t.Refuse(OrderOfNet, call.Instruction);
        // The rest of the model takes the objects in a field for what the field says, so nobody may read or write there an object of another class.
        CilType[] has = [.. from.ObjectTypes], wanted = [.. to.ObjectTypes];
        if (has.Length > 0 && !has.Select(static t => t.Text).Take(wanted.Length).SequenceEqual(wanted.Select(static t => t.Text)))
        {
            if (!from.BeginsWith(to, 0)) throw t.Refuse(AsAnotherClass, call.Instruction);
            Push(state, new MemorySlot(StackKind.Known, []) { Known = new SeenAs(t.PlaceIn(call, 0), from, to, has.Length >= wanted.Length && has.Zip(wanted).All(static t => IsBelow(t.First, t.Second))) });
            return;
        }
        SamePlace(t, call, state, ref at);
    }

    private const string AsAnotherClass = "a reference to an object as one to an object of another class";

    /// <summary>A reference to a place that the code sees as one for objects of another class. A model reads through it and asks then what the objects are, or writes through it what may stand there. Nobody else gets it.</summary>
    /// <param name="Place">The place.</param>
    /// <param name="From">What may stand there.</param>
    /// <param name="To">What the code takes it for.</param>
    /// <param name="IsSure">Whether all that may stand there is what the code takes it for, so that reading needs no question.</param>
    private sealed record SeenAs(MemorySlot Place, MemoryLayout From, MemoryLayout To, bool IsSure);

    /// <summary>Whether two layouts are of one type. Those of arrays and classes are made anew each time.</summary>
    private static bool IsOne(MemoryLayout one, MemoryLayout other) => one == other || CodeLibrary.IsOne(one.Type, other.Type);

    /// <summary>Takes such a reference from the stack, when there is one.</summary>
    private static SeenAs? PopSeenAs(MemoryState state)
    {
        if (state.Stack is not [.., { Known: SeenAs seen }]) return null;
        state.Stack.RemoveAt(state.Stack.Count - 1);
        return seen;
    }

    /// <summary>Reads such a value. .NET does not look whether the objects in it are what they are taken for.</summary>
    private void LoadAsAnother(MemorySlot place, MemoryLayout from, MemoryLayout to, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        AskForNoHandler(from, instruction);
        ModelValue?[] leaves = Read(state, place, from, ref at);
        if (at is null) return;
        leaves = leaves[..to.Leaves.Length];
        if (AskForTypes(leaves, to, instruction, state, ref at)) Push(state, OnStack(to, leaves, instruction));
    }

    /// <summary>Writes an object through such a reference.</summary>
    private void StoreAsAnother(SeenAs seen, MemoryLayout written, MemorySlot value, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (!seen.From.IsObject || !seen.To.IsObject || !IsOne(written, seen.To)) throw Refuse(AsAnotherClass, instruction);
        // The code may have asked for the type before. Here it is asked of the object, since that has to be something that may stand there.
        if (!IsBelow(seen.To.Type, seen.From.Type) && !Require(_values.Or(IsNull(value.Single), IsKind(state, value.Single, seen.From.Type, instruction)), ref at, Lost, state)) return;
        Store(seen.Place, seen.From, value, instruction, state, ref at);
    }

    private const string OrderOfNet = "the place of a struct with references as one of another type, since .NET orders its fields itself";

    /// <summary>What the variable said of the type is not so any more.</summary>
    private static void SamePlace(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
        => Push(state, t.PlaceIn(call, 0) is var place && place.Layout is { } was ? place with { Layout = null, Slot = t.SlotAfter(place, call), IsPinned = place.IsPinned || was.Type.Text.EndsWith('*') } : place with { Slot = t.SlotAfter(place, call) });

    /// <summary>A pointer and a reference to a byte do not say the type of what is there. So it has to be one of which everybody knows what stands first. A span begins with its reference, and a model never reads a number out of that.</summary>
    private void AskForKnownBegin(CilType type, CilInstruction instruction)
    {
        if (!LayoutOf(type, instruction).IsBeginKnown && CodeTypes.ElementOfSpan(type) is null) throw Refuse(OrderOfNet, instruction);
    }

    private static Meaning? MeaningOfUnsafe(CilMethod called, int count, CilType? first)
    {
        bool byBytes = called.Name is "AddByteOffset" or "SubtractByteOffset";
        switch (called.Name)
        {
            // An address that no object has. .NET makes a reference of it that is not null, and nobody may use it.
            case "AsRef" when first is { IsPlace: false }:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    t.AskForKnownBegin(c.TypeArgument, c.Instruction);
                    Push(s, c.Given[0] is { Kind: StackKind.Native, Leaves: [{ IsLiteral: true, Literal: var number }] } && number == 1 ? PlaceAt(t._values.Calculate(RealFunction.Named("Dotnet.dataOf"), t._values.Text(ModelType.Text, "the address 1")), t.Number(0), t.Number(0), null) with { IsPinned = true } : t.PlaceIn(c, 0));
                };
            case "AsPointer":
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    t.AskForKnownBegin(c.TypeArgument, c.Instruction);
                    if (t.AsPointer(t.PlaceIn(c, 0), s, ref at) is { } pointer) Push(s, pointer with { Layout = null });
                };
            case "As" when called.TypeArguments.Count == 2:
                return AsOfAnotherType;
            case "AsRef":
                return SamePlace;
            case "BitCast" when called.TypeArguments.Count == 2:
                return SameBytesAs;
            case "As" when called.TypeArguments.Count == 1:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    ModelValue number = c.Given[0].Kind == StackKind.Object ? c.Given[0].Single : throw t.Refuse("a value that is no object where one has to be", c.Instruction);
                    // What an array has for an interface runs for no other object, and for no array that is not behind this interface.
                    if (c.TypeArgument.Kind == CilTypeKind.Array && t._code.OriginOf(c.Instruction).Method is { Assembly.IsPartOfDotnet: true, TypeName: "System.SZArrayHelper" })
                    {
                        Push(s, t.OnObject(c.TypeArgument, number));
                        return;
                    }
                    ModelValue isOne = CodeTypes.IsStruct(c.TypeArgument) ? t.Of("isOf", WithoutWrites(s.Memory), number, t.NameIn(c.TypeArgument, c.Instruction)) : t.IsKind(s, number, c.TypeArgument, c.Instruction);
                    // .NET does not look. An object of another class would be taken for what it is not.
                    if (t.Require(t._values.Or(t._values.Equal(number, t.Number(0)), isOne), ref at, static (x, _, there) => there.Step = new ReturnStep(x._values.EndLost(x._result)), s)) Push(s, t.OnObject(c.TypeArgument, number));
                };
            case "Add" or "Subtract" or "AddByteOffset" or "SubtractByteOffset" when count == 2 && first!.IsPlace:
                return byBytes
                    ? static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                    {
                        if (t.Moved(t.PlaceIn(c, 0), t.NativeIn(c, 1), c.Method.Name[0] == 'S', s, ref at) is { } moved) Push(s, moved);
                    }
                    : static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.MoveByElements(c, s, ref at);
            case "SizeOf":
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t.BytesOf(c.TypeArgument, c.Instruction));
            case "SkipInit":
                // What was there stays there.
                return static (MemoryTranslator _, MemoryCall _, MemoryState _, ref StepPlace? _) => { };
            case "NullRef":
                return static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, PlaceAt(t.Number(0), t.Number(0), t.Number(0), null));
            case "IsNullRef":
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t._values.Not(t.IsNotZero(t.PlaceIn(c, 0), c.Instruction)));
            case "AreSame":
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushPlacesCompared(ILOpCode.Ceq, c, s, ref at);
            case "IsAddressLessThan":
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushPlacesCompared(ILOpCode.Clt_un, c, s, ref at);
            case "IsAddressLessThanOrEqualTo":
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushPlacesCompared(ILOpCode.Cgt_un, c, s, ref at, isNot: true);
            case "IsAddressGreaterThanOrEqualTo":
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushPlacesCompared(ILOpCode.Clt_un, c, s, ref at, isNot: true);
            case "IsAddressGreaterThan":
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushPlacesCompared(ILOpCode.Cgt_un, c, s, ref at);
            case "ByteOffset":
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    (MemorySlot from, MemorySlot to) = (t.PlaceIn(c, 0), t.PlaceIn(c, 1));
                    // From null it is the address, and nobody knows where an object or a variable stands.
                    if ((IsNull(from) ? t.AddressOf(to, s, ref at) : t.Distance(from, to, s, ref at, t.ArrayOfObjects(c.TypeArgument, c.Instruction))) is { } bytes) Push(s, StackKind.Native, bytes);
                };
            // An aligned address is a promise of the caller. The processor does the same without it.
            case "CopyBlock" or "CopyBlockUnaligned" when count == 3:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.CopyBlock(t.PlaceIn(c, 0), t.PlaceIn(c, 1), c.Given[2].Single, c.Instruction, s, ref at);
            case "InitBlock" or "InitBlockUnaligned" when count == 3:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.FillBlock(t.PlaceIn(c, 0), c.Given[1].Single, c.Given[2].Single, c.Instruction, s, ref at);
            case "ReadUnaligned" or "Read" when count == 1:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    t.AskForKnownBegin(c.TypeArgument, c.Instruction);
                    t.Load(t.PlaceIn(c, 0), t.LayoutOf(c.TypeArgument, c.Instruction), c.Instruction, s, ref at);
                };
            case "WriteUnaligned" or "Write" when count == 2:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    t.AskForKnownBegin(c.TypeArgument, c.Instruction);
                    t.Store(t.PlaceIn(c, 0), t.LayoutOf(c.TypeArgument, c.Instruction), c.Given[1], c.Instruction, s, ref at);
                };
            default:
                return null;
        }
    }

    /// <summary>What still is known of the place behind a reference after <c>Unsafe.As</c> or <c>Unsafe.AsRef</c>.</summary>
    private MemoryLayout? SlotAfter(MemorySlot place, MemoryCall call)
        => IsPointer(place) || place.Slot != LayoutOf(call.Method.TypeArguments[^1], call.Instruction) ? null : place.Slot;

    /// <summary>Whether a reference is null, as far as the code itself says it.</summary>
    private static bool IsNull(MemorySlot place) => place.Variable is null && place.Leaves.All(static l => IsNumber(l!) && l!.Literal == 0);

    private MemorySlot PlaceIn(MemoryCall call, int number)
        => call.Given[number] is { Kind: StackKind.Place } place ? place : throw Refuse("an address as a number", call.Instruction);

    /// <summary>A parameter of the type <c>nint</c>, <c>nuint</c> or <c>int</c>, with 64 bits.</summary>
    private ModelValue NativeIn(MemoryCall call, int number)
        => call.Given[number] is { Kind: StackKind.Int32 or StackKind.Native } value ? _values.Resize(value.Single, 64, signed: true) : throw Refuse("a number of another type than its parameter", call.Instruction);

    /// <summary><c>Unsafe.Add</c>: some elements further on, or back.</summary>
    private void MoveByElements(MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemorySlot place = PlaceIn(call, 0);
        ModelValue by = NativeIn(call, 1);
        bool back = call.Method.Name == "Subtract";
        MemoryLayout element = LayoutOf(call.TypeArgument, call.Instruction);
        if (by.IsLiteral && by.Literal == 0)
        {
            Push(state, place);
            return;
        }
        if (element.IsBytes)
        {
            if (Moved(place, Times(by, (ulong)element.Size), back, state, ref at) is { } moved) Push(state, moved with { Slot = place.Slot == element ? element : null });
            return;
        }
        if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        if (Sure(place, state, ref at) is null) return;
        // No array has 2^31 elements. A number that is much larger could lead around all 2^64 cells to the middle of an element.
        bool isShort = by.IsLiteral ? by.Literal + (1UL << 31) << 64 >> 64 < 1UL << 32 : by.Operation is ModelOperation.SignExtend or ModelOperation.ZeroExtend && by.Arguments[0].Type.Width <= 32;
        if (!isShort && !Require(UnsignedLess(Plus(by, Number(1UL << 31)), Number(1UL << 32)), ref at, Lost, state)) return;
        AskForRow(place.Leaves[0]!, place.Leaves[1]!, state);
        // The cells of an array stand as its elements do. Of the fields of an object, nobody knows which one follows.
        CilType array = _method.Assembly.Types.GetSZArrayType(call.TypeArgument);
        ModelValue name = NameIn(array, call.Instruction);
        int? inRow = CellsInRow(place.Leaves[0]!, array, state);
        // In an array of a derived class they stand in the same way.
        bool canBeOther = CanBeOfDerived(array);
        if (inRow is null && !Require(canBeOther ? IsKind(state, place.Leaves[0]!, array, call.Instruction) : Of("isOf", WithoutWrites(state.Memory), place.Leaves[0]!, name), ref at, Lost, state)) return;
        ModelValue cells = Times(by, (ulong)element.Cells.Length), cell = place.Leaves[1]!;
        if (cell.Operation == ModelOperation.CellNumber) cell = Number((ulong)cell.Literal);
        cell = back ? _values.Binary(ModelOperation.Subtract, cell, cells) : Plus(cell, cells);
        // An element of a variable is there, and nobody has to ask.
        if (cell.IsLiteral && cell.Literal < (ulong)(inRow ?? 0) && cell.Literal % (ulong)element.Cells.Length == 0 && place.Leaves[2]!.IsLiteral && place.Leaves[2]!.Literal == 0) Push(state, PlaceAt(place.Leaves[0]!, cell, place.Leaves[2]!, element) with { IsInObject = place.IsInObject });
        else Push(state, PlaceAt(place.Leaves[0]!, cell, place.Leaves[2]!, null) with { Moved = new PlaceMove(cell, 0, (name, canBeOther ? null : element.Cells.Length)), IsInObject = place.IsInObject });
    }

    /// <summary>How many bytes lie between two places. Of two in different cells it is the difference of their addresses, which nobody knows.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? Distance(MemorySlot from, MemorySlot to, MemoryState state, ref StepPlace? at, ModelValue? objects = null)
    {
        if ((from.Variable ?? to.Variable) is { } variable) throw new NeedsPlace(variable.Variable);
        if (Sure(from, state, ref at) is null || Sure(to, state, ref at) is null) return null;
        if (IsStructBesideField(from, to, state)) throw Refuse("whether a struct and one of its fields stand at the same place", _now);
        ModelValue isKnown = InOneCell(from, to, at), known = Between(to.Leaves[2]!, from.Leaves[2]!);
        if (isKnown == _values.True) return known;
        if (objects is not null)
            (isKnown, known) = (InOneArray(from, to, objects, isKnown, state), Plus(Times(_values.Binary(ModelOperation.Subtract, to.Leaves[1]!, from.Leaves[1]!), 8), known));
        ModelValue others = Between(AddressIn(state, to), AddressIn(state, from));
        state.Memory = Of("askUnless", state.Memory, isKnown);
        return _values.Select(isKnown, known, others);

        ModelValue Between(ModelValue a, ModelValue b)
            => a.IsLiteral && b.IsLiteral ? _values.Literal(64, a.Literal - b.Literal) : b.IsLiteral && b.Literal == 0 ? a : _values.Binary(ModelOperation.Subtract, a, b);
    }

    private void PushPlacesCompared(ILOpCode question, MemoryCall call, MemoryState state, ref StepPlace? at, bool isNot = false)
    {
        CilType? of = call.Method.TypeArguments is [var only] ? only : null;
        if (Compare(question, PlaceIn(call, 0), PlaceIn(call, 1), call.Instruction, state, ref at, of) is { } answer) PushBool(state, isNot ? _values.Not(answer) : answer);
    }

    private static void SameObject(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
        => t.PushBool(state, t.Compare(ILOpCode.Ceq, call.Given[0], call.Given[1], call.Instruction, state, ref at)!);

    // ---- arrays and texts -----------------------------------------------------------------

    private static void FirstElement(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue array = call.Given[0].Kind == StackKind.Object ? call.Given[0].Single : throw t.Refuse("a value that is no object where one has to be", call.Instruction);
        // An empty array has no first element, so nobody knows whether something is there.
        if (t.AskForObject(array, state, ref at)) Push(state, PlaceAt(array, t.Number(0), t.Number(0), null) with { Slot = t.LayoutOf(call.TypeArgument, call.Instruction), IsInObject = true });
    }

    private ModelValue TextIn(MemoryCall call) => call.Given[0].Kind == StackKind.Object ? call.Given[0].Single : throw Refuse("a value that is no object where one has to be", call.Instruction);

    private static void TextLength(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue text = t.TextIn(call);
        if (t.AskForObject(text, state, ref at)) Push(state, StackKind.Int32, t.LengthOf(state, text));
    }

    private static void Character(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue text = t.TextIn(call), index = call.Given[1].Single;
        if (!t.AskForObject(text, state, ref at) || !t.Fails(t._values.Not(t.UnsignedLess(index, t.LengthOf(state, text))), "System.IndexOutOfRangeException", state, ref at)) return;
        MemoryLayout character = t._layouts.Of(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Char));
        t.Load(PlaceAt(text, t.Number(0), t.Times(t._values.Resize(index, 64, signed: false), 2), character), character, call.Instruction, state, ref at);
    }

    private static void FirstCharacter(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue text = t.TextIn(call);
        // Behind the last character stands a zero, so there is always one to read.
        if (t.AskForObject(text, state, ref at)) Push(state, PlaceAt(text, t.Number(0), t.Number(0), null));
    }

    /// <summary>A text of which nobody says what is in it, or whether it is a new one.</summary>
    private static void SomeText(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) => t.PushText(state);

    /// <summary>Writes a call of a method that has a meaning only for some of what it can be given, as if it had none.</summary>
    private void CallAsItIs(MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CodeLibrary library = _method.Assembly.Library;
        if (library.IsOfProgram(_method.Assembly) && (library.IsOfProgram(call.Method.Assembly) ? MemoryCode.HasNoCode(call.Method) : !ProgramBorder.IsKnown(call.Method)))
            CallUnknown(ProgramBorder.NameOf(call.Method, isNew: false, isOfAnyClass: false), call.Method, call.Given, call.Instruction, state, ref at);
        else CallMethod(call.Method, call.Given, call.Instruction, state, ref at);
    }

    /// <summary>The text of a <c>BigInteger</c>. It has null or some numbers in its field, and .NET looks at the last one of them. An unknown format is an exception.</summary>
    private static void TextOfBigInteger(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout layout = t.LayoutOf(MemoryCode.TypeOf(call.Method), call.Instruction);
        if (call.Given.Length > 1 && KnownTextOf(call.Given[1].Single) is not ("X" or "x" or "D" or "R" or "G"))
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        ModelValue?[] parts = t.Read(state, t.PlaceIn(call, 0), layout, ref at);
        if (at is null || parts[^1] is not { } numbers) return;
        if (t.Require(t._values.Or(t.IsNull(numbers), t._values.Not(t._values.Equal(t.LengthOf(state, numbers), t._values.Literal(32, 0)))), ref at, Lost, state)) t.PushText(state);
    }

    /// <summary>The text of a message. It is made of the texts of some objects, and those of .NET itself do nothing else when they are asked for one.</summary>
    private static void TextOfMessage(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        // A class of .NET gives the same text however often it is asked, and all that it can do besides is to throw.
        for (int i = 0; i < call.Given.Length; i++)
        {
            ModelValue part = call.Given[i].Single;
            if (call.Given[i].Kind != StackKind.Object || t.ExactOf(part, state) is not { } exact || t.IsWrittenByNet(part, exact, state) != t._values.False) continue;
            if (t.AskedForText(exact) is not { } asked || !CilMethod.DefinitionOf(exact, t._method.Assembly).Assembly.IsPartOfDotnet || t._code.MethodFor(asked, exact) is not { } runs) continue;
            if (t.AskForText(part, exact, asked, runs, null, t.Number(0), call, state, ref at) is not { } its) return;
            call.Given[i] = t.OnObject(t.TypeOfText, its);
        }
        ModelValue areOfNet = call.Given.Aggregate(t._values.True, (all, part) => t._values.And(all, part.Kind == StackKind.Object ? t.IsWrittenByNet(part.Single, part.Layout?.Type, state) : t._values.False));
        ModelValue? text = t.Either(areOfNet, state, ref at, (MemoryState s, ref StepPlace? _) =>
        {
            t.PushText(s);
            return t.PopObject(s, call.Instruction);
        }, (MemoryState s, ref StepPlace? there) =>
        {
            // Another object says itself how it is written, and that can be a method of the program.
            bool isOfAnyClass = call.Given.Any(part => part.Kind == StackKind.Object && t.ExactOrNull(part.Single, state) is null);
            t.CallUnknown((isOfAnyClass ? "virtual " : "") + ProgramBorder.NameOf(call.Method, isNew: false, isOfAnyClass: false), call.Method, call.Given, call.Instruction, s, ref there, decidedBy: t.AskedForTexts(call.Given, state));
            return there is null ? null : t.PopObject(s, call.Instruction);
        });
        if (text is not null) Push(state, t.OnObject(t.TypeOfText, text));
    }

    /// <summary>The objects that say themselves how they are written. Null when the class of one of them is known: then code runs that is there, and the model does not follow it.</summary>
    private (int Index, CilType? Type)[]? AskedForTexts(MemorySlot[] given, MemoryState state)
    {
        var all = new List<(int Index, CilType? Type)>();
        for (int i = 0; i < given.Length; i++)
        {
            if (given[i].Kind != StackKind.Object) return null;
            ModelValue isOfNet = IsWrittenByNet(given[i].Single, given[i].Layout?.Type, state);
            if (isOfNet == _values.True) continue;
            if (ExactOrNull(given[i].Single, state) is null) all.Add((i, given[i].Layout?.Type));
            else if (isOfNet == _values.False) return null;
        }
        return all.Count == 0 ? null : [.. all];
    }

    /// <summary>The same for objects in an array, when the code says how many they are and all of them are of .NET.</summary>
    private static void TextOfMessageWithRow(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue[]? parts = t.ObjectsIn(call, 1, state, ref at);
        if (at is null) return;
        if (parts is not null && Array.TrueForAll(parts, part => t.IsWrittenByNet(part, null, state) == t._values.True)) t.PushText(state);
        else t.CallAsItIs(call, state, ref at);
    }

    /// <summary>Whether only code of .NET runs when an object is asked for its text, and changes nothing. Null has none.</summary>
    private ModelValue IsWrittenByNet(ModelValue number, CilType? type, MemoryState state)
    {
        if (number.Operation == ModelOperation.Select) return _values.Select(number.Arguments[0], IsWrittenByNet(number.Arguments[1], type, state), IsWrittenByNet(number.Arguments[2], type, state));
        if (IsNumber(number) || type?.Is(PrimitiveTypeCode.String) == true || KnownTextOf(number) is not null) return _values.True;
        if (ExactOrNull(number, state) is not { } known) return type?.Text is ClassOfTypes or "System.Type" ? _values.Or(IsNull(number), IsRuntimeType(number, state)) : _values.False;
        bool asksCulture = CodeTypes.Underlying(known) is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.SByte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64 or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.Single or PrimitiveTypeCode.Double }
            || known.Text is "System.Decimal" or "System.Half" or "System.Int128";
        // How a number below zero is written says the culture of the thread. A date is not among them: a calendar can have none for it.
        if (asksCulture) _conditions.Add(ConditionKind.PlainCulture);
        if (IsNumber(CodeTypes.Underlying(known)) || asksCulture || known.Text is ClassOfTypes or "System.UInt128" or "System.Guid" or "System.TimeSpan" || known.Is(PrimitiveTypeCode.String)) return _values.True;
        // A class that says nothing itself has the name of its type.
        return _values.Bool(AskedForText(known) is { } asked && _code.MethodFor(asked, known) is { TypeName: "System.Object" });
    }

    /// <summary>Such a text for the call that is looked at. It depends on what the call is given.</summary>
    private void PushText(MemoryState state)
    {
        TellCall(state);
        ModelValue number = Of("givenText", state.Memory);
        state.Memory = Of("giveText", state.Memory);
        Push(state, OnObject(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.String), number));
    }

    /// <summary>Whether a struct has <c>IEquatable</c> for itself, and is none of those of which .NET knows that their bytes decide.</summary>
    private static bool SaysWhatIsEqual(CilType type, CodeAssembly core)
        => type.Kind != CilTypeKind.Primitive && CodeTypes.IsStruct(type) && type.Text is not "System.Text.Rune" && MemoryCode.UsualComparersOf(type, core, isForOrder: false) is [{ Class.Element.Text: "System.Collections.Generic.GenericEqualityComparer`1" }];

    /// <summary>Whether two values of a type are equal when their bytes are, and the runtime says so.</summary>
    private static bool IsWholeNumber(CilType type) => type.Kind == CilTypeKind.Primitive && type.Primitive is PrimitiveTypeCode.Char or (>= PrimitiveTypeCode.SByte and <= PrimitiveTypeCode.UInt64) or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr;

    private static bool IsNumber(CilType type) => CodeTypes.Underlying(type).Kind == CilTypeKind.Primitive && CodeTypes.Underlying(type).Primitive is >= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.Double or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr;

    /// <summary>What <c>Type.IsPrimitive</c> says.</summary>
    private static bool IsPrimitive(CilType type) => type.Kind == CilTypeKind.Primitive && type.Primitive is (>= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.Double) or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr;

    private static readonly Meaning Nothing = static (MemoryTranslator _, MemoryCall _, MemoryState _, ref StepPlace? _) => { };

    // ---- bits -----------------------------------------------------------------------------

    private void PushCount(string name, MemoryCall call, MemoryState state)
        => Push(state, StackKind.Int32, _values.Calculate(RealFunction.OfBits(name, call.Given[0].Single.Type.Width), call.Given[0].Single));

    private static void Logarithm(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue number = call.Given[0].Single;
        int width = number.Type.Width;
        // Of zero it is zero, as of one. Its code begins with this, too.
        Push(state, StackKind.Int32, t._values.Binary(ModelOperation.Subtract, t._values.Literal(32, (UInt128)(width - 1)),
            t._values.Calculate(RealFunction.OfBits("leadingZeros", width), t._values.Binary(ModelOperation.Or, number, t._values.Literal(width, 1)))));
    }
}

/// <summary>The methods that the runtime may replace by code of its own, and whose code in the file says what they do.</summary>
internal static class KnownIntrinsics
{
    /// <summary>Whether what the runtime puts in place of a method does the same as its code.</summary>
    public static bool HasOwnCode(CilMethod method)
    {
        if (method.Assembly.Name != "System.Private.CoreLib") return false;
        string type = method.Assembly.NameOf(method.DeclaringType);
        if (type.StartsWith("System.Runtime.Intrinsics.Vector", StringComparison.Ordinal) || type is "System.Numerics.Vector" or "System.Numerics.Vector`1") return IsOfEachProcessor(method, type) || IsOfNoNumber(method);
        // Instructions of another processor. Whether this one has them is written in the code as `false`.
        if (type.StartsWith("System.Runtime.Intrinsics.", StringComparison.Ordinal) && method.Name == "get_IsSupported") return method.Address != 0 && method.Assembly.BodyAt(method.Address).GetILBytes() is [(byte)ILOpCode.Ldc_i4_0, (byte)ILOpCode.Ret];
        return type switch
        {
            // For these the runtime only leaves out what cannot happen.
            "System.Span`1" or "System.ReadOnlySpan`1" => true,
            // It knows the class of what stands in the field.
            "System.Collections.Generic.EqualityComparer`1" or "System.Collections.Generic.Comparer`1" => method.Name == "get_Default",
            "System.MemoryExtensions" => method.Name is "SequenceEqual" or "AsSpan" or "StartsWith" or "EndsWith" or "Equals",
            // With a text of the code, the runtime compares many characters at once.
            "System.String" => method.Name is "StartsWith" or "EndsWith" or "Equals" or "op_Implicit",
            // What an array has for the interfaces of collections. The runtime knows that it is an array.
            "System.SZArrayHelper" => true,
            "System.ArgumentNullException" => method.Name == "ThrowIfNull",
            // The mark of these types is about how they are given to a method. Their methods have marks of their own.
            "System.Int128" or "System.UInt128" => !method.IsIntrinsic,
            "System.Runtime.InteropServices.MemoryMarshal" => method.Name is "GetReference" or "CreateSpan" or "CreateReadOnlySpan" or "Cast" or "AsBytes" or "Read" or "Write",
            "System.Math" or "System.MathF" => method.Name is "MaxMagnitude" or "MinMagnitude" || (method.Name is "Max" or "Min" or "Abs" or "Clamp" && method.Signature.ParameterTypes.All(IsWhole)),
            "System.Double" or "System.Single" => method.Name is "ConvertToInteger" or "MaxMagnitude" or "MaxMagnitudeNumber" or "MaxNumber" or "MinMagnitude" or "MinMagnitudeNumber" or "MinNumber",
            "System.Numerics.BitOperations" => method.Name is "RotateLeft" or "RotateRight" or "IsPow2" && method.Signature.ParameterTypes.All(IsWhole),
            "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" => method.Name is "RotateLeft" or "RotateRight" or "LeadingZeroCount" or "TrailingZeroCount" or "PopCount" or "Log2",
            "System.Buffers.Binary.BinaryPrimitives" => method.Name == "ReverseEndianness",
            "System.Threading.Thread" => method.Name is "get_CurrentThread" or "get_ManagedThreadId",
            // Only where a method waits for a task does the runtime do something else for these, so that it can go on at once.
            "System.Threading.Tasks.Task" or "System.Threading.Tasks.Task`1" or "System.Threading.Tasks.ValueTask" or "System.Threading.Tasks.ValueTask`1" => method.Name is "ConfigureAwait" or "FromResult" or "get_CompletedTask" or "AsTask" or ".ctor",
            _ => false,
        };
    }

    /// <summary>
    /// Whether a method of a vector does the same on each processor. Its code is what .NET does where the processor has no such instruction, and holds for the others as well. Where the processor decides about the result, its name says so. And of
    /// a <c>Vector&lt;T&gt;</c> with real numbers, the code takes one lane after the other into a sum, and an instruction takes them in pairs.
    /// What a vector has for an interface is a call of the method with its name, or of the two halves.
    /// </summary>
    private static bool IsOfEachProcessor(CilMethod method, string type)
        => (!method.Name.EndsWith("Estimate", StringComparison.Ordinal) && !method.Name.EndsWith("Native", StringComparison.Ordinal) || method.Name == "ClampNative" || method.Name.Contains(".ISimdVector<", StringComparison.Ordinal))
            && !(type == "System.Numerics.Vector" && method.Name is "Sum" or "Dot" && !method.TypeArguments.All(IsWhole));

    /// <summary>Whether a method is for vectors of something that is no number. No processor has an instruction for that, and the code of the method throws.</summary>
    public static bool IsOfNoNumber(CilMethod method) => method.Context.OfType.Concat(method.TypeArguments).Any(static t => !IsWhole(t) && !t.Is(PrimitiveTypeCode.Single) && !t.Is(PrimitiveTypeCode.Double));

    private static bool IsWhole(CilType type) => type.Kind == CilTypeKind.Primitive && type.Primitive is (>= PrimitiveTypeCode.SByte and <= PrimitiveTypeCode.UInt64) or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr;
}
