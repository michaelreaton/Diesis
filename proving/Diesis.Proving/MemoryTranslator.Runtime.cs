// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What the runtime keeps for the program: delegates, locks, tables in the file, memory on the stack and pools of arrays.</summary>
internal sealed partial class MemoryTranslator
{
    // ---- delegates ------------------------------------------------------------------------

    private void NewDelegate(CilType type, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (call.Given is [{ Kind: StackKind.Object } self, { Known: VirtualCode code }] && self.Single == code.Object)
        {
            ModelValue method = Of("virtualCode", WithoutWrites(state.Memory), self.Single, NameIn(code.Method, call.Instruction));
            _notes.Virtual.TryAdd(method, new VirtualCodeNote(code.Method, code.Origin, code.Asked));
            Make(self, method, null);
            return;
        }
        if (call.Given is not [{ Kind: StackKind.Object } target, { Known: CilMethod runs }]) throw Refuse("a delegate of a method that is not known", call.Instruction);
        // C# makes of an extension method a delegate that has the first argument. Which of the two it is, the numbers of their parameters say.
        if (runs.IsStatic && !(target.Single.IsLiteral && target.Single.Literal == 0) && !HasFirstArgument(runs, call.Method)) throw Refuse("a delegate that has the first argument of its method", call.Instruction);
        if (!runs.IsStatic && !Fails(IsNull(target.Single), "System.ArgumentException", state, ref at)) return;
        Make(target, NameIn(runs, call.Instruction), runs);

        void Make(MemorySlot on, ModelValue method, CilMethod? known)
        {
            ModelValue made = New(state);
            IsOfClass(made, type, state, known);
            state.Memory = Of("addDelegate", state.Memory, NameIn(type, call.Instruction), on.Single, method);
            Push(state, OnObject(type, made));
        }
    }

    /// <summary>Whether a delegate has the first argument of a static method itself.</summary>
    private static bool HasFirstArgument(CilMethod method, CilMethod constructor)
        // When the type of the delegate is in a library whose file is not there, nobody here calls it, and C# gives no object that would be left over.
        => MemoryCode.HasFirstArgument(method, MemoryCode.ParametersOfDelegate(constructor) ?? method.Signature.ParameterTypes.Length - 1);

    /// <summary>What <c>ldvirtftn</c> gives: the method that an object has for a virtual one.</summary>
    /// <param name="Method">The virtual method.</param>
    /// <param name="Object">The object.</param>
    /// <param name="Origin">Where it is taken.</param>
    /// <param name="Asked">What was asked for before.</param>
    private sealed record VirtualCode(CilMethod Method, ModelValue Object, CodeOrigin Origin, AskedFor? Asked);

    /// <summary>Whether a delegate calls a method. Nothing changes a delegate, so it does not matter what was written before.</summary>
    private ModelValue IsCode(ModelValue @delegate, CilMethod method, CilInstruction instruction, MemoryState state)
        => state.Classes.TryGetValue(@delegate, out KnownClass? known) && known.Runs is { } runs ? AreOne(runs, method) : Of("isCode", WithoutWrites(state.Memory), @delegate, NameIn(method, instruction));


    // ---- static constructors --------------------------------------------------------------

    /// <summary>The methods whose code was followed: this one and those that are put in.</summary>
    private readonly HashSet<CilMethod> _begun = [];

    /// <summary>The types whose static constructor has to have ended. See <see cref="AnyClass.ForAll"/>.</summary>
    private readonly SortedSet<string> _started = new(StringComparer.Ordinal);

    /// <summary>A call of a method can be the first use of its type.</summary>
    private void Begin(CilMethod method)
    {
        if (_begun.Add(method) && MethodTranslator.MayRunStaticConstructor(method)) Start(method.Assembly, method.DeclaringType, MemoryCode.TypeOf(method));
    }

    /// <summary>Notes a type whose static constructor has to have run, unless its code tells that it ends and that nobody can see when it runs. Those of .NET itself end.</summary>
    private void Start(CodeAssembly assembly, TypeDefinitionHandle handle, CilType type)
    {
        if (assembly.IsPartOfDotnet || _started.Contains(AnyClass.ForAll(type.Text)) || !MethodTranslator.HasStaticConstructor(assembly, assembly.Metadata.GetTypeDefinition(handle))) return;
        // While the constructor itself runs, nobody runs it again.
        if (_method.IsStaticConstructor && _method.Assembly == assembly && _method.DeclaringType == handle) return;
        try
        {
            assembly.Library.StaticFields.RequireNoEffect(assembly, handle, CodeModels.ModelOf);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            _started.Add(AnyClass.ForAll(type.Text));
        }
    }

    // ---- locks ----------------------------------------------------------------------------

    private static Meaning? MeaningOfMonitor(CilMethod called, int count) => (called.Name, count) switch
    {
        ("Enter", 1 or 2) => EnterLock,
        ("Exit", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForLock(c, s, ref at)) s.Memory = t.Of("exit", s.Memory, c.Given[0].Single);
        },
        // What the methods with this name do in the end. The first one gives yes or no, the other one the number of "entered".
        ("TryEnter_FastPath", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
        {
            t.TakeFreeLock(t.ObjectIn(c), s);
            t.PushBool(s, t._values.True);
        },
        ("TryEnter_FastPath_WithTimeout", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
        {
            t.TakeFreeLock(t.ObjectIn(c), s);
            Push(s, StackKind.Int32, t._values.Literal(32, 1));
        },
        // Somebody who waits is another thread.
        ("Pulse" or "PulseAll", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.AskForLock(c, s, ref at),
        ("Wait", _) => SaysNothing,
        ("IsEntered", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            t._conditions.Add(ConditionKind.OneThread);
            if (t.Fails(t.IsNull(t.ObjectIn(c)), "System.ArgumentNullException", s, ref at)) t.PushBool(s, t.Of("isEntered", s.Memory, c.Given[0].Single));
        },
        _ => null,
    };

    private ModelValue ObjectIn(MemoryCall call, int number = 0) => call.Given[number].Kind == StackKind.Object ? call.Given[number].Single : throw Refuse("a value that is no object where one has to be", call.Instruction);

    /// <summary>The same as <c>TryEnter</c> since .NET 11.</summary>
    private static void TryLock(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue on = t.ObjectIn(call);
        if (!t.Fails(t.IsNull(on), "System.ArgumentNullException", state, ref at)) return;
        t.TakeFreeLock(on, state);
        t.PushBool(state, t._values.True);
    }

    private void TakeFreeLock(ModelValue on, MemoryState state)
    {
        _conditions.Add(ConditionKind.OneThread);
        state.Memory = Of("enter", state.Memory, on);
    }

    /// <summary>With no other thread, a lock is free or this thread has it.</summary>
    private static void EnterLock(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        t._conditions.Add(ConditionKind.OneThread);
        ModelValue on = t.ObjectIn(call);
        MemoryLayout answer = t._layouts.Of(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Boolean));
        if (call.Given.Length == 2)
        {
            ModelValue taken = t.Read(state, t.PlaceIn(call, 1), answer, ref at)[0]!;
            if (at is null || !t.Fails(t._values.Not(t._values.Equal(taken, t._values.Literal(8, 0))), "System.ArgumentException", state, ref at)) return;
        }
        if (!t.Fails(t.IsNull(on), "System.ArgumentNullException", state, ref at)) return;
        state.Memory = t.Of("enter", state.Memory, on);
        if (call.Given.Length == 2) t.Write(state, t.PlaceIn(call, 1), answer, [t._values.Literal(8, 1)], ValueSource.Own, call.Instruction, ref at);
    }

    /// <summary>The object whose lock .NET takes before the first instruction of the method. Null when it takes none.</summary>
    private ModelValue? _lock;

    /// <summary>What .NET does before the first instruction of a method with <c>[MethodImpl(MethodImplOptions.Synchronized)]</c>. It takes the lock of <c>this</c>, or that of the type.</summary>
    /// <param name="self">The object that the method is given, or null for a static method.</param>
    /// <param name="state">What there is.</param>
    /// <param name="at">Where steps are written.</param>
    private void TakeOwnLock(ModelValue? self, MemoryState state, ref StepPlace at)
    {
        if (!MemoryCode.TakesLock(_method)) return;
        _conditions.Add(ConditionKind.OneThread);
        _lock = self ?? ObjectOfType(MemoryCode.TypeOf(_method), _code.Instructions[0]);
        if (self is not null) EndUnless(_values.Not(IsNull(self)), "System.ArgumentNullException", state, ref at);
        state.Memory = Of("enter", state.Memory, _lock);
    }

    /// <summary>Leaves this lock at the end. When somebody has left it already, .NET throws an exception instead of the result, or of the exception that ends the method.</summary>
    private void LeaveOwnLock(MemoryState state, ref StepPlace at)
    {
        if (_lock is null) return;
        EndUnless(Of("isEntered", state.Memory, _lock), "System.Threading.SynchronizationLockException", state, ref at);
        state.Memory = Of("exit", state.Memory, _lock);
    }

    /// <summary>Goes on where a condition holds, and ends the method with an exception where it does not. No <c>catch</c> of the method is around what runs outside of its code.</summary>
    private void EndUnless(ModelValue condition, string exception, MemoryState state, ref StepPlace at)
    {
        condition = Known(condition, at);
        if (condition == _values.True) return;
        StepPlace holds = at.Below(), fails = at.Below();
        at.Step = new ChoiceStep(condition, holds, fails);
        fails.Step = new ReturnStep(_values.EndThrows(_result, Of("next", state.Memory), WithoutFrame(Of("addThrown", state.Memory, NameIn(CoreType(exception), _code.Instructions[0])), state)));
        at = holds;
    }

    /// <summary>Goes on only where this thread has the lock.</summary>
    private bool AskForLock(MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        _conditions.Add(ConditionKind.OneThread);
        ModelValue on = ObjectIn(call);
        return Fails(IsNull(on), "System.ArgumentNullException", state, ref at) && Fails(_values.Not(Of("isEntered", state.Memory, on)), "System.Threading.SynchronizationLockException", state, ref at);
    }

    // ---- tables in the file ---------------------------------------------------------------

    /// <summary>A table with more bytes would make a model that nobody can read. What is in such a one the model does not say.</summary>
    private const int MostBytesOfData = 1 << 16;

    /// <summary>The place of the bytes that stand in the file for a field.</summary>
    private MemorySlot PlaceOfData(CodeAssembly assembly, FieldDefinitionHandle handle, CilInstruction instruction, MemoryState state, out int size)
    {
        FieldDefinition field = assembly.Metadata.GetFieldDefinition(handle);
        if ((field.Attributes & FieldAttributes.HasFieldRVA) == 0 || (field.Attributes & FieldAttributes.Static) == 0) throw Refuse("a field without bytes in the file", instruction);
        size = SizeOfData(assembly, field.DecodeSignature(assembly.Types, CilContext.None), instruction);
        bool isSaid = size <= MostBytesOfData;
        // To write so long a number takes a while, and a table with all letters is read in many methods.
        if (!assembly.Library.TablesInMemory.TryGetValue((assembly, handle), out string? content))
        {
            ImmutableArray<byte> bytes = assembly.DataAt(field.GetRelativeVirtualAddress(), size);
            if (bytes.Length != size) throw Refuse("a table that is not in the file", instruction);
            content = string.Create(CultureInfo.InvariantCulture, $"{size}={(isSaid ? new BigInteger(bytes.AsSpan(), isUnsigned: true) : BigInteger.Zero)}");
            assembly.Library.TablesInMemory.Add((assembly, handle), content);
        }
        ModelValue name = _values.Text(ModelType.Text, $"{assembly.Name} {assembly.NameOf(field.GetDeclaringType())}.{assembly.Metadata.GetString(field.Name)}"), number = _values.Calculate(RealFunction.Named("Dotnet.dataOf"), name);
        _new.Add(number);
        state.Memory = Of("withData", state.Memory, name, _values.Cells(content));
        if (!isSaid) state.Memory = Of("forget", state.Memory, number, Number(0), Number(0), Number((ulong)size));
        return PlaceAt(number, Number(0), Number(0), BytesOf(size)) with { IsPinned = true };
    }

    /// <summary>So many bytes, of which nothing else is known.</summary>
    private MemoryLayout BytesOf(int size) => new() { Type = _method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Byte), Leaves = [], Cells = [size] };

    private int SizeOfData(CodeAssembly from, CilType type, CilInstruction instruction)
    {
        // The compiler makes a struct without fields for each length.
        if (type.Kind == CilTypeKind.Named)
        {
            (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, from);
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
            if (definition.GetFields().Count == 0 && definition.GetLayout().Size > 0) return definition.GetLayout().Size;
        }
        return checked((int)SizeOf(type, instruction));
    }

    private MemorySlot DataIn(MemoryCall call, int number, MemoryState state, out int size)
        => call.Given[number].Known is FieldToken field ? PlaceOfData(field.Assembly, field.Field, call.Instruction, state, out size) : throw Refuse("a table that is not known", call.Instruction);

    /// <summary><c>RuntimeHelpers.CreateSpan</c>: a table in the file as a span.</summary>
    private static void SpanOfData(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemorySlot data = t.DataIn(call, 0, state, out int size);
        int each = checked((int)t.SizeOf(call.TypeArgument, call.Instruction));
        MemoryLayout span = t.LayoutOf(call.Method.Signature.ReturnType, call.Instruction);
        MemoryField first = span.Fields.Values.Single(static f => f.Layout.IsPlace), length = span.Fields.Values.Single(static f => !f.Layout.IsPlace);
        var leaves = new ModelValue?[span.Leaves.Length];
        data.Leaves.CopyTo(leaves, first.First);
        leaves[length.First] = t._values.Literal(32, (UInt128)(size / each));
        Push(state, new MemorySlot(StackKind.Struct, leaves) { Layout = span });
    }

    /// <summary><c>RuntimeHelpers.InitializeArray</c>: copies a table in the file into an array.</summary>
    private static void ArrayOfData(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout element = t.ElementsOf(call.Given[0], call.Instruction, ofAny: true);
        if (!element.IsBytes) throw t.Refuse("a table of objects", call.Instruction);
        ModelValue array = call.Given[0].Single;
        if (!t.Fails(t.IsNull(array), "System.ArgumentNullException", state, ref at)) return;
        MemorySlot data = t.DataIn(call, 1, state, out int size);
        ModelValue bytes = t.CountOf(t._values.Resize(t.LengthOf(state, array), 64, signed: false), element);
        if (!t.Fails(t.UnsignedLess(t.Number((ulong)size), bytes), "System.ArgumentException", state, ref at)) return;
        state.Memory = t.Of("copy", state.Memory, array, t.Number(0), t.Number(0), data.Leaves[0]!, t.Number(0), t.Number(0), bytes);
    }

    // ---- memory on the stack --------------------------------------------------------------

    /// <summary>Whether the method reserves memory on the stack while it runs. All of it is gone when the method ends.</summary>
    private readonly bool _reserves;

    /// <summary>The memory without what the method has on the stack.</summary>
    private ModelValue WithoutFrame(ModelValue memory, MemoryState state) => state.Frame is null ? memory : Of(_reserves ? "drop" : "pop", memory, state.Frame);

    private void Reserve(CilInstruction instruction, MemoryState state)
    {
        MemorySlot by = Pop(state, instruction);
        if (by.Kind is not (StackKind.Int32 or StackKind.Native)) throw Refuse("a number of bytes of another type", instruction);
        ModelValue size = _values.Resize(by.Single, 64, signed: false), number = Of("top", state.Memory);
        state.Memory = Of("pushBytes", state.Memory, size);
        if (!_code.OriginOf(instruction).Method.ClearsLocals) state.Memory = Of("forget", state.Memory, number, Number(0), Number(0), size);
        // For no bytes there is no place. What the pointer is then, nobody has to know.
        if (!size.IsLiteral) number = _values.Select(_values.Equal(size, Number(0)), Answer("where nothing was reserved", state), number);
        else if (size.Literal == 0) number = Answer("where nothing was reserved", state);
        Push(state, PlaceAt(number, Number(0), Number(0), size.IsLiteral && size.Literal > 0 && size.Literal < int.MaxValue ? BytesOf((int)size.Literal) : null) with { IsPinned = true });
    }

    // ---- pools ----------------------------------------------------------------------------

    /// <summary>The longest array that <c>ArrayPool.Shared</c> keeps. It has arrays with 16 elements, 32 and so on.</summary>
    private const ulong LongestKept = 1UL << 30;

    /// <summary>How many elements an array of the pool has that is the shortest one for a length from 1 on.</summary>
    private ModelValue LengthInPool(ModelValue length)
    {
        if (length.IsLiteral && length.Literal > 0 && length.Literal <= LongestKept) return _values.Literal(32, Math.Max(16, BitOperations.RoundUpToPowerOf2((uint)length.Literal)));
        // 16 << (Log2((length - 1) | 15) - 3)
        ModelValue below = _values.Binary(ModelOperation.Or, Plus(length, _values.Literal(32, uint.MaxValue)), _values.Literal(32, 15));
        ModelValue bucket = _values.Binary(ModelOperation.Subtract, _values.Literal(32, 28), _values.Calculate(RealFunction.OfBits("leadingZeros", 32), below));
        return _values.Shift(ModelOperation.ShiftLeft, _values.Literal(32, 16), _values.Binary(ModelOperation.And, bucket, _values.Literal(32, 31)));
    }

    private ModelValue IsKept(ModelValue length) => Less(ModelOperation.UnsignedLess, Plus(length, _values.Literal(32, uint.MaxValue)), _values.Literal(32, LongestKept));

    /// <summary>An array of the shared pool for at least so many elements, but not for none.</summary>
    private void Rent(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        _conditions.Add(ConditionKind.ReturnedArrays);
        CilType element = TypeAt(instruction);
        MemoryLayout layout = LayoutOf(element, instruction);
        ModelValue length = Pop(state, instruction).Single;
        if (!Fails(IsNegative(length), "System.ArgumentOutOfRangeException", state, ref at)) return;
        length = _values.Select(IsKept(length), LengthInPool(length), length);
        ModelValue array = AddArray(element, length, instruction, state);
        if (layout.HasPlaces) throw Refuse(UnclearedPointers, instruction);
        // Who had it before may have left something in it.
        state.Memory = layout.IsBytes ? Of("forget", state.Memory, array, Number(0), Number(0), CountOf(_values.Resize(length, 64, signed: false), layout)) : Of("forgetKept", state.Memory, array);
        Push(state, OnObject(_method.Assembly.Types.GetSZArrayType(element), array));
    }

    /// <summary><c>ArrayPool.Shared.Return</c>.</summary>
    private static void GiveArrayBack(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        t._conditions.Add(ConditionKind.ReturnedArrays);
        ModelValue array = call.Given[1].Kind == StackKind.Object ? call.Given[1].Single : throw t.Refuse("a value that is no object where one has to be", call.Instruction);
        if (!t.Fails(t.IsNull(array), "System.ArgumentNullException", state, ref at)) return;
        t._givenBack.Add(array);
        ModelValue length = t.LengthOf(state, array), isKept = t.IsKept(length), clears = t._values.Not(t._values.Equal(call.Given[2].Single, t._values.Literal(32, 0)));
        MemoryLayout layout = t.LayoutOf(call.Method.Context.OfType[0], call.Instruction);
        ModelValue count = t.CountOf(t._values.Resize(length, 64, signed: false), layout);
        ModelValue cleared = layout.IsBytes ? t.Of("clear", state.Memory, array, t.Number(0), t.Number(0), count) : t.Of("clearCells", state.Memory, array, t.Number(0), count, t._values.Cells(MemoryLayout.TextOf(layout.Cells)));
        state.Memory = t._values.Select(t._values.And(isKept, clears), cleared, state.Memory);
        t.Fails(t._values.And(isKept, t._values.Not(t._values.Equal(length, t.LengthInPool(length)))), "System.ArgumentException", state, ref at);
    }

    // ---- calculations ---------------------------------------------------------------------

    /// <summary>What <c>conv.r4</c>, <c>conv.r8</c> and <c>conv.r.un</c> make of a number.</summary>
    private void ToReal(MemorySlot number, CilInstruction instruction, MemoryState state)
    {
        bool isUnsigned = instruction.Operation == ILOpCode.Conv_r_un, isShort = instruction.Operation == ILOpCode.Conv_r4;
        // For a float of a number without a sign, compilers write two instructions. .NET takes them as one, which rounds once.
        if (isUnsigned && IsWhole(number.Kind) && _blocks.Following(instruction.Offset) is ({ Operation: ILOpCode.Conv_r4 }, var isEntered)) isShort = isEntered ? throw Refuse("a jump into a conversion to a float", instruction) : true;
        ModelType to = isShort ? ModelType.Single : ModelType.Double;
        if (number.Kind == StackKind.Real && !isUnsigned) Push(state, StackKind.Real, number.Single.Type == to ? number.Single : _values.Calculate(RealFunction.Of(to, isShort ? "ofDouble" : "ofSingle"), number.Single));
        else if (IsWhole(number.Kind)) Push(state, StackKind.Real, _values.Calculate(RealFunction.Of(to, isUnsigned ? "ofUInt64" : "ofInt64"), _values.Resize(number.Single, 64, !isUnsigned)));
        else throw Refuse("a conversion of something that is no number", instruction);
    }
}
