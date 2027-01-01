// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What the model says of the type of an object: casts, boxes, and which <c>catch</c> takes an exception.</summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>The exceptions that the runtime and the first lines of a method throw most. Of these the model knows from what they are derived.</summary>
    private static readonly string[] UsualExceptions =
    [
        "System.NullReferenceException", "System.IndexOutOfRangeException", "System.OverflowException", "System.DivideByZeroException", "System.InvalidCastException", "System.ArrayTypeMismatchException",
        "System.InvalidOperationException", "System.ArgumentException", "System.ArgumentNullException", "System.ArgumentOutOfRangeException", "System.NotSupportedException", "System.NotImplementedException",
        "System.FormatException", "System.ObjectDisposedException", "System.OutOfMemoryException", "System.OperationCanceledException",
    ];

    private CilType CoreType(string name)
    {
        CodeAssembly core = _method.Assembly.Library.Load("System.Private.CoreLib");
        return core.TryFindType(name, out TypeDefinitionHandle type) ? CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, type, 0)) : throw new NotModeledException($"the type {name}", _method.Display);
    }

    /// <summary>Whether an object is exactly of a class.</summary>
    private ModelValue IsExactly(MemoryState state, ModelValue number, CilType type, CilInstruction instruction)
    {
        string name = NameOf(type, instruction);
        return state.Classes.TryGetValue(number, out KnownClass? known) ? _values.Bool(known.Type.Text == type.Text) : Of("isOf", WithoutWrites(state.Memory), number, _values.Text(ModelType.Text, name));
    }

    /// <summary>From here on it is known that a number is that of an object of a class.</summary>
    private void IsExactlyNow(ModelValue number, CilType type, MemoryState state)
    {
        IsOfClass(number, type, state);
        _new.Add(number);
    }

    /// <summary>Notes the class of an object that was made on this way, and for a delegate what it calls.</summary>
    private static void IsOfClass(ModelValue number, CilType type, MemoryState state, CilMethod? runs = null) => state.Classes = state.Classes.SetItem(number, new KnownClass(type, runs));

    /// <summary>The class of the object in the static field behind <c>EqualityComparer&lt;T&gt;.Default</c>, <c>Comparer&lt;T&gt;.Default</c> or <c>ArrayPool&lt;T&gt;.Shared</c>. Null for any other field.</summary>
    private static CilType? ClassIn(CilType owner, CodeAssembly assembly, FieldDefinitionHandle field)
        => assembly.Name == "System.Private.CoreLib" && owner is { Kind: CilTypeKind.Generic, Element.Text: "System.Buffers.ArrayPool`1" } && assembly.Metadata.StringComparer.Equals(assembly.Metadata.GetFieldDefinition(field).Name, "s_shared")
            ? MemoryCode.SharedPoolOf(owner.Arguments[0], assembly)
            : assembly.Name == "System.Private.CoreLib" && owner is { Kind: CilTypeKind.Generic, Element.Text: "System.Collections.Generic.EqualityComparer`1" or "System.Collections.Generic.Comparer`1" }
            && assembly.Metadata.StringComparer.Equals(assembly.Metadata.GetFieldDefinition(field).Name, "<Default>k__BackingField")
            ? MemoryCode.UsualComparerOf(owner.Arguments[0], assembly, owner.Element.Text == "System.Collections.Generic.Comparer`1") : null;

    /// <summary>Whether an object is of a type or of one below it. It is not null.</summary>
    private ModelValue IsKind(MemoryState state, ModelValue number, CilType type, CilInstruction instruction)
    {
        if (type.Is(PrimitiveTypeCode.Object)) return _values.True;
        if (state.Classes.TryGetValue(number, out KnownClass? known) && known.Type.Kind == CilTypeKind.Named && type.Kind == CilTypeKind.Named) return _values.Bool(IsBelow(known.Type, type));
        if (type.Element?.Text == "System.Nullable`1") throw Refuse("a cast to a type with a question mark", instruction);
        ModelValue memory = WithoutWrites(state.Memory);
        ModelValue name = _values.Text(ModelType.Text, NameOf(type, instruction));
        if (CodeTypes.IsStruct(type) || IsSealed(type)) return Of("isOf", memory, number, name);
        CilType exception = CoreType("System.Exception");
        bool isException = type.Kind == CilTypeKind.Named && IsBelow(type, exception);
        // C# throws nothing else, and .NET puts anything else into such an exception. So a `catch` of it takes all.
        if (isException && _exceptions.Contains(number) && type.Text == exception.Text) return _values.True;
        var yes = new SortedSet<string>(StringComparer.Ordinal);
        var no = new SortedSet<string>(StringComparer.Ordinal);
        foreach (CilType one in Candidates(isException ? exception : null))
        {
            if (one.Text == type.Text || !_method.Assembly.Library.HasOneName(one)) continue;
            if (IsBelow(one, type)) yes.Add(one.Text);
            else if (isException) no.Add(one.Text);
        }
        return Of("isKind", memory, number, name, _values.Names(yes), _values.Names(no));
    }

    /// <summary>The numbers of exceptions with which calls have ended.</summary>
    private readonly HashSet<ModelValue> _exceptions = [];

    /// <summary>The classes that objects can have, as far as the assembly of the method says: all of them, or those of exceptions with the usual ones of .NET.</summary>
    private CilType[] Candidates(CilType? exception)
    {
        CodeAssembly assembly = _method.Assembly;
        if (assembly.Library.ClassesOf.TryGetValue((assembly, exception is not null), out CilType[]? known)) return known;
        var found = new List<CilType>();
        // .NET itself has thousands.
        if (!assembly.IsPartOfDotnet)
        {
            foreach (TypeDefinitionHandle handle in assembly.Metadata.TypeDefinitions)
            {
                TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
                if ((definition.Attributes & (TypeAttributes.Interface | TypeAttributes.Abstract)) != 0 || definition.GetGenericParameters().Count > 0 || definition.BaseType.IsNil) continue;
                CilType one = CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, 0));
                if (one.IsValueType || (exception is not null && !IsBelow(one, exception))) continue;
                found.Add(one);
            }
        }
        if (exception is not null) found.AddRange(UsualExceptions.Select(CoreType));
        assembly.Library.ClassesOf.Add((assembly, exception is not null), known = [.. found]);
        return known;
    }

    /// <summary>Whether a class is another one, or derived from it, or has it as an interface.</summary>
    public static bool IsBelow(CilType type, CilType above)
    {
        if (above.Is(PrimitiveTypeCode.Object)) return true;
        if (type.Kind == CilTypeKind.Array) return type.Text == above.Text;
        if (above.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return type.Text == above.Text;
        (CodeAssembly wantedAssembly, TypeDefinitionHandle wanted) = CilMethod.DefinitionOf(above, above.Assembly ?? above.Element!.Assembly!);
        var open = new Stack<CilType>([type]);
        for (int steps = 0; steps < 1000 && open.TryPop(out CilType? next); steps++)
        {
            if (next.Kind is not (CilTypeKind.Named or CilTypeKind.Generic or CilTypeKind.Primitive)) continue;
            (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(next, next.Assembly ?? next.Element?.Assembly ?? wantedAssembly);
            if (assembly == wantedAssembly && handle == wanted && CilContext.TextOf(next.Arguments) == CilContext.TextOf(above.Arguments)) return true;
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
            var context = new CilContext(next.Arguments, []);
            if (!definition.BaseType.IsNil) open.Push(CilMethod.TypeAt(assembly, definition.BaseType, context));
            foreach (InterfaceImplementationHandle one in definition.GetInterfaceImplementations()) open.Push(CilMethod.TypeAt(assembly, assembly.Metadata.GetInterfaceImplementation(one).Interface, context));
        }
        return false;
    }

    // ---- casts ----------------------------------------------------------------------------

    private void Cast(CilType type, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        ModelValue number = PopObject(state, instruction);
        ModelValue fits = _values.Or(_values.Not(IsNotZero(OnObject(type, number), instruction)), IsKind(state, number, type, instruction));
        if (Fails(_values.Not(fits), "System.InvalidCastException", state, ref at)) Push(state, OnObject(type, number));
    }

    /// <summary>A number or a struct as an object.</summary>
    private void Box(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        CilType type = TypeAt(instruction);
        MemoryLayout layout = LayoutOf(type, instruction);
        // For a type parameter that is a class there is nothing to do.
        if (layout.IsObject) return;
        if (type.Element?.Text == "System.Nullable`1") throw Refuse("a value with a question mark as an object", instruction);
        MemorySlot value = Pop(state, instruction);
        ModelValue[] leaves = Written(Narrow(value, layout, instruction), instruction);
        PassOn(value, layout);
        ModelValue made = New(state);
        IsOfClass(made, type, state);
        state.Memory = Of("addObject", state.Memory, _values.Text(ModelType.Text, NameOf(type, instruction)), _values.Cells(MemoryLayout.TextOf(layout.Cells)));
        Write(state, PlaceAt(made, Number(0), Number(0), layout), layout, leaves, ValueSource.Own, instruction, ref at);
        Push(state, OnObject(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object), made));
    }

    private void Unbox(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        CilType type = TypeAt(instruction);
        MemoryLayout layout = LayoutOf(type, instruction);
        if (layout.IsObject)
        {
            Cast(type, instruction, state, ref at);
            return;
        }
        if (type.Element?.Text == "System.Nullable`1") throw Refuse("an object as a value with a question mark", instruction);
        ModelValue number = PopObject(state, instruction);
        if (!AskForObject(number, state, ref at)) return;
        // .NET takes an enum for its number and the other way round, and throws for anything else.
        ModelValue isOne = Of("isOf", WithoutWrites(state.Memory), number, _values.Text(ModelType.Text, NameOf(type, instruction)));
        if (!Require(isOne, ref at, static (t, _, there) => there.Step = new ReturnStep(t._values.EndLost(t._result)), state)) return;
        MemorySlot place = PlaceAt(number, Number(0), Number(0), layout) with { IsInObject = true };
        if (instruction.Operation == ILOpCode.Unbox) Push(state, place);
        else Load(place, layout, instruction, state, ref at);
    }
}
