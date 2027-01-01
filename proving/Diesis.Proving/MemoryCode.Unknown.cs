// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What the code asks for before it comes to a call of which nobody knows what it does.</summary>
/// <param name="Type">What the object is, as far as the call says it.</param>
/// <param name="Classes">The classes of which it is not.</param>
/// <param name="Codes">For a delegate, the methods that it does not call.</param>
internal sealed record AskedFor(CilType Type, IReadOnlyList<CilType> Classes, IReadOnlyList<CilMethod> Codes);

/// <summary>Calls of which nobody knows what they do.</summary>
/// <remarks>
/// There are three kinds. The class of the object decides which method runs, and the program may meet classes that this code does not have. The method belongs to .NET and has no model with all that it calls. Or it has no code in a file: a
/// function of the system or of another library.
/// </remarks>
internal sealed partial class MemoryCode
{
    /// <summary>These calls, and for each whether it is the object that decides which method runs, and the type that decides it: a type parameter for a static method, or a type of a library whose file is not there.</summary>
    private readonly Dictionary<int, (bool IsOfAnyClass, CilType? On)> _unknown = [];

    /// <summary>What a call is named of which nobody knows what it does. Null for any other.</summary>
    public string? NameOfUnknown(CilInstruction call)
        => _unknown.TryGetValue(call.Offset, out (bool IsOfAnyClass, CilType? On) of) ? ProgramBorder.NameOf(_methodsAt[call.Offset], call.Operation == ILOpCode.Newobj, of.IsOfAnyClass) : null;

    /// <summary>The same for a method that no instruction names.</summary>
    public string? NameOfUnknown(CilMethod called) => IsUnknown(called) ? ProgramBorder.NameOf(called, isNew: false, isOfAnyClass: false) : null;

    /// <summary>The type that decides which method such a call runs.</summary>
    public CilType? DecidesUnknown(CilInstruction call) => _unknown[call.Offset].On;

    /// <summary>Whether nobody knows what a call of exactly this method does. How much of .NET is known, only a method of the program asks, at its border.</summary>
    public bool IsUnknown(CilMethod called)
    {
        if (!called.IsOpen && !_hasMeaning(called) && GrowingTypes.Grows(Method, called)) return true;
        CodeLibrary library = Method.Assembly.Library;
        if (!library.IsOfProgram(Method.Assembly) || called.IsOpen || called.IsAbstract || _hasMeaning(called)) return false;
        return library.IsOfProgram(called.Assembly) ? HasNoCode(called) : !ProgramBorder.IsKnown(called);
    }

    /// <summary>Whether the code of a method is not in the file: it is the system's, or the runtime has it.</summary>
    public static bool HasNoCode(CilMethod method)
        => (method.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged)) != 0 || method.Address == 0;

    private void WriteUnknown(CilMethod called, ILOpCode operation, bool isOfAnyClass, CodeOrigin origin, CilType? on = null)
    {
        _unknown.Add(_next, (isOfAnyClass, on));
        _methodsAt.Add(_next, called);
        Write(origin, operation, 0);
    }

    /// <summary>Writes the call of a method that the type of a value does not have itself, as <c>ToString</c> of an enum: .NET puts the value into an object, and calls what every such object has.</summary>
    private void CallBoxed(CilMethod called, CilType type, CodeOrigin origin)
    {
        int first = _variables.Count, count = called.Signature.ParameterTypes.Length;
        foreach (CilType parameter in called.Signature.ParameterTypes) _variables.Add(new MemoryVariable(null, parameter, false));
        for (int i = count - 1; i >= 0; i--) Write(origin, ILOpCode.Stloc, first + i);
        _typesAt.Add(_next, type);
        Write(origin, ILOpCode.Ldobj, 0);
        _typesAt.Add(_next, type);
        Write(origin, ILOpCode.Box, 0);
        for (int i = 0; i < count; i++) Write(origin, ILOpCode.Ldloc, first + i);
        (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, called.Assembly);
        CilMethod? runs = !called.IsVirtual ? called : CodeTypes.IsInterface(called.Assembly, called.DeclaringType) ? CilMethod.OfInterfaceFor(called, type) : VirtualMethods.On(assembly, handle, type.Arguments, called);
        if (runs is null)
        {
            _asked.Add(_next, new AskedFor(TypeOf(called), [], []));
            WriteUnknown(called, ILOpCode.Call, isOfAnyClass: true, origin);
        }
        else if (IsUnknown(runs)) WriteUnknown(runs, ILOpCode.Call, isOfAnyClass: false, origin);
        else
        {
            _methodsAt.Add(_next, runs);
            Write(origin, ILOpCode.Call, 0);
        }
    }
}
