// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// No object is ever a <c>T?</c>. As an object, such a value is null or a <c>T</c>, and the other way round it is made of one of these two. The code says so here with the methods of <c>Nullable&lt;T&gt;</c>.
/// </remarks>
internal sealed partial class MemoryCode
{
    /// <summary>At an instruction that takes a value out of an object: the object has to be one of exactly this type. An enum is no number there.</summary>
    public const long OnlyItself = 1;

    /// <summary>The type <c>T?</c> that an instruction names, or null when it names another one.</summary>
    private static CilType? NullableAt(CilMethod method, CilInstruction instruction)
    {
        if (instruction.Operation is not (ILOpCode.Box or ILOpCode.Unbox_any or ILOpCode.Isinst)) return null;
        CilType type = CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, CilStack.TokenOf(instruction), method.Context));
        return type is { Kind: CilTypeKind.Generic, Element.Text: "System.Nullable`1", Arguments.Length: 1 } ? type : null;
    }

    private void WriteNullable(CilType type, ILOpCode operation, CodeOrigin origin, List<CilMethod> around)
    {
        CilType content = type.Arguments[0];
        if (operation == ILOpCode.Isinst)
        {
            _typesAt.Add(_next, content);
            Write(origin, ILOpCode.Isinst, 0);
            return;
        }
        int given = _variables.Count;
        bool isBox = operation == ILOpCode.Box;
        _variables.Add(new MemoryVariable(null, isBox ? type : origin.Method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object), false));
        Write(origin, ILOpCode.Stloc, given);
        if (isBox)
        {
            Write(origin, ILOpCode.Ldloca, given);
            OfNullable("get_HasValue");
        }
        else Write(origin, ILOpCode.Ldloc, given);
        int hasOne = _code.Count;
        Write(origin, ILOpCode.Brtrue, 0);
        if (isBox) Write(origin, ILOpCode.Ldnull, 0);
        else
        {
            _typesAt.Add(_next, type);
            Write(origin, ILOpCode.Arglist, 0);
        }
        int end = _code.Count;
        Write(origin, ILOpCode.Br, 0);
        _code[hasOne] = _code[hasOne] with { Operand = _next };
        if (isBox)
        {
            Write(origin, ILOpCode.Ldloca, given);
            OfNullable("GetValueOrDefault");
            _typesAt.Add(_next, content);
            Write(origin, ILOpCode.Box, 0);
        }
        else
        {
            Write(origin, ILOpCode.Ldloc, given);
            _typesAt.Add(_next, content);
            Write(origin, ILOpCode.Unbox_any, OnlyItself);
            CilMethod constructor = MethodOf(".ctor", 1);
            NewStruct(constructor, IsSmall(constructor, around), origin, around);
        }
        _code[end] = _code[end] with { Operand = _next };
        Write(origin, ILOpCode.Nop, 0);

        void OfNullable(string name)
        {
            CilMethod called = MethodOf(name, 0);
            if (IsSmall(called, around)) PutIn(called, ILOpCode.Call, origin, around);
            else
            {
                _methodsAt.Add(_next, called);
                Write(origin, ILOpCode.Call, 0);
            }
        }

        CilMethod MethodOf(string name, int parameters)
        {
            (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, origin.Method.Assembly);
            CilMethod found = CilMethod.OfType(assembly, handle).Single(m => m.Name == name && !m.IsStatic && m.Signature.ParameterTypes.Length == parameters);
            return new CilMethod(assembly, found.Handle, new CilContext(type.Arguments, []));
        }
    }
}
