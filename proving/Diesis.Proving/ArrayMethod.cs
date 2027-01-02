// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>A method that the runtime gives an array with several dimensions. It stands in no file, and an instruction names it as one of the type of the array.</summary>
/// <param name="Name"><c>.ctor</c>, <c>Get</c>, <c>Set</c> or <c>Address</c>.</param>
/// <param name="Array">The type of the array.</param>
/// <param name="Dimensions">How many it has.</param>
internal sealed record ArrayMethod(string Name, CilType Array, int Dimensions)
{
    /// <summary>How many dimensions an array type has. 0 for any other type, and for an array with one dimension.</summary>
    public static int DimensionsOf(CilType? type)
    {
        if (type is not { Kind: CilTypeKind.Other, IsPlace: false, Element: { } element } || !type.Text.EndsWith(']') || !type.Text.StartsWith(element.Text, StringComparison.Ordinal)) return 0;
        ReadOnlySpan<char> own = type.Text.AsSpan(element.Text.Length);
        return own.Length > 2 && own[0] == '[' && own[1..^1].TrimStart(',').IsEmpty ? own.Length - 1 : 0;
    }

    /// <summary>The method that a call names, when it is one of these.</summary>
    /// <exception cref="NotModeledException">It is one that C# never calls.</exception>
    public static ArrayMethod? At(CilMethod method, CilInstruction instruction)
    {
        CodeAssembly from = method.Assembly;
        if (CilStack.TokenOf(instruction) is not { Kind: HandleKind.MemberReference } token) return null;
        MemberReference reference = from.Metadata.GetMemberReference((MemberReferenceHandle)token);
        if (reference.Parent.Kind != HandleKind.TypeSpecification) return null;
        CilType owner = CilMethod.TypeAt(from, reference.Parent, method.Context);
        if (DimensionsOf(owner) is not (> 0 and var count)) return null;
        string name = from.Metadata.GetString(reference.Name);
        MethodSignature<CilType> signature = reference.DecodeMethodSignature(from.Types, new CilContext(method.Context.OfType, method.Context.OfMethod));
        int given = name == "Set" ? count + 1 : count;
        // The other constructor is given the first index of each dimension as well.
        if (name is not (".ctor" or "Get" or "Set" or "Address") || signature.ParameterTypes.Length != given || !signature.ParameterTypes.Take(count).All(static p => p.Is(PrimitiveTypeCode.Int32)))
            throw new NotModeledException($"the method {name} of an array with several dimensions", method.Display, instruction.Offset);
        return new ArrayMethod(name, owner, count);
    }
}
