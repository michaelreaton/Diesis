// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <summary>Who may write to a <c>readonly</c> field. The question comes for a few fields of a large program, so the code is not taken apart for it: its bytes say where the name of a field may stand.</summary>
internal sealed partial class CodeAssembly
{
    /// <summary><c>ldflda</c>, <c>stfld</c>, <c>ldsflda</c> and <c>stsfld</c>, each a single byte with the name of a field behind it.</summary>
    private static readonly SearchValues<byte> Writes = SearchValues.Create([(byte)ILOpCode.Ldflda, (byte)ILOpCode.Stfld, (byte)ILOpCode.Ldsflda, (byte)ILOpCode.Stsfld]);

    /// <summary>What the code here calls the fields of other assemblies and of generic types, by the name of the field.</summary>
    public ILookup<string, MemberReferenceHandle> FieldsNamed => field ??= Metadata.MemberReferences.Where(r => Metadata.GetMemberReference(r).GetKind() == MemberReferenceKind.Field)
        .ToLookup(r => Metadata.GetString(Metadata.GetMemberReference(r).Name));

    /// <summary>
    /// For each <c>readonly</c> field of this assembly, and for each name in <see cref="FieldsNamed"/>, the methods that may write to it or make a reference to it. It can be too many: the same bytes can be a number in the code.
    /// </summary>
    public ILookup<EntityHandle, MethodDefinitionHandle> WritersOfFields => field ??= FindWritersOfFields().Distinct().ToLookup(static w => w.Field, static w => w.Method);

    /// <summary>For the structs of which it was asked so far: whether every method that .NET could call only reads the struct.</summary>
    public Dictionary<TypeDefinitionHandle, bool> StructsThatStay { get; } = [];

    private List<(EntityHandle Field, MethodDefinitionHandle Method)> FindWritersOfFields()
    {
        HashSet<int> asked = [.. Metadata.FieldDefinitions.Where(f => (Metadata.GetFieldDefinition(f).Attributes & FieldAttributes.InitOnly) != 0).Select(static f => MetadataTokens.GetToken(f)),
            .. FieldsNamed.SelectMany(static f => f).Select(static r => MetadataTokens.GetToken(r))];
        var found = new List<(EntityHandle, MethodDefinitionHandle)>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address == 0) continue;
            ReadOnlySpan<byte> code = CodeAt(address);
            for (int next; (next = code.IndexOfAny(Writes)) >= 0 && next + sizeof(int) < code.Length; code = code[(next + 1)..])
            {
                int token = BinaryPrimitives.ReadInt32LittleEndian(code[(next + 1)..]);
                if (asked.Contains(token)) found.Add((MetadataTokens.EntityHandle(token), handle));
            }
        }
        return found;
    }

    /// <summary>
    /// The types of which a constructor may run for an object that others have already, and those of which a static constructor may run once more. In C# neither can be. In CIL a constructor is a method that can be called
    /// at any time, and the one of a derived class can give the object away before it calls this one.
    /// </summary>
    public IReadOnlyList<(EntityHandle Type, bool IsStatic)> MadeAgain => field ??= FindMadeAgain();

    /// <summary><c>jmp</c>, <c>call</c> and <c>callvirt</c>, and the second bytes of <c>ldftn</c> and <c>ldvirtftn</c>, each with the name of a method behind it.</summary>
    private static readonly SearchValues<byte> Calls = SearchValues.Create([(byte)ILOpCode.Jmp, (byte)ILOpCode.Call, (byte)ILOpCode.Callvirt, (byte)((int)ILOpCode.Ldftn & 0xFF), (byte)((int)ILOpCode.Ldvirtftn & 0xFF)]);

    private List<(EntityHandle Type, bool IsStatic)> FindMadeAgain()
    {
        var constructors = new Dictionary<int, (EntityHandle Type, bool IsStatic)>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
            if (Metadata.GetMethodDefinition(handle) is var method && IsStaticOne(method.Name) is { } isStatic) constructors.Add(MetadataTokens.GetToken(handle), (method.GetDeclaringType(), isStatic));
        foreach (MemberReferenceHandle handle in Metadata.MemberReferences)
            if (Metadata.GetMemberReference(handle) is var reference && IsStaticOne(reference.Name) is { } isStatic) constructors.Add(MetadataTokens.GetToken(handle), (reference.Parent, isStatic));
        // The constructor of `object` does nothing, and for a struct the question is where the call writes, as with any other value.
        var counts = new Dictionary<EntityHandle, bool>();
        var found = new HashSet<(EntityHandle, bool)>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address != 0 && MayCallOne(CodeAt(address))) FindIn(handle, address);
        }
        return [.. found];

        bool? IsStaticOne(StringHandle name) => Metadata.StringComparer.Equals(name, ".ctor") ? false : Metadata.StringComparer.Equals(name, ".cctor") ? true : null;

        bool Counts(int token, out (EntityHandle Type, bool IsStatic) made)
        {
            if (!constructors.TryGetValue(token, out made)) return false;
            if (made.IsStatic) return true;
            if (!counts.TryGetValue(made.Type, out bool isAsked)) counts.Add(made.Type, isAsked = MayBeOtherClass(made.Type));
            return isAsked;
        }

        bool MayCallOne(ReadOnlySpan<byte> code)
        {
            for (int next; (next = code.IndexOfAny(Calls)) >= 0 && next + sizeof(int) < code.Length; code = code[(next + 1)..])
                if (Counts(BinaryPrimitives.ReadInt32LittleEndian(code[(next + 1)..]), out _)) return true;
            return false;
        }

        void FindIn(MethodDefinitionHandle handle, int address)
        {
            List<CilInstruction> code;
            try
            {
                code = CilCode.Read(BodyAt(address).GetILReader(), "");
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                // .NET does not run it.
                return;
            }
            var calls = new List<(int At, EntityHandle Type, bool IsStatic)>();
            for (int i = 0; i < code.Count; i++)
                if (code[i].Operation is ILOpCode.Jmp or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Ldftn or ILOpCode.Ldvirtftn && Counts((int)code[i].Operand, out (EntityHandle Type, bool IsStatic) made)) calls.Add((i, made.Type, made.IsStatic));
            if (calls is not [{ IsStatic: false, At: var only }] || !Declared(handle).IsConstructor || !StaticFields.BeginsItsObject(this, code, only)) found.UnionWith(calls.Select(static c => (c.Type, c.IsStatic)));
        }
    }

    /// <summary>Whether a type in the name of a constructor can be a class other than <c>object</c>.</summary>
    private bool MayBeOtherClass(EntityHandle type)
    {
        try
        {
            (CodeAssembly assembly, TypeDefinitionHandle found) = CilMethod.DefinitionOf(CilMethod.TypeAt(this, type, CilContext.None), this);
            return !CodeTypes.IsStruct(assembly, found) && !(assembly.Name == "System.Private.CoreLib" && assembly.NameOf(found) == "System.Object");
        }
        catch (NotModeledException)
        {
            // Its library is missing, or it is an array: one of several dimensions has a constructor without code.
            if (type.Kind != HandleKind.TypeSpecification) return true;
            BlobReader signature = Metadata.GetBlobReader(Metadata.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
            return signature.ReadSignatureTypeCode() == SignatureTypeCode.GenericTypeInstance && signature.ReadCompressedInteger() != (int)SignatureTypeKind.ValueType;
        }
    }

    private ReadOnlySpan<byte> CodeAt(int address)
    {
        try
        {
            return BodyAt(address).GetILContent().AsSpan();
        }
        catch (BadImageFormatException)
        {
            // .NET does not run a method whose code has no beginning or end.
            return [];
        }
    }
}
