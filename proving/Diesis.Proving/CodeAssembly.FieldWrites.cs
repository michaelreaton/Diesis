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
using System.Runtime.CompilerServices;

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
    /// Whether the code here calls a constructor of a class, or a static constructor, as C# does not. In CIL both are methods that can be called at any time: for an object that others have already, and for a type that is
    /// ready. A <c>readonly</c> field can change then. Which one does not matter here, since no compiler writes such a call.
    /// </summary>
    public (bool OfObjects, bool OfTypes) MakesAgain => _makesAgain ??= FindMadeAgain();

    private (bool, bool)? _makesAgain;

    /// <summary><c>jmp</c>, <c>call</c> and <c>callvirt</c>, and the second bytes of <c>ldftn</c> and <c>ldvirtftn</c>, each with the name of a method behind it.</summary>
    private static readonly SearchValues<byte> Calls = SearchValues.Create([(byte)ILOpCode.Jmp, (byte)ILOpCode.Call, (byte)ILOpCode.Callvirt, (byte)((int)ILOpCode.Ldftn & 0xFF), (byte)((int)ILOpCode.Ldvirtftn & 0xFF)]);

    private (bool OfObjects, bool OfTypes) FindMadeAgain()
    {
        var constructors = new Dictionary<int, (EntityHandle Type, bool IsStatic)>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
            if (Metadata.GetMethodDefinition(handle) is var method && IsStaticOne(method.Name) is { } isStatic) constructors.Add(MetadataTokens.GetToken(handle), (method.GetDeclaringType(), isStatic));
        foreach (MemberReferenceHandle handle in Metadata.MemberReferences)
            if (Metadata.GetMemberReference(handle) is var reference && IsStaticOne(reference.Name) is { } isStatic) constructors.Add(MetadataTokens.GetToken(handle), (reference.Parent, isStatic));
        // The constructor of `object` does nothing, and for a struct the question is where the call writes, as with any other value.
        var counts = new Dictionary<EntityHandle, bool>();
        bool ofObjects = false, ofTypes = false;
        foreach (TypeDefinitionHandle type in Metadata.TypeDefinitions)
        {
            // Under the name of a method of an interface.
            foreach (MethodImplementationHandle handle in Metadata.GetTypeDefinition(type).GetMethodImplementations())
                if (constructors.TryGetValue(MetadataTokens.GetToken(Metadata.GetMethodImplementation(handle).MethodBody), out (EntityHandle, bool IsStatic) made)) Note(made.IsStatic);
        }
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            MethodDefinition method = Metadata.GetMethodDefinition(handle);
            if (method.RelativeVirtualAddress == 0)
            {
                if (IsAccessorOfOne(method)) ofObjects = ofTypes = true;
            }
            else if (MayCallOne(CodeAt(method.RelativeVirtualAddress)))
            {
                FindIn(handle, method.RelativeVirtualAddress);
            }
        }
        return (ofObjects, ofTypes);

        void Note(bool isStatic)
        {
            if (isStatic) ofTypes = true;
            else ofObjects = true;
        }

        bool? IsStaticOne(StringHandle name) => Metadata.StringComparer.Equals(name, ".ctor") ? false : Metadata.StringComparer.Equals(name, ".cctor") ? true : null;

        bool Counts(int token, out bool isStatic)
        {
            isStatic = false;
            if (!constructors.TryGetValue(token, out (EntityHandle Type, bool IsStatic) made)) return false;
            isStatic = made.IsStatic;
            if (isStatic) return true;
            if (!counts.TryGetValue(made.Type, out bool isAsked)) counts.Add(made.Type, isAsked = !IsStructOrObject(made.Type));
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
            MethodBodyBlock body = BodyAt(address);
            List<CilInstruction> code;
            try
            {
                code = CilCode.Read(body.GetILReader(), "");
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                // .NET does not run it.
                return;
            }
            var calls = new List<(int At, bool IsStatic)>();
            for (int i = 0; i < code.Count; i++)
                if (code[i].Operation is ILOpCode.Jmp or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Ldftn or ILOpCode.Ldvirtftn && Counts((int)code[i].Operand, out bool isStatic)) calls.Add((i, isStatic));
            // After an exception a method goes on where it handles that, and from there it can come back.
            if (calls is [{ IsStatic: false, At: var only }] && Declared(handle).IsConstructor && StaticFields.BeginsItsObject(this, code, only)
                && body.ExceptionRegions.All(r => r.HandlerOffset > code[only].Offset && (r.Kind != ExceptionRegionKind.Filter || r.FilterOffset > code[only].Offset))) return;
            foreach ((int _, bool isStatic) in calls) Note(isStatic);
        }
    }

    /// <summary>Whether <c>[UnsafeAccessor]</c> makes a method out of a constructor, with which it can be called for an object that is finished. To make a new object with it is another thing.</summary>
    private bool IsAccessorOfOne(MethodDefinition method)
    {
        foreach (CustomAttributeHandle handle in method.GetCustomAttributes())
        {
            if (AttributeName(handle) != "System.Runtime.CompilerServices.UnsafeAccessorAttribute") continue;
            // A mark, the kind, and how many names with a value follow. There is only one: `Name`. Without it the name is that of the method.
            BlobReader value = Metadata.GetBlobReader(Metadata.GetCustomAttribute(handle).Value);
            try
            {
                _ = value.ReadUInt16();
                if (value.ReadInt32() == (int)UnsafeAccessorKind.Constructor) continue;
                string? name = Metadata.GetString(method.Name);
                if (value.ReadUInt16() > 0)
                {
                    _ = value.ReadUInt16();
                    _ = value.ReadSerializedString();
                    name = value.ReadSerializedString();
                }
                if (name is null or ".ctor" or ".cctor") return true;
            }
            catch (BadImageFormatException)
            {
                return true;
            }
        }
        return false;
    }

    /// <summary>Whether the type in the name of a constructor is a struct, or <c>object</c> itself. When its library is missing, nobody knows.</summary>
    private bool IsStructOrObject(EntityHandle type)
    {
        try
        {
            if (type.Kind == HandleKind.TypeSpecification)
            {
                // Which types stand for its type parameters does not matter.
                BlobReader signature = Metadata.GetBlobReader(Metadata.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
                if (signature.ReadSignatureTypeCode() != SignatureTypeCode.GenericTypeInstance) return false;
                _ = signature.ReadCompressedInteger();
                type = signature.ReadTypeHandle();
            }
            (CodeAssembly assembly, TypeDefinitionHandle found) = Resolve(type);
            return CodeTypes.IsStruct(assembly, found) || (assembly.Name == "System.Private.CoreLib" && assembly.NameOf(found) == "System.Object");
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            return false;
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
