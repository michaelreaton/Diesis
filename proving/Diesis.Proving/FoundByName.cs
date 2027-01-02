// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;
using System.Runtime.CompilerServices;

namespace Diesis.Proving;

/// <summary>
/// What an old test finds of the project by its name while no method of the project runs: a field, a constant, an attribute, or the names themselves. .NET loads the type for each of these, in whatever way it was asked, and says
/// so. When no code that ran names the type, the test has found it by its name.
/// </summary>
internal sealed class FoundByName
{
    // These give or take the value of a field that code has found, or the field itself for code that is written while the program runs.
    private static readonly string[] s_values = ["GetRawConstantValue", "GetValue", "GetValueDirect", "SetValue", "SetValueDirect", "get_FieldHandle"];

    private readonly HashSet<string> _named = [];
    private readonly Stack<string> _open = new();

    /// <summary>What can read a field by its name, and where. Or null.</summary>
    public string? Reader { get; set; }

    /// <summary>Notes the types that a method names which ran, and the one that it belongs to.</summary>
    public void Note(CodeAssembly from, MethodDefinitionHandle ran)
    {
        MethodDefinition method = from.Metadata.GetMethodDefinition(ran);
        Name(from, method.GetDeclaringType());
        Name(from, method.DecodeSignature(NamedTypes.Provider, null));
        if (method.RelativeVirtualAddress == 0) return;
        MethodBodyBlock body = from.BodyAt(method.RelativeVirtualAddress);
        if (!body.LocalSignature.IsNil) foreach (EntityHandle type in from.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(NamedTypes.Provider, null).SelectMany(static t => t)) Name(from, type);
        foreach (ExceptionRegion region in body.ExceptionRegions) Name(from, region.CatchType);
        foreach (CilInstruction instruction in CilCode.Read(body.GetILReader(), from.Name))
            if (CilStack.NamesSomething(instruction.Operation)) Name(from, CilStack.TokenOf(instruction));
    }

    /// <summary>Looks whether a method that ran reads a field that it was not written for.</summary>
    public void LookForReader(CodeAssembly from, MethodDefinitionHandle ran)
    {
        if (Reader is not null || from.Metadata.GetMethodDefinition(ran).RelativeVirtualAddress is not (not 0 and int address)) return;
        foreach (CilInstruction instruction in CilCode.Read(from.BodyAt(address).GetILReader(), from.Name))
            if (instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Ldftn or ILOpCode.Ldvirtftn && ReaderAt(from, CilStack.TokenOf(instruction)) is { } reader) Reader = $"{reader} in {from.NameOf(from.Metadata.GetMethodDefinition(ran).GetDeclaringType())}";
    }

    /// <summary>The types of the project that .NET has loaded and no code names, and those with fields when something can read these by their names.</summary>
    /// <param name="loaded">The types of the tests and of the project that were loaded.</param>
    /// <param name="isProject">Whether an assembly, by its simple name, is part of the project.</param>
    public IEnumerable<CodeUse> Among(IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type)> loaded, Func<string, bool> isProject)
    {
        var all = loaded.ToDictionary(static t => KeyOf(t.Assembly, t.Type));
        // With a type .NET loads what its declaration names.
        while (_open.TryPop(out string? next))
            if (all.TryGetValue(next, out (CodeAssembly Assembly, TypeDefinitionHandle Type) named)) NameDeclared(named.Assembly, named.Assembly.Metadata.GetTypeDefinition(named.Type));
        foreach ((string key, (CodeAssembly assembly, TypeDefinitionHandle type)) in all.Where(t => isProject(t.Value.Assembly.Name)))
        {
            string name = assembly.NameOf(type), owner = ReplacedTest.OwnerOf(assembly, type);
            FieldDefinitionHandle[] fields = [.. assembly.Metadata.GetTypeDefinition(type).GetFields()];
            if (!_named.Contains(key)) yield return new CodeUse($"{name}, which it finds by its name", null, owner);
            else if (Reader is not null && fields.Length > 0 && !assembly.IsMadeByCompiler(type)) yield return new CodeUse($"a field of {name}, which it can find by its name with {Reader}", null, owner) { Fields = fields, IsOpen = true };
        }
    }

    internal static string? ReaderAt(CodeAssembly from, EntityHandle called)
    {
        MetadataReader metadata = from.Metadata;
        if (called.Kind == HandleKind.MethodDefinition)
        {
            MethodDefinition own = metadata.GetMethodDefinition((MethodDefinitionHandle)called);
            return own.GetCustomAttributes().Where(a => from.IsAttributeOfDotnet(a, "System.Runtime.CompilerServices.UnsafeAccessorAttribute")).Any(a => !IsForAMethod(metadata.GetBlobReader(metadata.GetCustomAttribute(a).Value)))
                ? $"[UnsafeAccessor] {metadata.GetString(own.Name)}" : null;
        }
        if (called.Kind != HandleKind.MemberReference || metadata.GetMemberReference((MemberReferenceHandle)called) is not { Parent.Kind: HandleKind.TypeReference } member) return null;
        string type = from.NameOf(member.Parent), name = metadata.GetString(member.Name);
        bool isWritten = type.StartsWith("System.Reflection.Emit.", StringComparison.Ordinal) && member.DecodeMethodSignature(NamedTypes.Provider, null).ParameterTypes.Any(p => p.Any(t => from.NameOf(t) == "System.Reflection.FieldInfo"));
        return isWritten || GivesAField(type, name) ? $"{type}.{name}" : null;
    }

    /// <summary>Whether a method of .NET gives or takes the value of a field that code has found.</summary>
    internal static bool GivesAField(string type, string name) => type == "System.Reflection.FieldInfo" && s_values.Contains(name);

    /// <summary>Whether an accessor leads to a method. That is seen when it runs.</summary>
    private static bool IsForAMethod(BlobReader attribute)
    {
        // A mark comes first, and then the kind.
        _ = attribute.ReadUInt16();
        return (UnsafeAccessorKind)attribute.ReadInt32() is UnsafeAccessorKind.Constructor or UnsafeAccessorKind.Method or UnsafeAccessorKind.StaticMethod;
    }

    private void Name(CodeAssembly from, MethodSignature<ImmutableArray<EntityHandle>> signature)
    {
        foreach (EntityHandle type in signature.ParameterTypes.Prepend(signature.ReturnType).SelectMany(static t => t)) Name(from, type);
    }

    private void Name(CodeAssembly from, EntityHandle token)
    {
        if (token.IsNil) return;
        MetadataReader metadata = from.Metadata;
        switch (token.Kind)
        {
            case HandleKind.TypeDefinition or HandleKind.TypeReference:
                if (KeyOf(from, token) is var key && _named.Add(key)) _open.Push(key);
                break;
            case HandleKind.TypeSpecification:
                foreach (EntityHandle type in metadata.GetTypeSpecification((TypeSpecificationHandle)token).DecodeSignature(NamedTypes.Provider, null)) Name(from, type);
                break;
            case HandleKind.MethodDefinition:
                MethodDefinition method = metadata.GetMethodDefinition((MethodDefinitionHandle)token);
                Name(from, method.GetDeclaringType());
                Name(from, method.DecodeSignature(NamedTypes.Provider, null));
                break;
            case HandleKind.FieldDefinition:
                FieldDefinition field = metadata.GetFieldDefinition((FieldDefinitionHandle)token);
                Name(from, field.GetDeclaringType());
                foreach (EntityHandle type in field.DecodeSignature(NamedTypes.Provider, null)) Name(from, type);
                break;
            case HandleKind.MethodSpecification:
                MethodSpecification generic = metadata.GetMethodSpecification((MethodSpecificationHandle)token);
                Name(from, generic.Method);
                foreach (EntityHandle type in generic.DecodeSignature(NamedTypes.Provider, null).SelectMany(static t => t)) Name(from, type);
                break;
            case HandleKind.MemberReference:
                MemberReference member = metadata.GetMemberReference((MemberReferenceHandle)token);
                Name(from, member.Parent);
                if (member.GetKind() == MemberReferenceKind.Method) Name(from, member.DecodeMethodSignature(NamedTypes.Provider, null));
                else foreach (EntityHandle type in member.DecodeFieldSignature(NamedTypes.Provider, null)) Name(from, type);
                break;
            default:
                break;
        }
    }

    private void NameDeclared(CodeAssembly from, TypeDefinition type)
    {
        MetadataReader metadata = from.Metadata;
        Name(from, type.GetDeclaringType());
        Name(from, type.BaseType);
        foreach (InterfaceImplementationHandle one in type.GetInterfaceImplementations()) Name(from, metadata.GetInterfaceImplementation(one).Interface);
        foreach (FieldDefinitionHandle field in type.GetFields()) Name(from, field);
        foreach (GenericParameterHandle parameter in type.GetGenericParameters().Concat(type.GetMethods().SelectMany(m => metadata.GetMethodDefinition(m).GetGenericParameters())))
            foreach (GenericParameterConstraintHandle constraint in metadata.GetGenericParameter(parameter).GetConstraints()) Name(from, metadata.GetGenericParameterConstraint(constraint).Type);
    }

    private static string KeyOf(CodeAssembly from, EntityHandle type) => $"{ReplacedTest.AssemblyOf(from, type)}, {from.NameOf(type)}";

    /// <summary>Finds the types that a signature names, the outermost first.</summary>
    private sealed class NamedTypes : ISignatureTypeProvider<ImmutableArray<EntityHandle>, object?>
    {
        public static readonly NamedTypes Provider = new();

        public ImmutableArray<EntityHandle> GetPrimitiveType(PrimitiveTypeCode typeCode) => [];

        public ImmutableArray<EntityHandle> GetTypeFromDefinition(MetadataReader reader, TypeDefinitionHandle handle, byte rawTypeKind) => [handle];

        public ImmutableArray<EntityHandle> GetTypeFromReference(MetadataReader reader, TypeReferenceHandle handle, byte rawTypeKind) => [handle];

        public ImmutableArray<EntityHandle> GetTypeFromSpecification(MetadataReader reader, object? genericContext, TypeSpecificationHandle handle, byte rawTypeKind)
            => reader.GetTypeSpecification(handle).DecodeSignature(this, genericContext);

        public ImmutableArray<EntityHandle> GetGenericInstantiation(ImmutableArray<EntityHandle> genericType, ImmutableArray<ImmutableArray<EntityHandle>> typeArguments)
            => [.. genericType, .. typeArguments.SelectMany(static t => t)];

        public ImmutableArray<EntityHandle> GetFunctionPointerType(MethodSignature<ImmutableArray<EntityHandle>> signature)
            => [.. signature.ReturnType, .. signature.ParameterTypes.SelectMany(static t => t)];

        public ImmutableArray<EntityHandle> GetSZArrayType(ImmutableArray<EntityHandle> elementType) => elementType;

        public ImmutableArray<EntityHandle> GetArrayType(ImmutableArray<EntityHandle> elementType, ArrayShape shape) => elementType;

        public ImmutableArray<EntityHandle> GetByReferenceType(ImmutableArray<EntityHandle> elementType) => elementType;

        public ImmutableArray<EntityHandle> GetPointerType(ImmutableArray<EntityHandle> elementType) => elementType;

        public ImmutableArray<EntityHandle> GetPinnedType(ImmutableArray<EntityHandle> elementType) => elementType;

        public ImmutableArray<EntityHandle> GetModifiedType(ImmutableArray<EntityHandle> modifier, ImmutableArray<EntityHandle> unmodifiedType, bool isRequired) => unmodifiedType;

        public ImmutableArray<EntityHandle> GetGenericMethodParameter(object? genericContext, int index) => [];

        public ImmutableArray<EntityHandle> GetGenericTypeParameter(object? genericContext, int index) => [];
    }
}
