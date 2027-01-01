// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Security.Cryptography;
using System.Text;

namespace Diesis.Proving;

/// <summary>A library whose file is not there, as far as the program names it.</summary>
/// <remarks>
/// <para>
/// A program says in its own file which types, methods and fields of other libraries it uses, and what these take and give. An assembly with just these is written here, so everything that reads types reads them as any others. No method
/// has code, so a model says of each call that nobody knows what it does.
/// </para>
/// <para>
/// What the program does not say stays unknown, and whoever asks for it is told so: what is above a class or an interface, which interfaces a struct has, and what is in a struct.
/// </para>
/// </remarks>
internal sealed class MissingLibrary
{
    /// <summary>What the name of an assembly ends with that stands for all that nobody knows about a library. No file has such a name.</summary>
    public const string Unknown = "?";

    /// <summary>Stands for all that a type of such a library may be derived from, or may have as interfaces. Nobody can say what it is.</summary>
    public static bool IsNobody(CilType type) => type is { Kind: CilTypeKind.Named, Text: Unknown, Assembly.IsMissing: true };

    /// <summary>Whether a type is one of a library whose file is not there.</summary>
    public static bool Has(CilType type) => (type.Kind == CilTypeKind.Generic ? type.Element! : type) is { Kind: CilTypeKind.Named, Assembly: { } from } named && !IsNobody(named) && from.Resolve(named.Handle).Assembly.IsMissing;

    /// <summary>What is known of such a type. Null for what the program does not say.</summary>
    /// <param name="type">The type, in the assembly that is written here.</param>
    /// <param name="question">One of the questions of <c>System.Type</c>.</param>
    public static bool? AnswerFor(TypeDefinition type, string question)
    {
        TypeAttributes said = type.Attributes;
        bool isStruct = (said & TypeAttributes.LayoutMask) == TypeAttributes.SequentialLayout, isInterface = (said & TypeAttributes.Interface) != 0, isDelegate = !isStruct && (said & TypeAttributes.Sealed) != 0;
        return question switch
        {
            "IsValueType" => isStruct ? true : isInterface || isDelegate || (said & IsSaidToBeClass) != 0 ? false : null,
            "IsEnum" => isInterface || isDelegate || (said & IsSaidToBeClass) != 0 ? false : null,
            // Of an interface, a signature says the same as of a class.
            "IsInterface" => isInterface ? true : isStruct || isDelegate ? false : null,
            "IsClass" => isDelegate ? true : isInterface || isStruct ? false : null,
            "IsPrimitive" or "IsArray" or "IsSZArray" => false,
            _ => null,
        };
    }

    private const TypeAttributes IsSaidToBeClass = TypeAttributes.SpecialName;

    private enum Kind
    {
        /// <summary>No signature has it: its static methods are called, or its name is used.</summary>
        NotSaid,

        /// <summary>A class or an interface.</summary>
        Class,
        Interface,
        Delegate,
        Struct,
    }

    /// <summary>A type that somebody names.</summary>
    private sealed class Named(string space, string name, Named? around)
    {
        public string Space { get; } = space;
        public string Name { get; } = name;
        public Named? Around { get; } = around;
        public Kind Kind { get; set; }
        public TypeDefinitionHandle Handle { get; set; }
        public List<(string Name, BlobHandle Signature, bool IsStatic)> Fields { get; } = [];
        public List<(string Name, BlobHandle Signature, bool IsStatic, int Parameters, int OpenTypes)> Methods { get; } = [];

        /// <summary>How many type parameters it has, with those of the types around it.</summary>
        public int OpenTypes => (Around?.OpenTypes ?? 0) + (Name.LastIndexOf('`') is >= 0 and var at && int.TryParse(Name.AsSpan(at + 1), out int count) ? count : 0);
    }

    private readonly string _name;
    private readonly MetadataBuilder _metadata = new();
    private readonly List<Named> _types = [];
    private readonly Dictionary<(Named? Around, string Space, string Name), Named> _byName = [];
    private readonly Dictionary<string, AssemblyReferenceHandle> _assemblies = [];
    private readonly Dictionary<(EntityHandle Scope, string Space, string Name), TypeReferenceHandle> _references = [];

    private MissingLibrary(string name) => _name = name;

    /// <summary>The assembly with what a program names of a library.</summary>
    /// <param name="library">The code of the program.</param>
    /// <param name="name">The name of the library.</param>
    public static CodeAssembly Read(CodeLibrary library, string name)
    {
        var missing = new MissingLibrary(name);
        List<Names> all = [.. library.Program.Where(a => !a.IsMissing && a.Metadata.AssemblyReferences.Any(r => a.Metadata.GetString(a.Metadata.GetAssemblyReference(r).Name) == name)).Select(a => new Names(missing, a))];
        foreach (Names one in all) one.ReadTypes();
        missing.NumberTypes();
        foreach (Names one in all) one.ReadMembers();
        return CodeAssembly.Written(library, missing.Write(), isMissing: true);
    }

    private Named Type(Named? around, string space, string name)
    {
        if (_byName.TryGetValue((around, space, name), out Named? known)) return known;
        _byName.Add((around, space, name), known = new Named(space, name, around));
        _types.Add(known);
        return known;
    }

    /// <summary>A type stands behind the one around it, as it does in the order in which it was found. The first one of a file is for what is in no type.</summary>
    private void NumberTypes()
    {
        for (int i = 0; i < _types.Count; i++) _types[i].Handle = MetadataTokens.TypeDefinitionHandle(i + 2);
    }

    private AssemblyReferenceHandle Assembly(string name)
    {
        if (!_assemblies.TryGetValue(name, out AssemblyReferenceHandle known))
            _assemblies.Add(name, known = _metadata.AddAssemblyReference(_metadata.GetOrAddString(name), new Version(0, 0, 0, 0), default, default, default, default));
        return known;
    }

    private TypeReferenceHandle Reference(EntityHandle scope, string space, string name)
    {
        if (!_references.TryGetValue((scope, space, name), out TypeReferenceHandle known))
            _references.Add((scope, space, name), known = _metadata.AddTypeReference(scope, _metadata.GetOrAddString(space), _metadata.GetOrAddString(name)));
        return known;
    }

    private byte[] Write()
    {
        var id = new Guid(SHA256.HashData(Encoding.UTF8.GetBytes("missing " + _name)).AsSpan(0, 16));
        _metadata.AddModule(0, _metadata.GetOrAddString(_name + ".dll"), _metadata.GetOrAddGuid(id), default, default);
        _metadata.AddAssembly(_metadata.GetOrAddString(_name), new Version(0, 0, 0, 0), default, default, default, AssemblyHashAlgorithm.None);
        _metadata.AddTypeDefinition(default, default, _metadata.GetOrAddString("<Module>"), default, MetadataTokens.FieldDefinitionHandle(1), MetadataTokens.MethodDefinitionHandle(1));
        AssemblyReferenceHandle core = Assembly("System.Private.CoreLib");
        var generic = new List<(EntityHandle Of, int Count)>();
        int field = 1, method = 1;
        foreach (Named type in _types)
        {
            TypeAttributes kind = type.Kind switch
            {
                Kind.Interface => TypeAttributes.Interface | TypeAttributes.Abstract,
                Kind.Struct => TypeAttributes.Sealed | TypeAttributes.SequentialLayout,
                Kind.Delegate => TypeAttributes.Sealed,
                Kind.Class => IsSaidToBeClass,
                _ => TypeAttributes.Class,
            };
            EntityHandle above = type.Kind switch
            {
                Kind.Interface => default,
                Kind.Struct => Reference(core, "System", "ValueType"),
                Kind.Delegate => Reference(core, "System", "MulticastDelegate"),
                _ => Nobody(),
            };
            _metadata.AddTypeDefinition(kind | (type.Around is null ? TypeAttributes.Public : TypeAttributes.NestedPublic), _metadata.GetOrAddString(type.Space), _metadata.GetOrAddString(type.Name), above,
                MetadataTokens.FieldDefinitionHandle(field), MetadataTokens.MethodDefinitionHandle(method));
            if (type.Around is { } around) _metadata.AddNestedType(type.Handle, around.Handle);
            // Which interfaces it has, nobody knows either.
            if (type.Kind is Kind.Interface or Kind.Struct) _metadata.AddInterfaceImplementation(type.Handle, Nobody());
            if (type.OpenTypes > 0) generic.Add((type.Handle, type.OpenTypes));
            foreach ((string name, BlobHandle signature, bool isStatic) in type.Fields)
            {
                _metadata.AddFieldDefinition(FieldAttributes.Public | (isStatic ? FieldAttributes.Static : 0), _metadata.GetOrAddString(name), signature);
                field++;
            }
            // It may have a static constructor, and what that does nobody knows.
            if (type.Fields.Exists(static f => f.IsStatic)) Add(".cctor", NoParameters(), isStatic: true, 0, 0);
            foreach ((string name, BlobHandle signature, bool isStatic, int parameters, int openTypes) in type.Methods)
                // Whether a class can have another one in the place of a method, the program does not say. `callvirt` asks the object, and `call` does not, so the two are not the same.
                Add(name, signature, isStatic, parameters, openTypes, type.Kind == Kind.Interface ? MethodAttributes.Virtual | MethodAttributes.Abstract | MethodAttributes.NewSlot
                    : !isStatic && name != ".ctor" && type.Kind is Kind.Class or Kind.NotSaid ? MethodAttributes.Virtual | MethodAttributes.NewSlot : 0);
        }
        foreach ((EntityHandle of, int count) in generic.OrderBy(static g => CodedIndex.TypeOrMethodDef(g.Of)))
            for (int i = 0; i < count; i++) _metadata.AddGenericParameter(of, GenericParameterAttributes.None, _metadata.GetOrAddString($"T{i}"), i);

        var file = new BlobBuilder();
        new ManagedPEBuilder(PEHeaderBuilder.CreateLibraryHeader(), new MetadataRootBuilder(_metadata), new BlobBuilder(), deterministicIdProvider: _ => new BlobContentId(id, 1)).Serialize(file);
        return file.ToArray();

        TypeReferenceHandle Nobody() => Reference(Assembly(_name + Unknown), "", Unknown);

        BlobHandle NoParameters()
        {
            var blob = new BlobBuilder();
            new BlobEncoder(blob).MethodSignature().Parameters(0, static r => r.Void(), static _ => { });
            return _metadata.GetOrAddBlob(blob);
        }

        void Add(string name, BlobHandle signature, bool isStatic, int parameters, int openTypes, MethodAttributes more = 0)
        {
            MethodAttributes attributes = more | MethodAttributes.Public | MethodAttributes.HideBySig | (isStatic ? MethodAttributes.Static : 0) | (name is ".ctor" or ".cctor" ? MethodAttributes.SpecialName | MethodAttributes.RTSpecialName : 0);
            MethodDefinitionHandle added = _metadata.AddMethodDefinition(attributes, MethodImplAttributes.IL, _metadata.GetOrAddString(name), signature, -1, MetadataTokens.ParameterHandle(1));
            if (openTypes > 0) generic.Add((added, openTypes));
            method++;
        }
    }

    /// <summary>What one assembly of the program names of the library.</summary>
    private sealed class Names(MissingLibrary missing, CodeAssembly from) : ISignatureTypeProvider<Named?, object?>
    {
        private readonly MetadataReader _from = from.Metadata;

        public void ReadTypes()
        {
            foreach (TypeReferenceHandle type in _from.TypeReferences) Of(type);
            // A signature says of each type whether it is a struct.
            foreach (FieldDefinitionHandle one in _from.FieldDefinitions) Try(() => _from.GetFieldDefinition(one).DecodeSignature(this, null));
            foreach (MethodDefinitionHandle one in _from.MethodDefinitions) Try(() => _from.GetMethodDefinition(one).DecodeSignature(this, null));
            foreach (MemberReferenceHandle one in _from.MemberReferences)
                Try(() => _ = _from.GetMemberReference(one) is var member && member.GetKind() == MemberReferenceKind.Field ? member.DecodeFieldSignature(this, null) : (object?)member.DecodeMethodSignature(this, null));
            for (int i = 1; i <= _from.GetTableRowCount(TableIndex.TypeSpec); i++) Try(() => _from.GetTypeSpecification(MetadataTokens.TypeSpecificationHandle(i)).DecodeSignature(this, null));
            for (int i = 1; i <= _from.GetTableRowCount(TableIndex.MethodSpec); i++) Try(() => _from.GetMethodSpecification(MetadataTokens.MethodSpecificationHandle(i)).DecodeSignature(this, null));
            for (int i = 1; i <= _from.GetTableRowCount(TableIndex.StandAloneSig); i++)
                Try(() => _ = _from.GetStandaloneSignature(MetadataTokens.StandaloneSignatureHandle(i)) is var alone && alone.GetKind() == StandaloneSignatureKind.LocalVariables ? alone.DecodeLocalSignature(this, null) : (object)alone.DecodeMethodSignature(this, null));
            foreach (TypeDefinitionHandle one in _from.TypeDefinitions)
                foreach (InterfaceImplementationHandle above in _from.GetTypeDefinition(one).GetInterfaceImplementations())
                    if (OfAny(_from.GetInterfaceImplementation(above).Interface) is { } type) type.Kind = Kind.Interface;
            foreach (MemberReferenceHandle one in _from.MemberReferences)
                if (_from.GetMemberReference(one) is var member && OfAny(member.Parent) is { Kind: Kind.Class or Kind.NotSaid } type && _from.GetString(member.Name) == ".ctor" && IsOfDelegate(member)) type.Kind = Kind.Delegate;
            // Only a struct is put into an object, and only a struct is taken out of one without its type being asked for.
            foreach (EntityHandle one in from.UsesOfOthers.Boxed)
                if (OfAny(one) is { Kind: Kind.NotSaid } type) type.Kind = Kind.Struct;
        }

        /// <summary>Only a delegate has a constructor for an object and the address of a method.</summary>
        private bool IsOfDelegate(MemberReference constructor)
        {
            BlobReader signature = _from.GetBlobReader(constructor.Signature);
            return signature.ReadBytes(signature.Length).AsSpan().SequenceEqual((byte[])[0x20, 2, (byte)SignatureTypeCode.Void, (byte)SignatureTypeCode.Object, (byte)SignatureTypeCode.IntPtr]);
        }

        public void ReadMembers()
        {
            foreach (MemberReferenceHandle handle in _from.MemberReferences)
            {
                MemberReference member = _from.GetMemberReference(handle);
                if (OfAny(member.Parent) is not { } type || Rewritten(member.Signature) is not { } blob) continue;
                string name = _from.GetString(member.Name);
                BlobReader signature = _from.GetBlobReader(member.Signature);
                SignatureHeader header = signature.ReadSignatureHeader();
                if (header.Kind == SignatureKind.Field)
                {
                    // Only the instructions say of a field whether it is static.
                    bool isStatic = from.UsesOfOthers.StaticFields.Contains(handle);
                    if (!type.Fields.Contains((name, blob, isStatic))) type.Fields.Add((name, blob, isStatic));
                    continue;
                }
                int openTypes = header.IsGeneric ? signature.ReadCompressedInteger() : 0;
                (string, BlobHandle, bool, int, int) method = (name, blob, !header.IsInstance, signature.ReadCompressedInteger(), openTypes);
                if (!type.Methods.Contains(method)) type.Methods.Add(method);
            }
        }

        /// <summary>The type of the library that a token names, itself or with type arguments.</summary>
        private Named? OfAny(EntityHandle type)
        {
            if (type.Kind == HandleKind.TypeReference) return Of((TypeReferenceHandle)type);
            if (type.Kind != HandleKind.TypeSpecification) return null;
            BlobReader blob = _from.GetBlobReader(_from.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
            return blob.ReadByte() == (byte)SignatureTypeCode.GenericTypeInstance && blob.ReadByte() is var _ && blob.ReadTypeHandle() is { Kind: HandleKind.TypeReference } declared ? Of((TypeReferenceHandle)declared) : null;
        }

        private Named? Of(TypeReferenceHandle handle)
        {
            TypeReference type = _from.GetTypeReference(handle);
            if (type.ResolutionScope.Kind == HandleKind.TypeReference) return Of((TypeReferenceHandle)type.ResolutionScope) is { } around ? missing.Type(around, "", _from.GetString(type.Name)) : null;
            return type.ResolutionScope.Kind == HandleKind.AssemblyReference && _from.GetString(_from.GetAssemblyReference((AssemblyReferenceHandle)type.ResolutionScope).Name) == missing._name
                ? missing.Type(null, _from.GetString(type.Namespace), _from.GetString(type.Name)) : null;
        }

        // ---- signatures with the numbers of the new assembly -----------------------------

        /// <summary>A signature of this assembly as the new one has it. Null when it names something that the library cannot know.</summary>
        private BlobHandle? Rewritten(BlobHandle signature)
        {
            BlobReader read = _from.GetBlobReader(signature);
            var write = new BlobBuilder();
            try
            {
                SignatureHeader header = read.ReadSignatureHeader();
                write.WriteByte(header.RawValue);
                if (header.Kind == SignatureKind.Field) return Copy(ref read, write) ? missing._metadata.GetOrAddBlob(write) : null;
                if (header.IsGeneric) write.WriteCompressedInteger(read.ReadCompressedInteger());
                int count = read.ReadCompressedInteger();
                write.WriteCompressedInteger(count);
                for (int i = 0; i <= count; i++)
                    if (!Copy(ref read, write)) return null;
                return missing._metadata.GetOrAddBlob(write);
            }
            catch (BadImageFormatException)
            {
                return null;
            }
        }

        private bool Copy(ref BlobReader read, BlobBuilder write)
        {
            byte code = read.ReadByte();
            write.WriteByte(code);
            switch ((SignatureTypeCode)code)
            {
                case SignatureTypeCode.Pointer or SignatureTypeCode.ByReference or SignatureTypeCode.SZArray or SignatureTypeCode.Pinned:
                    return Copy(ref read, write);
                case SignatureTypeCode.RequiredModifier or SignatureTypeCode.OptionalModifier:
                    return Token(ref read, write) && Copy(ref read, write);
                case SignatureTypeCode.GenericTypeParameter or SignatureTypeCode.GenericMethodParameter:
                    write.WriteCompressedInteger(read.ReadCompressedInteger());
                    return true;
                case SignatureTypeCode.GenericTypeInstance:
                    write.WriteByte(read.ReadByte());
                    if (!Token(ref read, write)) return false;
                    int count = read.ReadCompressedInteger();
                    write.WriteCompressedInteger(count);
                    for (int i = 0; i < count; i++)
                        if (!Copy(ref read, write)) return false;
                    return true;
                // A class or a struct.
                case (SignatureTypeCode)0x11 or (SignatureTypeCode)0x12:
                    return Token(ref read, write);
                case (>= SignatureTypeCode.Void and <= SignatureTypeCode.String) or SignatureTypeCode.TypedReference or SignatureTypeCode.IntPtr or SignatureTypeCode.UIntPtr or SignatureTypeCode.Object:
                    return true;
                // An array with several dimensions, or the address of a method.
                default:
                    return false;
            }
        }

        private bool Token(ref BlobReader read, BlobBuilder write)
        {
            EntityHandle type = read.ReadTypeHandle();
            if (type.Kind != HandleKind.TypeReference) return false;
            write.WriteCompressedInteger(CodedIndex.TypeDefOrRefOrSpec(Here((TypeReferenceHandle)type)));
            return true;
        }

        private EntityHandle Here(TypeReferenceHandle handle)
        {
            if (Of(handle) is { } own) return own.Handle;
            TypeReference type = _from.GetTypeReference(handle);
            EntityHandle scope = type.ResolutionScope.Kind switch
            {
                HandleKind.TypeReference => Here((TypeReferenceHandle)type.ResolutionScope),
                HandleKind.AssemblyReference => missing.Assembly(_from.GetString(_from.GetAssemblyReference((AssemblyReferenceHandle)type.ResolutionScope).Name)),
                _ => throw new BadImageFormatException(),
            };
            return missing.Reference(scope, _from.GetString(type.Namespace), _from.GetString(type.Name));
        }

        /// <summary>What is damaged says nothing. Whoever needs it is told so there.</summary>
        private static void Try(Action read)
        {
            try
            {
                read();
            }
            catch (BadImageFormatException)
            {
            }
        }

        // ---- what a signature says of a type ---------------------------------------------

        public Named? GetTypeFromReference(MetadataReader reader, TypeReferenceHandle handle, byte rawTypeKind)
        {
            if (Of(handle) is not { } type) return null;
            if (type.Kind == Kind.NotSaid && rawTypeKind is 0x11 or 0x12) type.Kind = rawTypeKind == 0x11 ? Kind.Struct : Kind.Class;
            return type;
        }

        public Named? GetTypeFromDefinition(MetadataReader reader, TypeDefinitionHandle handle, byte rawTypeKind) => null;
        public Named? GetTypeFromSpecification(MetadataReader reader, object? genericContext, TypeSpecificationHandle handle, byte rawTypeKind) => null;
        public Named? GetPrimitiveType(PrimitiveTypeCode typeCode) => null;
        public Named? GetSZArrayType(Named? elementType) => null;
        public Named? GetArrayType(Named? elementType, ArrayShape shape) => null;
        public Named? GetByReferenceType(Named? elementType) => null;
        public Named? GetPointerType(Named? elementType) => null;
        public Named? GetPinnedType(Named? elementType) => null;
        public Named? GetFunctionPointerType(MethodSignature<Named?> signature) => null;
        public Named? GetGenericInstantiation(Named? genericType, ImmutableArray<Named?> typeArguments) => null;
        public Named? GetGenericMethodParameter(object? genericContext, int index) => null;
        public Named? GetGenericTypeParameter(object? genericContext, int index) => null;
        public Named? GetModifiedType(Named? modifier, Named? unmodifiedType, bool isRequired) => null;
    }
}
