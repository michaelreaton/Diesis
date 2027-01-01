// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Collections.Immutable;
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

    /// <summary>For each field of this assembly, the methods here that name it, and whether they write to it or make a reference to it there.</summary>
    public ILookup<FieldDefinitionHandle, (MethodDefinitionHandle Method, bool Writes)> UsesOfOwnFields => field ??= FindUsesOfOwnFields().Distinct().ToLookup(static u => u.Field, static u => (u.Method, u.Writes));

    private IEnumerable<(FieldDefinitionHandle Field, MethodDefinitionHandle Method, bool Writes)> FindUsesOfOwnFields()
    {
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address == 0) continue;
            foreach (CilInstruction instruction in CilCode.Read(BodyAt(address).GetILReader(), ""))
            {
                bool writes = instruction.Operation is ILOpCode.Ldflda or ILOpCode.Stfld or ILOpCode.Ldsflda or ILOpCode.Stsfld;
                if ((writes || instruction.Operation is ILOpCode.Ldfld or ILOpCode.Ldsfld) && CodeTypes.OwnFieldOf(this, CilStack.TokenOf(instruction)) is { } field) yield return (field, handle, writes);
            }
        }
    }

    /// <summary>The own fields that the code here shows to others as objects. C# does so in an expression tree.</summary>
    public HashSet<FieldDefinitionHandle> ShownFields => field ??= [.. FieldsNamedBy(static o => o == ILOpCode.Ldtoken).Keys];

    /// <summary>All texts in the code here. Reflection finds a field by its name, and some ways do not look at capital letters.</summary>
    public HashSet<string> Texts => field ??= AllTexts().ToHashSet(StringComparer.OrdinalIgnoreCase);

    private IEnumerable<string> AllTexts()
    {
        for (UserStringHandle next = Metadata.GetNextHandle(MetadataTokens.UserStringHandle(0)); !next.IsNil; next = Metadata.GetNextHandle(next)) yield return Metadata.GetUserString(next);
    }

    /// <summary>Whether the code here writes to fields that reflection has found, or makes code that can do so. No instruction says which these are.</summary>
    public bool SetsFoundFields => _setsFoundFields ??= NamesOneOf(SettersOfFields);

    /// <summary>Whether the code here asks for fields whose names it does not say.</summary>
    public bool FindsFields => _findsFields ??= NamesOneOf(FindersOfFields) || MethodsNamed("System.Linq.Expressions.Expression.Field").Any(f => f.DecodeMethodSignature(Types, CilContext.None).ParameterTypes.Any(static p => p.Is(PrimitiveTypeCode.String)));

    /// <summary>Whether the code here puts a field into an expression tree, which can write to it. C# does so for a variable around a lambda, and then the code has the name of the field.</summary>
    public bool PutsFieldsIntoExpressions => _putsFieldsIntoExpressions ??= NamesOneOf(FieldsInExpressions);

    /// <summary>Whether the code here asks a delegate for its object.</summary>
    public bool AsksForTargets => _asksForTargets ??= MethodsNamed("System.Delegate.get_Target").Any();

    private bool? _setsFoundFields, _findsFields, _putsFieldsIntoExpressions, _asksForTargets;

    private bool NamesOneOf(HashSet<string> names) => names.Any(n => MethodsNamed(n).Any());

    private IEnumerable<MemberReference> MethodsNamed(string name) => (_methodsNamed ??= Metadata.MemberReferences.Select(Metadata.GetMemberReference).Where(static m => m.Parent.Kind == HandleKind.TypeReference)
        .ToLookup(m => $"{NameOf(m.Parent)}.{Metadata.GetString(m.Name)}"))[name];

    private ILookup<string, MemberReference>? _methodsNamed;

    public static readonly HashSet<string> SettersOfFields =
    [
        "Microsoft.CSharp.RuntimeBinder.Binder.SetMember", "System.Linq.Expressions.Expression.Assign", "System.Linq.Expressions.Expression.MakeBinary", "System.Reflection.Emit.DynamicMethod..ctor",
        "System.Reflection.Emit.ILGenerator.Emit", "System.Reflection.FieldInfo.SetValue", "System.Reflection.FieldInfo.SetValueDirect", "System.Reflection.IReflect.InvokeMember", "System.Reflection.TypeDelegator.InvokeMember",
        "System.Runtime.Serialization.FormatterServices.PopulateObjectMembers", "System.Runtime.Serialization.ObjectManager.RecordFixup", "System.Type.InvokeMember", "System.TypedReference.MakeTypedReference",
    ];

    public static readonly HashSet<string> FindersOfFields =
    [
        "System.Linq.Expressions.Expression.PropertyOrField", "System.ModuleHandle.GetRuntimeFieldHandleFromMetadataToken", "System.ModuleHandle.ResolveFieldHandle", "System.Reflection.IReflect.GetField",
        "System.Reflection.IReflect.GetFields", "System.Reflection.IReflect.GetMember", "System.Reflection.IReflect.GetMembers", "System.Reflection.Module.GetField", "System.Reflection.Module.GetFields",
        "System.Reflection.Module.ResolveField", "System.Reflection.Module.ResolveMember", "System.Reflection.RuntimeReflectionExtensions.GetRuntimeField", "System.Reflection.RuntimeReflectionExtensions.GetRuntimeFields",
        "System.Reflection.TypeDelegator.GetField", "System.Reflection.TypeDelegator.GetFields", "System.Reflection.TypeDelegator.GetMember", "System.Reflection.TypeDelegator.GetMembers",
        "System.Reflection.TypeExtensions.GetDefaultMembers", "System.Reflection.TypeExtensions.GetField", "System.Reflection.TypeExtensions.GetFields", "System.Reflection.TypeExtensions.GetMember",
        "System.Reflection.TypeExtensions.GetMembers", "System.Reflection.TypeInfo.GetDeclaredField", "System.Reflection.TypeInfo.get_DeclaredFields", "System.Reflection.TypeInfo.get_DeclaredMembers",
        "System.Runtime.Serialization.FormatterServices.GetSerializableMembers", "System.Type.FindMembers", "System.Type.GetDefaultMembers", "System.Type.GetField", "System.Type.GetFields", "System.Type.GetMember",
        "System.Type.GetMembers",
    ];

    public static readonly HashSet<string> FieldsInExpressions =
    [
        "System.Linq.Expressions.Expression.Bind", "System.Linq.Expressions.Expression.Field", "System.Linq.Expressions.Expression.MakeMemberAccess", "System.Linq.Expressions.Expression.PropertyOrField",
    ];

    /// <summary>
    /// Whether the code here could write to a field of an object or a struct under the name of another one: with pointers, for which the compiler leaves a mark, or where it takes an object for one of another class. What the compiler writes for an array in
    /// a struct does not.
    /// </summary>
    public bool IsUnsafe => _isUnsafe ??= HasAttribute(Metadata.GetModuleDefinition().GetCustomAttributes(), "System.Security.UnverifiableCodeAttribute") || HasUncheckedCast();

    private bool? _isUnsafe;

    private bool HasUncheckedCast()
    {
        HashSet<EntityHandle> casts = [.. Enumerable.Range(1, Metadata.GetTableRowCount(TableIndex.MethodSpec)).Select(MetadataTokens.MethodSpecificationHandle).Where(c => IsUncheckedCast(c, CilContext.None)).Select(static c => (EntityHandle)c)];
        return casts.Count > 0 && Metadata.MethodDefinitions.Select(Metadata.GetMethodDefinition).Any(m => m.RelativeVirtualAddress != 0 && !IsForInlineArrays(m.GetDeclaringType())
            && CilCode.Read(BodyAt(m.RelativeVirtualAddress).GetILReader(), "").Exists(i => i.Operation is ILOpCode.Call or ILOpCode.Ldftn && casts.Contains(CilStack.TokenOf(i))));
    }

    /// <summary>
    /// Whether a call says of an object that it is of a class, and nobody checks that. The same for structs with objects in them, and for one that makes a span of a variable and can say that there are more behind it.
    /// </summary>
    /// <param name="call">The name of the method, with its type arguments.</param>
    /// <param name="context">What the type parameters stand for.</param>
    public bool IsUncheckedCast(MethodSpecificationHandle call, CilContext context)
    {
        MethodSpecification generic = Metadata.GetMethodSpecification(call);
        if (generic.Method.Kind != HandleKind.MemberReference) return false;
        MemberReference method = Metadata.GetMemberReference((MemberReferenceHandle)generic.Method);
        string name = Metadata.GetString(method.Name);
        bool isUnchecked = method.Parent.Kind == HandleKind.TypeReference && NameOf(method.Parent) switch
        {
            // These two do nothing to an object.
            "System.Runtime.CompilerServices.Unsafe" => name is not ("SizeOf" or "SkipInit"),
            "System.Runtime.InteropServices.MemoryMarshal" => name is "CreateSpan" or "CreateReadOnlySpan",
            _ => false,
        };
        return isUnchecked && generic.DecodeSignature(Types, context).Any(t => !Library.LoadedTypes.HoldsNoObject(t));
    }

    /// <summary>Whether the compiler has written a class for the arrays in structs. It knows what it does there.</summary>
    public bool IsForInlineArrays(TypeDefinitionHandle type) => NameOf(type) == "<PrivateImplementationDetails>";

    /// <summary>Whether this assembly names its own types as if they were those of another one. No compiler does so, and nobody looks for a field under such a name.</summary>
    public bool NamesItself => References.Contains(Name) || Metadata.TypeReferences.Any(r => Metadata.GetTypeReference(r).ResolutionScope.Kind == HandleKind.ModuleDefinition);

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

    /// <summary>
    /// <c>jmp</c>, <c>call</c>, <c>callvirt</c> and <c>ldtoken</c>, and the second bytes of <c>ldftn</c> and <c>ldvirtftn</c>, each with the name of a method behind it. From the token of a static constructor .NET makes an
    /// address to call. An expression tree has the token of a constructor for its <c>new</c>.
    /// </summary>
    private static readonly SearchValues<byte> Calls = SearchValues.Create([(byte)ILOpCode.Jmp, (byte)ILOpCode.Call, (byte)ILOpCode.Callvirt, (byte)ILOpCode.Ldtoken, (byte)((int)ILOpCode.Ldftn & 0xFF), (byte)((int)ILOpCode.Ldvirtftn & 0xFF)]);

    private (bool OfObjects, bool OfTypes) FindMadeAgain()
    {
        var constructors = new Dictionary<int, (EntityHandle Type, bool IsStatic)>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
            if (Metadata.GetMethodDefinition(handle) is var method && IsStaticOne(method.Name) is { } isStatic) constructors.Add(MetadataTokens.GetToken(handle), (method.GetDeclaringType(), isStatic));
        foreach (MemberReferenceHandle handle in Metadata.MemberReferences)
            if (Metadata.GetMemberReference(handle) is var reference && IsStaticOne(reference.Name) is { } isStatic) constructors.Add(MetadataTokens.GetToken(handle), (reference.Parent, isStatic));
        // The constructor of `object` does nothing, and for a struct the question is where the call writes, as with any other value.
        var counts = new Dictionary<EntityHandle, bool>();
        bool ofObjects = Accessors.Any(static a => a.Kind != UnsafeAccessorKind.Constructor && a.Name is null or ".ctor" or ".cctor"), ofTypes = ofObjects;
        foreach (TypeDefinitionHandle type in Metadata.TypeDefinitions)
        {
            // Under the name of a method of an interface.
            foreach (MethodImplementationHandle handle in Metadata.GetTypeDefinition(type).GetMethodImplementations())
                if (constructors.TryGetValue(MetadataTokens.GetToken(Metadata.GetMethodImplementation(handle).MethodBody), out (EntityHandle, bool IsStatic) made)) Note(made.IsStatic);
        }
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address != 0 && MayCallOne(CodeAt(address))) FindIn(handle, address);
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
            HashSet<EntityHandle>? structs = null;
            for (int i = 0; i < code.Count; i++)
            {
                if (code[i].Operation is not (ILOpCode.Jmp or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Ldtoken) || !Counts((int)code[i].Operand, out bool isStatic)) continue;
                if (code[i].Operation == ILOpCode.Ldtoken ? isStatic : isStatic || !(structs ??= StructsIn(handle, body)).Contains(constructors[(int)code[i].Operand].Type)) calls.Add((i, isStatic));
            }
            if (calls.Count > 0 && !calls.Exists(static c => c.IsStatic) && Declared(handle).IsConstructor && StaticFields.BeginsItsObject(this, code, body.ExceptionRegions, [.. calls.Select(static c => c.At)])) return;
            foreach ((int _, bool isStatic) in calls) Note(isStatic);
        }
    }

    /// <summary>
    /// What the methods with <c>[UnsafeAccessor]</c> reach: a constructor with which a new object is made, a method, or a field. Without a name or a kind, nobody can read which one.
    /// </summary>
    private List<(UnsafeAccessorKind? Kind, string? Name)> Accessors => field ??= FindAccessors();

    /// <summary>Whether <c>[UnsafeAccessor]</c> gives somebody here a reference to a field with a certain name, of whatever type.</summary>
    public bool ReachesField(string name) => Accessors.Any(a => a.Kind is null or UnsafeAccessorKind.Field or UnsafeAccessorKind.StaticField && (a.Name is null || a.Name == name));

    private List<(UnsafeAccessorKind?, string?)> FindAccessors() => [.. Metadata.MethodDefinitions.Select(AccessorOf).OfType<(UnsafeAccessorKind?, string?)>()];

    /// <summary>What a method with <c>[UnsafeAccessor]</c> reaches. Null for every other method.</summary>
    public (UnsafeAccessorKind? Kind, string? Name)? AccessorOf(MethodDefinitionHandle handle)
    {
        MethodDefinition method = Metadata.GetMethodDefinition(handle);
        if (method.RelativeVirtualAddress != 0) return null;
        foreach (CustomAttributeHandle attribute in method.GetCustomAttributes())
        {
            if (!IsAttributeOfDotnet(attribute, "System.Runtime.CompilerServices.UnsafeAccessorAttribute")) continue;
            // A mark, the kind, and how many names with a value follow. There is only one: `Name`. Without it the name is that of the method.
            BlobReader value = Metadata.GetBlobReader(Metadata.GetCustomAttribute(attribute).Value);
            try
            {
                _ = value.ReadUInt16();
                var kind = (UnsafeAccessorKind)value.ReadInt32();
                string? name = Metadata.GetString(method.Name);
                if (value.ReadUInt16() > 0)
                {
                    _ = value.ReadUInt16();
                    _ = value.ReadSerializedString();
                    name = value.ReadSerializedString();
                }
                return (kind, name);
            }
            catch (BadImageFormatException)
            {
                return (null, null);
            }
        }
        return null;
    }

    /// <summary>
    /// The types of other libraries that must be structs, or .NET does not run a method: it has a variable or a parameter of each, which is marked as one. The libraries do not have to be there. C# makes a struct in a
    /// variable with a call of its constructor.
    /// </summary>
    private HashSet<EntityHandle> StructsIn(MethodDefinitionHandle handle, MethodBodyBlock body)
    {
        IEnumerable<EntityHandle> types = Metadata.GetMethodDefinition(handle).DecodeSignature(MarkedStructs.Provider, null).ParameterTypes;
        if (!body.LocalSignature.IsNil) types = types.Concat(Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(MarkedStructs.Provider, null));
        return [.. types.Where(static t => !t.IsNil)];
    }

    /// <summary>Whether the type in the name of a constructor is a struct, or <c>object</c> itself. When its library is missing, only the mark of a generic struct says so, without which .NET does not take the type.</summary>
    private bool IsStructOrObject(EntityHandle type)
    {
        bool isMarked = false;
        try
        {
            if (type.Kind == HandleKind.TypeSpecification)
            {
                // Which types stand for its type parameters does not matter.
                BlobReader signature = Metadata.GetBlobReader(Metadata.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
                if (signature.ReadSignatureTypeCode() != SignatureTypeCode.GenericTypeInstance) return false;
                isMarked = signature.ReadCompressedInteger() == (int)SignatureTypeKind.ValueType;
                type = signature.ReadTypeHandle();
            }
            (CodeAssembly assembly, TypeDefinitionHandle found) = Resolve(type);
            return CodeTypes.IsStruct(assembly, found) || (assembly.Name == "System.Private.CoreLib" && assembly.NameOf(found) == "System.Object");
        }
        catch (NotModeledException)
        {
            return isMarked;
        }
        catch (BadImageFormatException)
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

    /// <summary>For a type in a signature: which one it is, if it stands there as a struct without type arguments.</summary>
    private sealed class MarkedStructs : ISignatureTypeProvider<EntityHandle, object?>
    {
        public static readonly MarkedStructs Provider = new();

        public EntityHandle GetTypeFromReference(MetadataReader reader, TypeReferenceHandle handle, byte rawTypeKind) => rawTypeKind == (byte)SignatureTypeKind.ValueType ? handle : default;

        public EntityHandle GetTypeFromDefinition(MetadataReader reader, TypeDefinitionHandle handle, byte rawTypeKind) => default;

        public EntityHandle GetTypeFromSpecification(MetadataReader reader, object? genericContext, TypeSpecificationHandle handle, byte rawTypeKind) => default;

        public EntityHandle GetPrimitiveType(PrimitiveTypeCode typeCode) => default;

        public EntityHandle GetGenericInstantiation(EntityHandle genericType, ImmutableArray<EntityHandle> typeArguments) => default;

        public EntityHandle GetFunctionPointerType(MethodSignature<EntityHandle> signature) => default;

        public EntityHandle GetSZArrayType(EntityHandle elementType) => default;

        public EntityHandle GetArrayType(EntityHandle elementType, ArrayShape shape) => default;

        public EntityHandle GetByReferenceType(EntityHandle elementType) => default;

        public EntityHandle GetPointerType(EntityHandle elementType) => default;

        public EntityHandle GetPinnedType(EntityHandle elementType) => default;

        public EntityHandle GetModifiedType(EntityHandle modifier, EntityHandle unmodifiedType, bool isRequired) => default;

        public EntityHandle GetGenericMethodParameter(object? genericContext, int index) => default;

        public EntityHandle GetGenericTypeParameter(object? genericContext, int index) => default;
    }
}
