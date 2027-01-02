// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <summary>
/// Which own fields of an assembly may be null. For code that was compiled without <c>#nullable</c> nothing else says so. A field may be null unless there is a reason that it never is: nobody outside of the assembly can write to it, and
/// each method that does writes something that is there. That is what was made there, the object of the method, what a question or a use has shown to be there, an argument when all callers are known and hand over something that is there,
/// and the result of a method that gives only such values. For everything else there is no reason, also for what nobody has thought of. A field that somebody asks may be null whatever the reasons.
/// </summary>
/// <remarks>It can be too many, for a reason can be one that is not looked for. Then a model has a case that never comes.</remarks>
internal sealed partial class NullsInOldCode
{
    private readonly CodeAssembly _assembly;
    private readonly MetadataReader _metadata;
    private readonly bool _hasFriends;
    private readonly HashSet<FieldDefinitionHandle> _found = [];
    private readonly Dictionary<FieldDefinitionHandle, FieldSort> _sorts = [];
    private readonly Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>> _readers = [];
    private readonly Dictionary<MethodDefinitionHandle, HashSet<MethodDefinitionHandle>> _callers = [];

    /// <summary>The arguments of each method that may be null, one bit for each as in <see cref="Value.Arguments"/>.</summary>
    private readonly Dictionary<MethodDefinitionHandle, ulong> _given = [];

    /// <summary>The arguments that a method gives back.</summary>
    private readonly Dictionary<MethodDefinitionHandle, ulong> _giveArguments = [];

    /// <summary>The methods that may give back a null of their own.</summary>
    private readonly HashSet<MethodDefinitionHandle> _giveNull = [];

    /// <summary>The arguments that are places into which a method may write null.</summary>
    private readonly Dictionary<MethodDefinitionHandle, ulong> _writeNull = [];

    /// <summary>The arguments that are there whenever a method ends, since it has asked for them or used them.</summary>
    private readonly Dictionary<MethodDefinitionHandle, ulong> _checked = [];

    /// <summary>What a constructor does with its object before it ends, and a method that it calls.</summary>
    private readonly Dictionary<MethodDefinitionHandle, UseOfObject> _uses = [];

    /// <summary>Whether .NET runs code for an object of a type when nobody has it any more, also when its constructor did not come to its end.</summary>
    private Dictionary<TypeDefinitionHandle, bool>? _haveFinalizer;
    private readonly Queue<MethodDefinitionHandle> _open = new();
    private readonly HashSet<MethodDefinitionHandle> _isOpen = [];
    private readonly Dictionary<EntityHandle, (FieldDefinitionHandle? Own, bool MayBeNull, bool IsStatic)> _fields = [];
    private readonly Dictionary<(EntityHandle Token, bool IsVirtual), CalledMethod> _called = [];

    /// <summary>Which arguments of a method can be null, and which are places.</summary>
    private readonly Dictionary<MethodDefinitionHandle, (ulong CanBeNull, ulong Places)> _shapes = [];

    /// <summary>Whether a method has an end. One that only throws has none.</summary>
    private readonly Dictionary<MethodDefinitionHandle, bool> _ends = [];
    private int _depth;

    private enum FieldSort { Value, Reference, TypeParameter, NeverNull }

    [Flags]
    private enum Kinds { None = 0, MayBeNull = 1, IsNull = 2, IsThis = 4, MayBeThis = 8, IsPlace = 16, SaysThere = 32 }

    /// <summary>What a value is.</summary>
    /// <param name="Is">
    /// Whether it may be null for another reason than that an argument is; whether it is null for certain; whether it is the object of the method, or may be it; whether it is the place of a field and not what is in it; and for an answer, whether it is
    /// yes when the other value is there.
    /// </param>
    /// <param name="Id">Where it comes from, which is the same for all copies: the number of an argument, or behind these the place of an instruction. -1 when it can come from several.</param>
    /// <param name="Arguments">The arguments that it can be, one bit for each. The last bit stands for all from the 64th on.</param>
    /// <param name="Asks">For a truth value, the one about which it is an answer, or -1.</param>
    /// <param name="Inner">The value from which <c>as</c> or a box has made this one, or the one that it asks. It is there when this one is. -1 when there is none.</param>
    /// <param name="Fields">The fields that it can come from.</param>
    private readonly record struct Value(Kinds Is, int Id, ulong Arguments, int Asks, int Inner, ImmutableHashSet<FieldDefinitionHandle> Fields)
    {
        public bool IsNull => (Is & Kinds.IsNull) != 0;
        public bool IsThis => (Is & Kinds.IsThis) != 0;
        public bool IsPlace => (Is & Kinds.IsPlace) != 0;
        public bool SaysThere => (Is & Kinds.SaysThere) != 0;
    }

    /// <summary>What is known before an instruction.</summary>
    /// <param name="Stack">The values on the stack.</param>
    /// <param name="Variables">The arguments, and behind them the local variables.</param>
    /// <param name="Written">In a constructor, the fields that it has written on every way up to there.</param>
    /// <param name="Checked">The arguments that are there on every way up to there.</param>
    private sealed record State(List<Value> Stack, Value[] Variables, ImmutableHashSet<FieldDefinitionHandle> Written, ulong Checked);

    /// <param name="Own">The method, when it is one of the assembly.</param>
    /// <param name="IsCertain">Whether that is the code that runs, and no other method can stand in its place.</param>
    /// <param name="MayGiveNull">Whether it may give null, when its own code does not say so.</param>
    /// <param name="Gives">The field that it only gives.</param>
    /// <param name="Asks">What it asks about its arguments.</param>
    /// <param name="IsConstructorOf">The type when it is a constructor of the assembly.</param>
    /// <param name="Outside">The method when it is a constructor of another assembly.</param>
    private sealed record CalledMethod(MethodDefinitionHandle? Own, bool IsCertain, bool MayGiveNull, FieldDefinitionHandle? Gives, Question Asks, TypeDefinitionHandle? IsConstructorOf, CilMethod? Outside);

    /// <param name="IsOut">Whether code that is not known can see the object: a method lays it somewhere, hands it on, or calls an override.</param>
    /// <param name="Read">The fields of the object that it reads without having written them before.</param>
    /// <param name="Written">Those that it has written on each way to its end.</param>
    /// <param name="CanFail">Whether an exception can come before its end.</param>
    private sealed record UseOfObject(bool IsOut, ImmutableHashSet<FieldDefinitionHandle> Read, ImmutableHashSet<FieldDefinitionHandle> Written, bool CanFail);

    private static readonly UseOfObject NothingKnown = new(true, [], [], true);

    /// <summary>What a walk through a method is for: to find the fields that may be null, to find the arguments that it has checked at its end, what it does with its own object, or the arguments about which it asks.</summary>
    private enum Aim { Fields, Checks, Object, Questions }

    private enum Question { None, IsNull, MustBeThere, AreEqual, AreNotEqual }

    public NullsInOldCode(CodeAssembly assembly) => (_assembly, _metadata, _hasFriends) = (assembly, assembly.Metadata, CodeTypes.HasFriends(assembly));

    private static ulong BitOf(int argument) => 1UL << Math.Min(argument, 63);

    /// <summary>The fields of an assembly that may be null.</summary>
    public static HashSet<FieldDefinitionHandle> FieldsOf(CodeAssembly assembly)
    {
        NullsInOldCode nulls = assembly.Nulls;
        foreach (TypeDefinitionHandle type in assembly.Metadata.TypeDefinitions) nulls.Begin(type);
        foreach (MethodDefinitionHandle method in assembly.Metadata.MethodDefinitions) nulls.Open(method);
        try
        {
            nulls.LookAtAll();
            nulls.FindReadTooEarly();
            nulls.LookAtAll();
        }
        catch (Exception problem) when (IsUnreadable(problem))
        {
            // There is code that not even says what it names.
            nulls._found.UnionWith(nulls._sorts.Where(static f => f.Value == FieldSort.Reference).Select(static f => f.Key));
        }
        // One type argument with null says nothing about the others: a `Pair<Item>` has none because there is a `Pair<Item?>`.
        nulls._found.RemoveWhere(f => nulls._sorts[f] == FieldSort.TypeParameter);
        return nulls._found;
    }

    private void LookAtAll()
    {
        while (_open.TryDequeue(out MethodDefinitionHandle method))
        {
            _isOpen.Remove(method);
            try
            {
                new Walk(this, method, Aim.Fields).Run();
            }
            catch (Exception problem) when (IsUnreadable(problem))
            {
                Distrust(method);
            }
        }
    }

    private static bool IsUnreadable(Exception problem) => problem is NotModeledException or BadImageFormatException or InvalidCastException;

    /// <summary>A method has code that nobody can follow, and no compiler writes. Then it does the worst with everything that it names.</summary>
    private void Distrust(MethodDefinitionHandle method)
    {
        foreach (CilInstruction instruction in CilCode.Read(_assembly.BodyAt(_metadata.GetMethodDefinition(method).RelativeVirtualAddress).GetILReader(), ""))
            if (instruction.Operation is ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Ldtoken)
                LetGo(CilStack.TokenOf(instruction));
        if (!_giveNull.Add(method)) return;
        _writeNull[method] = ulong.MaxValue;
        OpenAll(_callers.GetValueOrDefault(method));
        // One that is called by a constructor is handed its object.
        if (!CilMethod.IsNamedByTheRuntime(_metadata.GetMethodDefinition(method))) return;
        TypeDefinitionHandle type = _metadata.GetMethodDefinition(method).GetDeclaringType();
        FindAll(type);
        foreach (TypeDefinitionHandle above in Above(type)) FindAll(above);
    }

    /// <summary>The fields of a type for which there is no reason from the start.</summary>
    private void Begin(TypeDefinitionHandle handle)
    {
        TypeDefinition type = _metadata.GetTypeDefinition(handle);
        bool isStruct = type.BaseType.Kind is HandleKind.TypeReference or HandleKind.TypeDefinition && !type.BaseType.IsNil && _assembly.NameOf(type.BaseType) == "System.ValueType";
        // The struct with the variables of a local function gets them from the method that makes it.
        isStruct &= !_assembly.HasHiddenName(handle);
        // Two fields can be one place.
        bool isOfPlaces = (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
        // What a class below computes for `base(...)` can fail, and then there is an object whose constructor here has not run.
        bool isNeverFilled = IsOpenBelow(handle) && HasFinalizer(handle);
        bool isSeen = IsSeen(handle), hasInitializer = type.GetMethods().Any(m => _metadata.GetString(_metadata.GetMethodDefinition(m).Name) == ".cctor");
        foreach (FieldDefinitionHandle field in type.GetFields())
        {
            FieldDefinition definition = _metadata.GetFieldDefinition(field);
            BlobReader signature = _metadata.GetBlobReader(definition.Signature);
            signature.ReadSignatureHeader();
            FieldSort sort = (definition.Attributes & FieldAttributes.Literal) != 0 ? FieldSort.Value : SortOf(ref signature);
            int said = sort == FieldSort.Value ? 0 : _assembly.SaidOfNull(field);
            _sorts.Add(field, sort == FieldSort.Reference && said == 1 ? FieldSort.NeverNull : sort);
            if (sort == FieldSort.Value) continue;
            bool isStatic = (definition.Attributes & FieldAttributes.Static) != 0;
            // A struct is there without a constructor, with null in all of its fields. So is what a static field has before something writes it, which for `[ThreadStatic]` is so in each thread but one.
            if (said == 2 || isOfPlaces || ((isStruct || isNeverFilled) && !isStatic) || _assembly.ReachesField(_metadata.GetString(definition.Name)) || (isStatic && (!hasInitializer || _assembly.HasAttributeOfDotnet(definition.GetCustomAttributes(), "System.ThreadStaticAttribute")))
                || (isSeen && (definition.Attributes & FieldAttributes.InitOnly) == 0 && IsOpenTo((int)(definition.Attributes & FieldAttributes.FieldAccessMask)))) Find(field);
        }
    }

    /// <summary>Whether code of another assembly can name a type.</summary>
    private bool IsSeen(TypeDefinitionHandle type)
    {
        for (; !type.IsNil; type = _metadata.GetTypeDefinition(type).GetDeclaringType())
        {
            switch (_metadata.GetTypeDefinition(type).Attributes & TypeAttributes.VisibilityMask)
            {
                case TypeAttributes.Public or TypeAttributes.NestedPublic or TypeAttributes.NestedFamily or TypeAttributes.NestedFamORAssem:
                case TypeAttributes.NotPublic or TypeAttributes.NestedAssembly or TypeAttributes.NestedFamANDAssem when _hasFriends:
                    continue;
                default:
                    return false;
            }
        }
        return true;
    }

    /// <summary>The same for what stands in a type that it can name.</summary>
    /// <param name="access">The access, which has the same numbers for fields and methods.</param>
    private bool IsOpenTo(int access) => (FieldAttributes)access is FieldAttributes.Public or FieldAttributes.Family or FieldAttributes.FamORAssem || (_hasFriends && (FieldAttributes)access is FieldAttributes.Assembly or FieldAttributes.FamANDAssem);

    private static FieldSort SortOf(ref BlobReader signature)
    {
        int code = signature.ReadCompressedInteger();
        for (; code is (int)SignatureTypeCode.OptionalModifier or (int)SignatureTypeCode.RequiredModifier; code = signature.ReadCompressedInteger()) signature.ReadTypeHandle();
        // In front of the name of a type stands whether it is a class or a struct.
        if (code == (int)SignatureTypeCode.GenericTypeInstance) code = signature.ReadCompressedInteger();
        return code switch
        {
            (int)SignatureTypeCode.String or (int)SignatureTypeCode.Object or (int)SignatureTypeCode.SZArray or (int)SignatureTypeCode.Array or (int)SignatureTypeKind.Class => FieldSort.Reference,
            (int)SignatureTypeCode.GenericTypeParameter or (int)SignatureTypeCode.GenericMethodParameter => FieldSort.TypeParameter,
            _ => FieldSort.Value,
        };
    }

    /// <summary>What a method gives, and how many parameters it has.</summary>
    private static (FieldSort Gives, int Parameters) SignatureOf(CodeAssembly assembly, MethodDefinition method)
    {
        BlobReader signature = assembly.Metadata.GetBlobReader(method.Signature);
        if (signature.ReadSignatureHeader().IsGeneric) signature.ReadCompressedInteger();
        int parameters = signature.ReadCompressedInteger();
        return (SortOf(ref signature), parameters);
    }

    private void Open(MethodDefinitionHandle method)
    {
        if (_isOpen.Add(method)) _open.Enqueue(method);
    }

    private void OpenAll(HashSet<MethodDefinitionHandle>? methods)
    {
        foreach (MethodDefinitionHandle method in methods ?? []) Open(method);
    }

    /// <summary>Notes that a field may be null. Then the methods that read it are looked at again.</summary>
    private void Find(FieldDefinitionHandle field)
    {
        // What C# says about a field is a promise.
        if (_sorts[field] is FieldSort.Value or FieldSort.NeverNull || !_found.Add(field)) return;
        OpenAll(_readers.GetValueOrDefault(field));
    }

    private void FindAll(TypeDefinitionHandle type)
    {
        foreach (FieldDefinitionHandle field in _metadata.GetTypeDefinition(type).GetFields()) Find(field);
    }

    /// <summary>Notes that an argument of a method may be null. Then the method is looked at again.</summary>
    private void Give(MethodDefinitionHandle method, ulong arguments)
    {
        ulong known = _given.GetValueOrDefault(method);
        if ((arguments & ~known) == 0) return;
        _given[method] = known | arguments;
        Open(method);
    }

    private static void Note<TKey>(Dictionary<TKey, HashSet<MethodDefinitionHandle>> all, TKey key, MethodDefinitionHandle method) where TKey : struct
    {
        if (!all.TryGetValue(key, out HashSet<MethodDefinitionHandle>? methods)) all.Add(key, methods = []);
        methods.Add(method);
    }

    private (FieldDefinitionHandle? Own, bool MayBeNull, bool IsStatic) FieldAt(CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        if (_fields.TryGetValue(token, out (FieldDefinitionHandle?, bool, bool) known)) return known;
        try
        {
            (CodeAssembly assembly, FieldDefinitionHandle field) = CodeTypes.FieldOf(_assembly, token);
            FieldDefinition definition = assembly.Metadata.GetFieldDefinition(field);
            bool isStatic = (definition.Attributes & FieldAttributes.Static) != 0;
            BlobReader signature = assembly.Metadata.GetBlobReader(definition.Signature);
            signature.ReadSignatureHeader();
            // What C# says of a field of a type parameter is not about null in the argument for it: `pair.Item1` can be null.
            known = assembly == _assembly ? (field, false, isStatic) : (null, SortOf(ref signature) == FieldSort.TypeParameter || assembly.SaidOfNull(field) != 1, isStatic);
        }
        catch (NotModeledException) when (OwnTypeOf(token) is null)
        {
            known = (null, true, true);
        }
        _fields.Add(token, known);
        return known;
    }

    private CalledMethod MethodAt(CilInstruction instruction)
    {
        (EntityHandle, bool) key = (CilStack.TokenOf(instruction), instruction.Operation == ILOpCode.Callvirt);
        if (_called.TryGetValue(key, out CalledMethod? known)) return known;
        CilMethod method;
        try
        {
            method = CilMethod.Resolve(_assembly, key.Item1, CilContext.None);
        }
        catch (NotModeledException)
        {
            // It can be one of several of this assembly with the same name, when the library of a type is not there. Then each of them may get null.
            if (OwnTypeOf(key.Item1) is { } own) GiveAll(own, NameOf(key.Item1));
            _called.Add(key, known = new CalledMethod(null, false, true, null, Question.None, null, null));
            return known;
        }
        MethodDefinition definition = method.Assembly.Metadata.GetMethodDefinition(method.Handle);
        // What C# says of a result of a type parameter is not about null in the argument for it.
        FieldSort gives = SignatureOf(method.Assembly, definition).Gives;
        bool isPromised = gives == FieldSort.Value || (gives == FieldSort.Reference && method.Assembly.SaidOfNull(method.Handle) == 1);
        if (method.Assembly != _assembly)
        {
            known = new CalledMethod(null, false, !isPromised, null, QuestionOf(method, definition), null, method.Name == ".ctor" ? method : null);
        }
        else
        {
            TypeDefinitionHandle type = definition.GetDeclaringType();
            // For a static one of an interface, the type says which code runs.
            bool isCertain = (!key.Item2 && !(method.IsStatic && (definition.Attributes & MethodAttributes.Virtual) != 0)) || (definition.Attributes & MethodAttributes.Virtual) == 0 || (definition.Attributes & MethodAttributes.Final) != 0 || (_metadata.GetTypeDefinition(type).Attributes & TypeAttributes.Sealed) != 0;
            bool hasCode = definition.RelativeVirtualAddress != 0;
            known = new CalledMethod(method.Handle, isCertain && hasCode, !(isCertain && hasCode) && !isPromised, _assembly.FieldGivenBy(method.Handle), Question.None,
                CilMethod.IsNamedByTheRuntime(definition) && !method.IsStatic ? type : null, null);
        }
        _called.Add(key, known);
        return known;
    }

    /// <summary>The type of this assembly in which a field or method stands that a token names. Null when it stands in another assembly, or in one of the types that .NET makes, as that of an array.</summary>
    private TypeDefinitionHandle? OwnTypeOf(EntityHandle token)
    {
        if (token.Kind == HandleKind.MethodSpecification) token = _metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method;
        if (token.Kind == HandleKind.MethodDefinition) return _metadata.GetMethodDefinition((MethodDefinitionHandle)token).GetDeclaringType();
        if (token.Kind == HandleKind.FieldDefinition) return _metadata.GetFieldDefinition((FieldDefinitionHandle)token).GetDeclaringType();
        return OwnType(_metadata.GetMemberReference((MemberReferenceHandle)token).Parent);
    }

    /// <summary>The type of this assembly that is named, whatever its type arguments are. Null when it is another one.</summary>
    private TypeDefinitionHandle? OwnType(EntityHandle type)
    {
        if (type.Kind == HandleKind.TypeSpecification)
        {
            BlobReader signature = _metadata.GetBlobReader(_metadata.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
            if (signature.ReadSignatureTypeCode() != SignatureTypeCode.GenericTypeInstance) return null;
            signature.ReadCompressedInteger();
            type = signature.ReadTypeHandle();
        }
        if (type.Kind == HandleKind.TypeDefinition) return (TypeDefinitionHandle)type;
        while (type.Kind == HandleKind.TypeReference) type = _metadata.GetTypeReference((TypeReferenceHandle)type).ResolutionScope;
        // No compiler names a type of its own file like one of another.
        return type.Kind == HandleKind.AssemblyReference ? null : throw new BadImageFormatException();
    }

    /// <summary>The code has the name of a field or method, and nobody knows what it does with that.</summary>
    private void LetGo(EntityHandle token)
    {
        if (token.Kind is not (HandleKind.FieldDefinition or HandleKind.MethodDefinition or HandleKind.MethodSpecification or HandleKind.MemberReference) || OwnTypeOf(token) is not { } own) return;
        string name = token.Kind == HandleKind.FieldDefinition ? _metadata.GetString(_metadata.GetFieldDefinition((FieldDefinitionHandle)token).Name) : NameOf(token);
        foreach (FieldDefinitionHandle field in _metadata.GetTypeDefinition(own).GetFields().Where(f => _metadata.GetString(_metadata.GetFieldDefinition(f).Name) == name)) Find(field);
        GiveAll(own, name);
    }

    /// <summary>Each method of a type with a name may get null.</summary>
    private void GiveAll(TypeDefinitionHandle type, string name)
    {
        foreach (MethodDefinitionHandle method in _metadata.GetTypeDefinition(type).GetMethods().Where(m => _metadata.GetString(_metadata.GetMethodDefinition(m).Name) == name)) Give(method, ulong.MaxValue);
    }

    private string NameOf(EntityHandle token)
    {
        if (token.Kind == HandleKind.MethodSpecification) token = _metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method;
        return _metadata.GetString(token.Kind == HandleKind.MethodDefinition ? _metadata.GetMethodDefinition((MethodDefinitionHandle)token).Name : _metadata.GetMemberReference((MemberReferenceHandle)token).Name);
    }

    private (ulong CanBeNull, ulong Places) ShapeOf(MethodDefinitionHandle handle)
    {
        if (_shapes.TryGetValue(handle, out (ulong, ulong) known)) return known;
        MethodDefinition method = _metadata.GetMethodDefinition(handle);
        (ulong canBeNull, ulong places) = (0, 0);
        int number = (method.Attributes & MethodAttributes.Static) != 0 ? 0 : 1;
        foreach (CilType type in method.DecodeSignature(_assembly.Types, CilContext.None).ParameterTypes)
        {
            if (type.IsPlace) places |= BitOf(number);
            else if (type.IsReference || type.Kind == CilTypeKind.Other || type.Is(PrimitiveTypeCode.String) || type.Is(PrimitiveTypeCode.Object)) canBeNull |= BitOf(number);
            number++;
        }
        _shapes.Add(handle, known = (canBeNull, places));
        return known;
    }

    /// <summary>Whether what an instruction names is a struct or an enum that is no <c>int?</c>. A box of it is there.</summary>
    private bool IsStruct(EntityHandle type)
    {
        if (type.Kind is not (HandleKind.TypeReference or HandleKind.TypeDefinition)) return false;
        try
        {
            (CodeAssembly assembly, TypeDefinitionHandle handle) = _assembly.Resolve(type);
            EntityHandle up = assembly.Metadata.GetTypeDefinition(handle).BaseType;
            return !up.IsNil && up.Kind is HandleKind.TypeReference or HandleKind.TypeDefinition && assembly.NameOf(up) is "System.ValueType" or "System.Enum" && assembly.NameOf(handle) is not ("System.Enum" or "System.Nullable`1");
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>What a method of .NET asks. A type of the program can have the name of one of .NET, and its method can ask for something else.</summary>
    private static Question QuestionOf(CilMethod method, MethodDefinition definition)
    {
        if (!method.IsStatic || method.Assembly.Name != "System.Private.CoreLib") return Question.None;
        return (method.Assembly.NameOf(definition.GetDeclaringType()), method.Name) switch
        {
            ("System.String", "IsNullOrEmpty" or "IsNullOrWhiteSpace") => Question.IsNull,
            ("System.ArgumentNullException", "ThrowIfNull") or ("System.ArgumentException", "ThrowIfNullOrEmpty" or "ThrowIfNullOrWhiteSpace") => Question.MustBeThere,
            ("System.Object", "ReferenceEquals" or "Equals") or ("System.String" or "System.Type" or "System.Delegate" or "System.MulticastDelegate", "op_Equality") => Question.AreEqual,
            ("System.String" or "System.Type" or "System.Delegate" or "System.MulticastDelegate", "op_Inequality") => Question.AreNotEqual,
            _ => Question.None,
        };
    }

    /// <summary>The arguments that are there whenever a method ends. Methods that call each other are followed a few steps deep.</summary>
    private ulong CheckedBy(MethodDefinitionHandle method)
    {
        if (_checked.TryGetValue(method, out ulong known)) return known;
        if (_depth > 3) return 0;
        // While it is looked at, nothing is known of it.
        _checked.Add(method, 0);
        Look(method, Aim.Checks);
        return _checked[method];
    }

    /// <summary>What a method does with the object on which it is called, while the constructor of that one still runs. For a static one, that is its first argument.</summary>
    private UseOfObject UseIn(MethodDefinitionHandle method)
    {
        if (_uses.TryGetValue(method, out UseOfObject? known)) return known;
        if (_depth > 100) return NothingKnown;
        // While it is looked at, nothing is known of it.
        _uses.Add(method, NothingKnown);
        Look(method, Aim.Object);
        return _uses[method];
    }

    /// <summary>What the constructor of a base class in another assembly does with the object. It can call what the class here has in the place of one of its methods. Of the fields here it knows nothing.</summary>
    private static UseOfObject UseInBase(CilMethod constructor)
    {
        try
        {
            UseOfObject use = constructor.Assembly.Nulls.UseIn(constructor.Handle);
            return new UseOfObject(use.IsOut, [], [], use.CanFail);
        }
        catch (Exception problem) when (IsUnreadable(problem))
        {
            return NothingKnown;
        }
    }

    private void Look(MethodDefinitionHandle method, Aim aim)
    {
        _depth++;
        try
        {
            new Walk(this, method, aim).Run();
        }
        catch (Exception problem) when (IsUnreadable(problem))
        {
            // It stays at what is said of a method of which nothing is known.
        }
        finally
        {
            _depth--;
        }
    }

    private bool HasFinalizer(TypeDefinitionHandle type)
    {
        _haveFinalizer ??= FindFinalizers();
        if (_haveFinalizer.TryGetValue(type, out bool known)) return known;
        try
        {
            // The root has an empty one.
            known = VirtualMethods.FromTheRoot(_assembly, type, []).Skip(1).Any(static t => LoadedTypes.FinalizerIn(t.Assembly, t.Assembly.Metadata.GetTypeDefinition(t.Type)) is not null);
        }
        catch (NotModeledException)
        {
            // The library with a class above is not there.
            known = true;
        }
        _haveFinalizer.Add(type, known);
        return known;
    }

    /// <summary>Whether another assembly can have a class that is derived from a type.</summary>
    private bool IsOpenBelow(TypeDefinitionHandle type) => IsSeen(type) && (_metadata.GetTypeDefinition(type).Attributes & TypeAttributes.Sealed) == 0
        && _metadata.GetTypeDefinition(type).GetMethods().Select(_metadata.GetMethodDefinition).Any(m => _metadata.StringComparer.Equals(m.Name, ".ctor") && IsOpenTo((int)(m.Attributes & MethodAttributes.MemberAccessMask)));

    /// <summary>The classes with a finalizer, and those above them: an object is one of each class above its own, too, and has the fields of those.</summary>
    private Dictionary<TypeDefinitionHandle, bool> FindFinalizers()
    {
        var found = new Dictionary<TypeDefinitionHandle, bool>();
        foreach (TypeDefinitionHandle type in _metadata.TypeDefinitions)
        {
            if (LoadedTypes.FinalizerIn(_assembly, _metadata.GetTypeDefinition(type)) is null) continue;
            found[type] = true;
            foreach (TypeDefinitionHandle above in Above(type)) found[above] = true;
        }
        return found;
    }

    /// <summary>The classes of this assembly from which a class is derived.</summary>
    private List<TypeDefinitionHandle> Above(TypeDefinitionHandle type)
    {
        var found = new List<TypeDefinitionHandle>();
        // Only a damaged file has more.
        while (found.Count < 1000 && _metadata.GetTypeDefinition(type).BaseType is { IsNil: false } up && OwnType(up) is { } above) found.Add(type = above);
        return found;
    }

    /// <summary>One walk through a method.</summary>
    /// <param name="nulls">What is known of the assembly.</param>
    /// <param name="handle">The method.</param>
    /// <param name="aim">What the walk is for.</param>
    private sealed partial class Walk(NullsInOldCode nulls, MethodDefinitionHandle handle, Aim aim)
    {
        private static readonly ImmutableHashSet<FieldDefinitionHandle> NoFields = [];

        /// <summary>Stands in <see cref="State.Written"/> for the fields of the classes above, which their constructor fills. No field has this number.</summary>
        private static FieldDefinitionHandle OfBase => default;

        private readonly MethodDefinition _method = nulls._metadata.GetMethodDefinition(handle);
        private readonly Dictionary<int, int> _at = [];
        private readonly HashSet<int> _meets = [];
        private readonly Dictionary<int, State> _before = [];
        private readonly Stack<int> _ways = new();

        /// <summary>The instructions that have made a value in this walk.</summary>
        private readonly HashSet<int> _made = [];

        /// <summary>Whether the variables are others than at the last look at the handlers.</summary>
        private bool _hasMoved;

        /// <summary>The variables of which something else has the place, and can write there at any time.</summary>
        private readonly HashSet<int> _shown = [];

        /// <summary>For each <c>finally</c> and each place to which a way goes behind it: what is written and checked before it on all of these ways.</summary>
        private readonly Dictionary<(int Region, int Target), (ImmutableHashSet<FieldDefinitionHandle> Written, ulong Checked)> _left = [];

        /// <summary>What is known at the end of each <c>finally</c>.</summary>
        private readonly Dictionary<int, State> _finished = [];
        private List<CilInstruction> _code = [];
        private ImmutableArray<ExceptionRegion> _regions = [];
        private int _arguments;
        private bool _isStatic;
        private bool _hasFinalizer;

        /// <summary>For <see cref="Aim.Object"/>, what is known of the object.</summary>
        private bool _isOut, _canFail;
        private ImmutableHashSet<FieldDefinitionHandle> _read = [];
        private ImmutableHashSet<FieldDefinitionHandle>? _writtenAtEnd;

        /// <summary>The arguments that are there at each end, and those that may be null at the beginning.</summary>
        private ulong _checkedAtEnd = ulong.MaxValue, _maybe;
        private readonly (ulong CanBeNull, ulong Places) _shape = nulls.ShapeOf(handle);

        /// <summary>For a constructor, the fields that it has to fill. Null for every other method.</summary>
        private ImmutableHashSet<FieldDefinitionHandle>? _toWrite;

        private bool MayBeNull(Value value) => (value.Is & Kinds.MayBeNull) != 0 || (value.Arguments & _maybe) != 0;

        public void Run()
        {
            if (_method.RelativeVirtualAddress == 0) return;
            MethodBodyBlock body = nulls._assembly.BodyAt(_method.RelativeVirtualAddress);
            (_code, _regions) = (CilCode.Read(body.GetILReader(), ""), body.ExceptionRegions);
            // Nobody can run a method without code. No compiler makes one.
            if (_code.Count == 0) return;
            _isStatic = (_method.Attributes & MethodAttributes.Static) != 0;
            if (aim == Aim.Fields) nulls.NoteSteps(handle, _code);
            // The object with the variables of a lambda gets them from the method that makes it, right behind its constructor.
            if (aim == Aim.Fields && CilMethod.IsNamedByTheRuntime(_method) && (_isStatic || !nulls._assembly.HasHiddenName(_method.GetDeclaringType())))
                _toWrite = [.. nulls._metadata.GetTypeDefinition(_method.GetDeclaringType()).GetFields().Where(f => nulls._sorts[f] is FieldSort.Reference or FieldSort.TypeParameter && !nulls._found.Contains(f) && ((nulls._metadata.GetFieldDefinition(f).Attributes & FieldAttributes.Static) != 0) == _isStatic)];
            _hasFinalizer = _toWrite is not null && !_isStatic && nulls.HasFinalizer(_method.GetDeclaringType());
            _arguments = Math.Max(SignatureOf(nulls._assembly, _method).Parameters + (_isStatic ? 0 : 1), _code.Max(static i => CilStack.ArgumentOf(i) ?? -1) + 1);
            for (int i = 0; i < _code.Count; i++)
            {
                CilInstruction instruction = _code[i];
                _at.Add(instruction.Offset, i);
                if (instruction.IsBranch) _meets.Add((int)instruction.Operand);
                _meets.UnionWith(instruction.Targets ?? []);
                if (instruction.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s) _shown.Add(VariableOf(instruction));
                if (aim == Aim.Fields && instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj && nulls.MethodAt(instruction).Own is { } own) Note(nulls._callers, own, handle);
            }
            foreach (ExceptionRegion region in _regions) _meets.Add(region.TryOffset);
            _maybe = (nulls._given.GetValueOrDefault(handle) | FromOutside()) & _shape.CanBeNull;
            var variables = new Value[_arguments + _code.Max(static i => CilStack.LocalOf(i) ?? -1) + 1];
            for (int i = 0; i < variables.Length; i++)
                variables[i] = i == 0 && (!_isStatic || aim == Aim.Object) ? new Value(Kinds.IsThis | Kinds.MayBeThis, 0, 0, -1, -1, NoFields) : i < _arguments ? new Value(Kinds.None, i, BitOf(i) & (_shape.CanBeNull | _shape.Places), -1, -1, NoFields) : new Value(Kinds.MayBeNull, -1, 0, -1, -1, NoFields);
            Come(_code[0].Offset, new State([], variables, NoFields, 0));
            while (_ways.TryPop(out int at)) Follow(at);
            if (_early.Count > 0) nulls._early[handle] = _early;
            if (aim == Aim.Checks) nulls._checked[handle] = _checkedAtEnd;
            if (aim == Aim.Object) nulls._uses[handle] = new UseOfObject(_isOut, _read, _writtenAtEnd ?? NoFields, _canFail);
            if (aim == Aim.Questions) nulls._questions[handle] = new QuestionsOfMethod(_asked, _askedFields, _handed);
        }

        /// <summary>The arguments for which null can come from code that is not known: that of another assembly, or the one that calls an override or an interface. An attribute gets its arguments from .NET.</summary>
        private ulong FromOutside()
        {
            bool isOpen = (_method.Attributes & MethodAttributes.Virtual) != 0 || (nulls.IsSeen(_method.GetDeclaringType()) && nulls.IsOpenTo((int)(_method.Attributes & MethodAttributes.MemberAccessMask))) || IsOfAnAttribute()
                || nulls._assembly.ReachesMethod(nulls._metadata.GetString(_method.Name));
            // A parameter needs no entry of its own in the file.
            int all = nulls._assembly.SaidOfNull(_method);
            ulong bits = all == 2 || (all == 0 && isOpen) ? ulong.MaxValue : 0;
            foreach (ParameterHandle parameter in _method.GetParameters())
            {
                Parameter one = nulls._metadata.GetParameter(parameter);
                int number = one.SequenceNumber - (_isStatic ? 1 : 0);
                if (one.SequenceNumber < 1 || number >= 63) continue;
                int said = nulls._assembly.NullMarkOf(one, _method);
                bits = said == 2 || (said == 0 && isOpen) ? bits | BitOf(number) : bits & ~BitOf(number);
            }
            return bits;
        }

        private bool IsOfAnAttribute()
        {
            EntityHandle type = _method.GetDeclaringType();
            while (type.Kind == HandleKind.TypeDefinition && !type.IsNil) type = nulls._metadata.GetTypeDefinition((TypeDefinitionHandle)type).BaseType;
            return type.Kind == HandleKind.TypeReference && nulls._assembly.NameOf(type).EndsWith("Attribute", StringComparison.Ordinal);
        }

        private int VariableOf(CilInstruction instruction) => CilStack.ArgumentOf(instruction) ?? (_arguments + CilStack.LocalOf(instruction)!.Value);

        /// <summary>What another way brings to an instruction is put together with what was there.</summary>
        private void Come(int offset, State state)
        {
            if (!_at.ContainsKey(offset)) throw new BadImageFormatException();
            if (_before.TryGetValue(offset, out State? known))
            {
                if (known.Stack.Count != state.Stack.Count) throw new BadImageFormatException();
                bool hasChanged = false;
                for (int i = 0; i < known.Stack.Count; i++) known.Stack[i] = Both(known.Stack[i], state.Stack[i], ref hasChanged);
                for (int i = 0; i < known.Variables.Length; i++) known.Variables[i] = Both(known.Variables[i], state.Variables[i], ref hasChanged);
                ImmutableHashSet<FieldDefinitionHandle> written = known.Written.Intersect(state.Written);
                ulong there = known.Checked & state.Checked;
                if (written.Count != known.Written.Count || there != known.Checked) hasChanged = true;
                if (!hasChanged) return;
                _before[offset] = known with { Written = written, Checked = there };
            }
            else
            {
                _before.Add(offset, new State([.. state.Stack], [.. state.Variables], state.Written, state.Checked));
            }
            _ways.Push(offset);
        }

        private static Value Both(Value one, Value other, ref bool hasChanged)
        {
            Kinds kinds = ((one.Is | other.Is) & (Kinds.MayBeNull | Kinds.IsPlace | Kinds.MayBeThis)) | (one.Is & other.Is & (Kinds.IsNull | Kinds.IsThis | Kinds.SaysThere));
            int id = one.Id == other.Id ? one.Id : -1, asks = one.Asks == other.Asks && one.SaysThere == other.SaysThere ? one.Asks : -1, inner = one.Inner == other.Inner ? one.Inner : -1;
            ulong arguments = one.Arguments | other.Arguments;
            ImmutableHashSet<FieldDefinitionHandle> fields = one.Fields.Union(other.Fields);
            if (kinds == one.Is && id == one.Id && asks == one.Asks && inner == one.Inner && arguments == one.Arguments && fields.Count == one.Fields.Count) return one;
            hasChanged = true;
            return new Value(kinds, id, arguments, asks, inner, fields);
        }

        /// <summary>An exception can come at each instruction of a <c>try</c> block. So a handler gets the variables as they are at any of them.</summary>
        private void Handle(int offset, State state)
        {
            foreach (ExceptionRegion region in _regions)
            {
                bool isCondition = region.Kind == ExceptionRegionKind.Filter && offset >= region.FilterOffset && offset < region.HandlerOffset;
                if (!isCondition && !IsIn(offset, region.TryOffset, region.TryLength)) continue;
                int handler = region.Kind == ExceptionRegionKind.Filter && !isCondition ? region.FilterOffset : region.HandlerOffset;
                if (handler != offset) Come(handler, state with { Stack = region.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter ? [new Value(Kinds.None, -1, 0, -1, -1, NoFields)] : [] });
            }
        }

        /// <summary>Whether a <c>finally</c> runs when a way leaves a <c>try</c>. Then the way goes on where the last one of them ends, with what they have put into the variables.</summary>
        private bool LeavesByFinally(int offset, int target, State state)
        {
            int last = -1;
            for (int i = 0; i < _regions.Length; i++)
                if (_regions[i].Kind == ExceptionRegionKind.Finally && IsIn(offset, _regions[i].TryOffset, _regions[i].TryLength) && !IsIn(target, _regions[i].TryOffset, _regions[i].TryLength)) last = i;
            if (last < 0) return false;
            _left[(last, target)] = _left.TryGetValue((last, target), out var before) ? (before.Written.Intersect(state.Written), before.Checked & state.Checked) : (state.Written, state.Checked);
            if (_finished.TryGetValue(last, out State? end)) Come(target, end with { Written = end.Written.Union(state.Written), Checked = end.Checked | state.Checked });
            return true;
        }

        private void Finish(int offset, State state)
        {
            for (int i = 0; i < _regions.Length; i++)
            {
                if (_regions[i].Kind != ExceptionRegionKind.Finally || !IsIn(offset, _regions[i].HandlerOffset, _regions[i].HandlerLength)) continue;
                var end = new State([], [.. state.Variables], state.Written, state.Checked);
                bool hasChanged = false;
                if (_finished.TryGetValue(i, out State? known))
                    for (int k = 0; k < end.Variables.Length; k++) end.Variables[k] = Both(known.Variables[k], end.Variables[k], ref hasChanged);
                _finished[i] = end;
                foreach (((int region, int target), (ImmutableHashSet<FieldDefinitionHandle> written, ulong there)) in _left.ToArray())
                    if (region == i) Come(target, end with { Written = end.Written.Union(written), Checked = end.Checked | there });
                // The first one is the innermost.
                return;
            }
        }

        private static bool IsIn(int offset, int first, int length) => offset >= first && offset < first + length;

        private void Follow(int offset)
        {
            State before = _before[offset];
            State state = new([.. before.Stack], [.. before.Variables], before.Written, before.Checked);
            for (int i = _at[offset]; i < _code.Count; i++)
            {
                CilInstruction instruction = _code[i];
                if (instruction.Offset != offset && _meets.Contains(instruction.Offset))
                {
                    Come(instruction.Offset, state);
                    return;
                }
                if (instruction.Operation is ILOpCode.Ret or ILOpCode.Jmp)
                {
                    End(instruction, state);
                    return;
                }
                if (_regions.Length > 0 && (_hasMoved || instruction.Offset == offset)) Handle(instruction.Offset, state);
                _hasMoved = false;
                if (!Step(instruction, i, ref state, out Value answer)) return;
                if (instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s)
                {
                    state.Stack.Clear();
                    if (LeavesByFinally(instruction.Offset, (int)instruction.Operand, state)) return;
                }
                if (instruction.Operation == ILOpCode.Endfinally) Finish(instruction.Offset, state);
                if (instruction.IsBranch)
                {
                    State there = state;
                    if (answer.Asks >= 0 || answer.Inner >= 0)
                    {
                        // On one of the two ways the value is there, and the one that it was made of.
                        there = new State([.. state.Stack], [.. state.Variables], state.Written, state.Checked);
                        ref State known = ref (answer.SaysThere ? ref there : ref state);
                        Know(answer.Asks, ref known);
                        Know(answer.Inner, ref known);
                    }
                    Come((int)instruction.Operand, there);
                }
                foreach (int target in instruction.Targets ?? []) Come(target, state);
                if (!instruction.FallsThrough) return;
            }
        }

        private void End(CilInstruction instruction, State state)
        {
            _checkedAtEnd &= instruction.Operation == ILOpCode.Ret ? state.Checked : 0;
            if (aim == Aim.Object)
            {
                _writtenAtEnd = _writtenAtEnd?.Intersect(state.Written) ?? state.Written;
                // The one that called gets the object under another name.
                if (instruction.Operation == ILOpCode.Jmp || (state.Stack is [.., var given] && (given.Is & Kinds.MayBeThis) != 0)) _isOut = true;
            }
            if (aim != Aim.Fields) return;
            // What a method gives that runs in the place of this one is not known here.
            if (instruction.Operation == ILOpCode.Jmp) throw new BadImageFormatException();
            if (_isStatic && _toWrite is not null) foreach (FieldDefinitionHandle field in _toWrite.Except(state.Written)) nulls.Find(field);
            ShowEmpty(state);
            if (state.Stack is not [.., var result]) return;
            if (result.IsPlace) WriteNull(result);
            bool isNew = (result.Is & Kinds.MayBeNull) != 0 && nulls._giveNull.Add(handle);
            ulong known = nulls._giveArguments.GetValueOrDefault(handle);
            if ((result.Arguments & ~known) != 0) nulls._giveArguments[handle] = known | result.Arguments;
            else if (!isNew) return;
            nulls.OpenAll(nulls._callers.GetValueOrDefault(handle));
        }

        /// <summary>From here on, a value is there, and so is the one that has gone into it.</summary>
        private void Know(Value value, ref State state)
        {
            Know(value.Id, ref state);
            Know(value.Inner, ref state);
        }

        private void Know(int id, ref State state)
        {
            if (id < 0) return;
            int other = -1;
            ulong places = _shape.Places;
            for (int i = 0; i < state.Stack.Count; i++) state.Stack[i] = There(state.Stack[i]);
            for (int i = 0; i < state.Variables.Length; i++) state.Variables[i] = There(state.Variables[i]);
            if (id < Math.Min(_arguments, 63)) state = state with { Checked = state.Checked | BitOf(id) };
            if (other >= 0 && other != id) Know(other, ref state);

            Value There(Value value)
            {
                if (value.Id != id) return value;
                if (value.Inner >= 0) other = value.Inner;
                return value with { Is = value.Is & ~Kinds.MayBeNull, Arguments = value.Arguments & places };
            }
        }

        /// <summary>A place to which something writes that may be null.</summary>
        private void WriteNull(Value place)
        {
            if (aim != Aim.Fields) return;
            if (place.IsPlace) foreach (FieldDefinitionHandle field in place.Fields) nulls.Find(field);
            ulong known = nulls._writeNull.GetValueOrDefault(handle), more = place.Arguments & _shape.Places & ~known;
            if (more == 0) return;
            nulls._writeNull[handle] = known | more;
            nulls.OpenAll(nulls._callers.GetValueOrDefault(handle));
        }

        /// <summary>A value goes where it is not followed. If it is a place, anything can be written there, and an object in its constructor can be looked at before its fields are filled.</summary>
        private void LetGo(Value value, State state)
        {
            WriteNull(value);
            Show(value, state);
        }

        /// <summary>Code that is not followed can see a value.</summary>
        private void Show(Value value, State state)
        {
            if ((value.Is & Kinds.MayBeThis) == 0) return;
            _isOut = true;
            ShowEmpty(state);
        }

        /// <summary>Somebody can see the object of a constructor as it is now.</summary>
        private void ShowEmpty(State state)
        {
            if (_toWrite is null || _isStatic) return;
            foreach (FieldDefinitionHandle field in _toWrite.Except(state.Written)) nulls.Find(field);
            // What C# computes for `base(...)` and for a field with `=` comes before the constructor of the base class has run.
            if (!state.Written.Contains(OfBase)) foreach (TypeDefinitionHandle above in nulls.Above(_method.GetDeclaringType())) nulls.FindAll(above);
        }

        /// <summary>A field of the object is read.</summary>
        private void Read(Value from, FieldDefinitionHandle field, State state)
        {
            if (aim == Aim.Object && (from.Is & Kinds.MayBeThis) != 0 && !(from.IsThis && state.Written.Contains(field))) _read = _read.Add(field);
        }

        /// <summary>A method of the object is called while the constructor runs, or the constructor of its base class.</summary>
        private void Use(CalledMethod called, UseOfObject use, ref State state)
        {
            _isOut |= use.IsOut;
            _read = _read.Union(use.Read.Except(state.Written));
            // Another constructor of the class fills the object itself, and is looked at by itself.
            bool isOfSameClass = called.IsConstructorOf == _method.GetDeclaringType();
            if (!isOfSameClass)
            {
                if (use.CanFail) Fail(state);
                if (use.IsOut) ShowEmpty(state);
                if (_toWrite is not null) foreach (FieldDefinitionHandle field in use.Read.Intersect(_toWrite).Except(state.Written)) nulls.Find(field);
            }
            state = state with { Written = state.Written.Union(isOfSameClass && _toWrite is not null ? _toWrite : use.Written) };
        }

        /// <summary>An exception can come. Then .NET still runs the finalizer, on the object as it is now.</summary>
        private void Fail(State state)
        {
            _canFail = true;
            if (_hasFinalizer) ShowEmpty(state);
        }

        private void Ask(Value value)
        {
            if (value.IsPlace) return;
            if (aim == Aim.Fields) foreach (FieldDefinitionHandle field in value.Fields) nulls.Find(field);
            if (aim == Aim.Questions) NoteQuestion(value);
        }

        /// <summary>One instruction.</summary>
        /// <param name="instruction">The instruction.</param>
        /// <param name="at">Its number.</param>
        /// <param name="state">What is known before it and then behind it.</param>
        /// <param name="answer">For a branch, what it knows when it goes to its target.</param>
        /// <returns>Whether the way goes on.</returns>
        private bool Step(CilInstruction instruction, int at, ref State state, out Value answer)
        {
            List<Value> stack = state.Stack;
            Value[] variables = state.Variables;
            answer = new Value(Kinds.None, -1, 0, -1, -1, NoFields);
            if (CanFail(instruction, stack)) Fail(state);
            NoteEmpty(instruction, state);
            switch (instruction.Operation)
            {
                case ILOpCode.Ldnull:
                    stack.Add(New(Kinds.MayBeNull | Kinds.IsNull));
                    return true;
                case ILOpCode.Dup:
                    stack.Add(Pop());
                    stack.Add(stack[^1]);
                    return true;
                case ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                    Show(variables[VariableOf(instruction)], state);
                    stack.Add(New(Kinds.None));
                    return true;
                case var store when CilStack.IsStore(store):
                {
                    int variable = VariableOf(instruction);
                    variables[variable] = Pop();
                    // Whoever has the place of the variable has what is in it.
                    if (_shown.Contains(variable)) Show(variables[variable], state);
                    _hasMoved = true;
                    return true;
                }
                case var load when CilStack.LocalOf(instruction) is not null || CilStack.ArgumentOf(instruction) is not null:
                {
                    int variable = VariableOf(instruction);
                    stack.Add(_shown.Contains(variable) ? New(Kinds.MayBeNull | (variables[variable].Is & Kinds.MayBeThis)) with { Fields = variables[variable].Fields, Arguments = variables[variable].Arguments } : variables[variable]);
                    return true;
                }
                // Neither makes something else of null, or of an object.
                case ILOpCode.Castclass or ILOpCode.Unbox_any:
                    return true;
                case ILOpCode.Box:
                {
                    Value value = Pop();
                    // That of an `int?` or of a type parameter can be null.
                    stack.Add(nulls.IsStruct(CilStack.TokenOf(instruction)) ? New(Kinds.None) : New(Kinds.MayBeNull) with { Fields = value.Fields, Arguments = value.Arguments, Inner = value.Id });
                    return true;
                }
                case ILOpCode.Isinst:
                {
                    Value value = Pop();
                    LetGo(value, state);
                    stack.Add(New(Kinds.MayBeNull) with { Inner = value.Id });
                    return true;
                }
                case ILOpCode.Ldfld or ILOpCode.Ldsfld:
                {
                    (FieldDefinitionHandle? own, bool mayBeNull, bool isStatic) = nulls.FieldAt(instruction);
                    bool isOfThis = false;
                    if (instruction.Operation == ILOpCode.Ldfld)
                    {
                        Value from = Pop();
                        if (!isStatic) Know(from, ref state);
                        isOfThis = from.IsThis;
                        if (own is { } known) Read(from, known, state);
                    }
                    if (own is not { } field)
                    {
                        stack.Add(New(mayBeNull ? Kinds.MayBeNull : Kinds.None));
                        return true;
                    }
                    if (aim == Aim.Fields && nulls._sorts[field] is FieldSort.Reference or FieldSort.TypeParameter) Note(nulls._readers, field, handle);
                    // A constructor can read what it has not filled yet.
                    bool isEmpty = _toWrite is not null && (isOfThis || _isStatic) && _toWrite.Contains(field) && !state.Written.Contains(field);
                    stack.Add(New(isEmpty || nulls._found.Contains(field) ? Kinds.MayBeNull : Kinds.None) with { Fields = [field] });
                    return true;
                }
                case ILOpCode.Ldflda or ILOpCode.Ldsflda:
                {
                    FieldDefinitionHandle? own = nulls.FieldAt(instruction).Own;
                    if (instruction.Operation == ILOpCode.Ldflda && Pop() is var from && own is { } read) Read(from, read, state);
                    Value place = New(Kinds.None);
                    if (aim == Aim.Fields && own is { } field && nulls._sorts[field] != FieldSort.Value) place = place with { Is = Kinds.IsPlace, Fields = [field] };
                    stack.Add(place);
                    return true;
                }
                case ILOpCode.Stfld or ILOpCode.Stsfld:
                {
                    Value value = Pop();
                    (FieldDefinitionHandle? own, _, bool isStatic) = nulls.FieldAt(instruction);
                    bool isOfThis = false;
                    if (instruction.Operation == ILOpCode.Stfld)
                    {
                        Value into = Pop();
                        if (!isStatic) Know(into, ref state);
                        isOfThis = into.IsThis;
                    }
                    LetGo(value, state);
                    if (own is not { } field) return true;
                    if (aim == Aim.Fields && MayBeNull(value)) nulls.Find(field);
                    if (aim == Aim.Questions) NoteHandedOver(value, field);
                    if ((_toWrite is not null || aim == Aim.Object) && (isOfThis || (_isStatic && isStatic))) state = state with { Written = state.Written.Add(field) };
                    return true;
                }
                case ILOpCode.Stind_ref or ILOpCode.Stobj:
                {
                    Value value = Pop(), place = Pop();
                    LetGo(value, state);
                    if (MayBeNull(value)) WriteNull(place);
                    return true;
                }
                case ILOpCode.Initobj:
                    WriteNull(Pop());
                    return true;
                case ILOpCode.Ldind_ref or ILOpCode.Ldobj:
                    Pop();
                    stack.Add(New(Kinds.MayBeNull));
                    return true;
                case ILOpCode.Ldelem_ref or ILOpCode.Ldelem or ILOpCode.Ldelema or (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_r8):
                {
                    Pop();
                    Know(Pop(), ref state);
                    stack.Add(New(Kinds.MayBeNull));
                    return true;
                }
                case ILOpCode.Ldlen:
                    Know(Pop(), ref state);
                    stack.Add(New(Kinds.None));
                    return true;
                case ILOpCode.Pop:
                    Pop();
                    return true;
                case ILOpCode.Brtrue or ILOpCode.Brtrue_s:
                    answer = Answer(Pop());
                    return true;
                case ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                    answer = Turned(Answer(Pop()));
                    return true;
                case ILOpCode.Beq or ILOpCode.Beq_s or ILOpCode.Bne_un or ILOpCode.Bne_un_s or ILOpCode.Ceq or ILOpCode.Cgt_un or ILOpCode.Clt_un:
                {
                    Value right = Pop(), left = Pop();
                    // `answer == false` turns an answer around.
                    Value compared = instruction.Operation == ILOpCode.Ceq && left.Asks >= 0 && at > 0 && _code[at - 1].Operation == ILOpCode.Ldc_i4_0 ? Turned(left)
                        : Compare(left, right, instruction.Operation is ILOpCode.Beq or ILOpCode.Beq_s or ILOpCode.Ceq);
                    if (instruction.IsBranch) answer = compared;
                    else stack.Add(New(compared.Is & Kinds.SaysThere) with { Asks = compared.Asks, Inner = compared.Inner });
                    return true;
                }
                case ILOpCode.Ldftn or ILOpCode.Ldvirtftn:
                    if (instruction.Operation == ILOpCode.Ldvirtftn) Pop();
                    // Whoever gets the function can call it with null.
                    if (aim == Aim.Fields && nulls.MethodAt(instruction).Own is { } function) nulls.Give(function, ulong.MaxValue);
                    stack.Add(New(Kinds.None));
                    return true;
                case ILOpCode.Ldtoken:
                    // With the name of a field or method, an expression or reflection can write and call.
                    if (aim == Aim.Fields) nulls.LetGo(CilStack.TokenOf(instruction));
                    stack.Add(New(Kinds.None));
                    return true;
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                    return Call(instruction, at, ref state);
            }
            (int takes, int puts) = instruction.Operation == ILOpCode.Calli ? ByPointer(instruction) : CilStack.Of(nulls._assembly, instruction);
            for (int i = 0; i < takes; i++) LetGo(Pop(), state);
            for (int i = 0; i < puts; i++) stack.Add(New(instruction.Operation == ILOpCode.Calli ? Kinds.MayBeNull : Kinds.None));
            return true;

            Value Pop()
            {
                if (stack.Count == 0) throw new BadImageFormatException();
                Value top = stack[^1];
                stack.RemoveAt(stack.Count - 1);
                return top;
            }

            Value New(Kinds kinds) => NewAt(instruction, kinds, stack, variables);

            // A truth value is an answer about another one. Anything else says of itself whether it is there.
            Value Answer(Value value)
            {
                Ask(value);
                return value.Asks >= 0 ? value : value with { Asks = value.Id, Is = value.Is | Kinds.SaysThere };
            }
        }

        private static Value Turned(Value answer) => answer with { Is = answer.Is ^ Kinds.SaysThere };

        /// <summary>What a comparison says when one side is null.</summary>
        private Value Compare(Value left, Value right, bool isEqual)
        {
            if (right.IsNull) Ask(left);
            if (left.IsNull) Ask(right);
            (int asks, int inner) = right.IsNull ? (left.Id, left.Inner) : left.IsNull ? (right.Id, right.Inner) : (-1, -1);
            return new Value(isEqual ? Kinds.None : Kinds.SaysThere, -1, 0, asks, inner, NoFields);
        }

        /// <summary>A new value. What the same instruction has made in an earlier round is another one.</summary>
        private Value NewAt(CilInstruction instruction, Kinds kinds, List<Value> stack, Value[] variables)
        {
            int id = _arguments + instruction.Offset;
            if (!_made.Add(id))
            {
                for (int i = 0; i < stack.Count; i++) stack[i] = Without(stack[i], id);
                for (int i = 0; i < variables.Length; i++) variables[i] = Without(variables[i], id);
                _hasMoved = true;
            }
            return new Value(kinds, id, 0, -1, -1, NoFields);
        }

        private static Value Without(Value value, int id) => value.Id != id && value.Asks != id && value.Inner != id ? value
            : value with { Id = value.Id == id ? -1 : value.Id, Asks = value.Asks == id ? -1 : value.Asks, Inner = value.Inner == id ? -1 : value.Inner };

        private (int Takes, int Puts) ByPointer(CilInstruction instruction)
        {
            BlobReader signature = nulls._metadata.GetBlobReader(nulls._metadata.GetStandaloneSignature((StandaloneSignatureHandle)MetadataTokens.EntityHandle((int)instruction.Operand)).Signature);
            SignatureHeader header = signature.ReadSignatureHeader();
            if (header.IsGeneric) signature.ReadCompressedInteger();
            int takes = signature.ReadCompressedInteger() + (header.IsInstance && !header.HasExplicitThis ? 1 : 0) + 1;
            SignatureTypeCode gives = signature.ReadSignatureTypeCode();
            for (; gives is SignatureTypeCode.OptionalModifier or SignatureTypeCode.RequiredModifier; gives = signature.ReadSignatureTypeCode()) signature.ReadTypeHandle();
            return (takes, gives == SignatureTypeCode.Void ? 0 : 1);
        }

        private bool Call(CilInstruction instruction, int at, ref State state)
        {
            bool isNew = instruction.Operation == ILOpCode.Newobj;
            (int takes, int puts) = CilStack.Of(nulls._assembly, instruction);
            if (takes > state.Stack.Count) throw new BadImageFormatException();
            CalledMethod called = nulls.MethodAt(instruction);
            List<Value> given = state.Stack[^takes..];
            state.Stack.RemoveRange(state.Stack.Count - takes, takes);
            // A new object is not on the stack, and is the first argument all the same.
            int first = isNew ? 1 : 0;
            bool isOnType = at > 0 && _code[at - 1].Operation == ILOpCode.Constrained;
            ulong maybe = 0;
            UseOfObject? use = null;
            for (int i = 0; i < given.Count; i++)
            {
                if (MayBeNull(given[i])) maybe |= BitOf(i + first);
                // A method that is called on what is in a place does not write there.
                if (i == 0 && isOnType) continue;
                bool isCertain = called is { Own: not null, IsCertain: true };
                if (!isCertain || (nulls._writeNull.GetValueOrDefault(called.Own!.Value) & BitOf(i + first)) != 0) WriteNull(given[i]);
                if (_toWrite is not null && given[i].IsPlace && called.Own is { } to && IsOut(to, i + first)) state = state with { Written = state.Written.Union(given[i].Fields) };
                if (aim == Aim.Questions && called.Own is { } other) NoteHandedOver(given[i], other, i + first);
                if ((given[i].Is & Kinds.MayBeThis) == 0) continue;
                if (i > 0 || isNew || !given[i].IsThis || (aim != Aim.Object && _toWrite is null)) LetGo(given[i], state);
                else if (isCertain) use = nulls.UseIn(called.Own!.Value);
                else if (called.Outside is { } constructor && IsBaseConstructor(instruction)) use = UseInBase(constructor);
                else LetGo(given[i], state);
            }
            // What the constructor of the base class leaves empty when it fails, it says itself.
            if (given is [{ IsThis: true }, ..] && IsBaseConstructor(instruction)) state = state with { Written = state.Written.Add(OfBase) };
            if (use is not null) Use(called, use, ref state);
            else Fail(state);
            if (called.Own is { } own)
            {
                if (aim == Aim.Fields) nulls.Give(own, maybe);
                if (called.IsCertain && NeverEnds(own)) return false;
                if (aim is Aim.Fields or Aim.Checks && called.IsCertain && given.Exists(static v => (v.Id >= 0 || v.Inner >= 0) && ((v.Is & Kinds.MayBeNull) != 0 || v.Arguments != 0)))
                {
                    ulong there = nulls.CheckedBy(own);
                    for (int i = 0; i < given.Count; i++) if (i + first < 63 && (there & BitOf(i + first)) != 0) Know(given[i], ref state);
                }
            }
            if (instruction.Operation == ILOpCode.Callvirt && !isOnType) Know(given[0], ref state);
            Value answer = new(Kinds.None, -1, 0, -1, -1, NoFields);
            switch (called.Asks)
            {
                case Question.MustBeThere:
                    Ask(given[0]);
                    Know(given[0], ref state);
                    break;
                case Question.IsNull:
                    Ask(given[0]);
                    answer = answer with { Asks = given[0].Id, Inner = given[0].Inner };
                    break;
                case Question.AreEqual or Question.AreNotEqual when given.Count == 2:
                    answer = Compare(given[0], given[1], called.Asks == Question.AreEqual);
                    break;
            }
            if (puts == 0) return true;
            var result = new Value((answer.Is & Kinds.SaysThere) | (!isNew && called.MayGiveNull ? Kinds.MayBeNull : Kinds.None), -1, 0, answer.Asks, answer.Inner, called.Gives is { } gives ? [gives] : NoFields);
            if (!isNew && called.Own is { } giver && called.IsCertain)
            {
                if (nulls._giveNull.Contains(giver)) result = result with { Is = result.Is | Kinds.MayBeNull };
                ulong back = nulls._giveArguments.GetValueOrDefault(giver);
                bool hasMore = false;
                for (int i = 0; i < given.Count; i++)
                    if ((back & BitOf(i)) != 0) result = Both(result, given[i], ref hasMore) with { Asks = -1, Inner = -1 };
            }
            state.Stack.Add(result with { Id = NewAt(instruction, Kinds.None, state.Stack, state.Variables).Id });
            return true;
        }

        private bool IsBaseConstructor(CilInstruction instruction)
            => !_isStatic && CilMethod.IsNamedByTheRuntime(_method) && instruction.Operation == ILOpCode.Call && nulls.NameOf(CilStack.TokenOf(instruction)) == ".ctor";

        /// <summary>Whether an exception can come at an instruction that is no call. What a constructor does first, to put its arguments into its fields, has none.</summary>
        private static bool CanFail(CilInstruction instruction, List<Value> stack) => instruction.Operation switch
        {
            ILOpCode.Nop or ILOpCode.Dup or ILOpCode.Pop or ILOpCode.Ldnull or ILOpCode.Ldstr or ILOpCode.Ldc_i8 or ILOpCode.Ldc_r4 or ILOpCode.Ldc_r8 or ILOpCode.Ret or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4) => false,
            ILOpCode.Ldfld or ILOpCode.Ldflda => stack is not [.., { IsThis: true }],
            ILOpCode.Stfld => stack is not [.., { IsThis: true }, _],
            _ => !instruction.IsBranch && CilStack.ArgumentOf(instruction) is null && CilStack.LocalOf(instruction) is null,
        };

        /// <summary>Whether a method has no end, as one that only throws.</summary>
        private bool NeverEnds(MethodDefinitionHandle called)
        {
            if (!nulls._ends.TryGetValue(called, out bool hasEnd))
                nulls._ends.Add(called, hasEnd = CilCode.Read(nulls._assembly.BodyAt(nulls._metadata.GetMethodDefinition(called).RelativeVirtualAddress).GetILReader(), "").Any(static i => i.Operation is ILOpCode.Ret or ILOpCode.Jmp));
            return !hasEnd;
        }

        private bool IsOut(MethodDefinitionHandle called, int argument)
        {
            MethodDefinition method = nulls._metadata.GetMethodDefinition(called);
            int number = argument + ((method.Attributes & MethodAttributes.Static) != 0 ? 1 : 0);
            return method.GetParameters().Select(nulls._metadata.GetParameter).Any(p => p.SequenceNumber == number && (p.Attributes & ParameterAttributes.Out) != 0);
        }
    }
}
