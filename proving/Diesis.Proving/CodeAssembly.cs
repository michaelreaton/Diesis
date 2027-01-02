// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Resources;
using System.Runtime.InteropServices;
using System.Runtime.Versioning;

namespace Diesis.Proving;

/// <summary>A compiled assembly, read as a file. Nothing in it is run.</summary>
internal sealed partial class CodeAssembly : IDisposable
{
    private readonly PEReader _file;
    private MetadataReader? _metadata;
    private Dictionary<string, TypeDefinitionHandle>? _types;
    private readonly HashSet<string> _twice = [];

    private CodeAssembly(CodeLibrary library, PEReader file, string path)
    {
        Library = library;
        _file = file;
        Path = path;
        _metadata = file.GetMetadataReader();
        Name = Metadata.GetString(Metadata.GetAssemblyDefinition().Name);
        Types = new CilTypeReader(this);
    }

    public CodeLibrary Library { get; }

    public string Path { get; }

    /// <summary>The reader itself does not know when its memory is given back, and would go on with what stands there then.</summary>
    /// <exception cref="ObjectDisposedException">The library is closed.</exception>
    public MetadataReader Metadata => _metadata ?? throw new ObjectDisposedException(nameof(CodeAssembly));

    public CilTypeReader Types { get; }

    /// <summary>
    /// Whether the assembly is a part of the .NET that runs the program: it has one of the keys with which .NET signs, and was made from the same state of the sources as the core library. The key is not enough. Anybody can sign
    /// with one of them, whose secret half is public, and libraries such as NumSharp do. A program that forges both is not what a model protects from.
    /// </summary>
    public bool IsPartOfDotnet => _isPartOfDotnet ??= IsKeyOfDotnet(Metadata.GetAssemblyDefinition().GetAssemblyName()) && MadeFrom is { } sources && sources == Library.SourcesOfDotnet;

    /// <summary>The state of the sources that the assembly was made from, as its build has written it down: what stands behind the <c>+</c> of its long version, or all of it. Null when it says nothing.</summary>
    public string? MadeFrom
    {
        get
        {
            foreach (CustomAttributeHandle handle in Metadata.GetAssemblyDefinition().GetCustomAttributes())
            {
                CustomAttribute attribute = Metadata.GetCustomAttribute(handle);
                if (AttributeName(attribute.Constructor) != "System.Reflection.AssemblyInformationalVersionAttribute") continue;
                try
                {
                    BlobReader value = Metadata.GetBlobReader(attribute.Value);
                    return value.ReadUInt16() == 1 && value.ReadSerializedString() is { Length: > 0 } version ? version[(version.IndexOf('+', StringComparison.Ordinal) + 1)..] : null;
                }
                catch (BadImageFormatException)
                {
                    return null;
                }
            }
            return null;
        }
    }

    private static bool IsKeyOfDotnet(AssemblyName name) => name.GetPublicKeyToken() is { Length: 8 } token
        && Convert.ToHexStringLower(token) is "7cec85d7bea7798e" or "b03f5f7f11d50a3a" or "b77a5c561934e089" or "cc7b13ffcd2ddd51" or "adb9793829ddae60" or "31bf3856ad364e35";

    private bool? _isPartOfDotnet;
    private bool? _hasSatelliteResourceFallback;
    private readonly Dictionary<string, HashSet<string>?> _embeddedResourceNonStringKeys = [];

    /// <summary>Whether the assembly marks its neutral resources as living in a satellite assembly, where <see cref="ResourceManager"/> can throw <c>MissingSatelliteAssemblyException</c>.</summary>
    public bool HasSatelliteResourceFallback => _hasSatelliteResourceFallback ??= FindSatelliteResourceFallback();

    /// <summary>
    /// Reads the embedded <c>&lt;baseName&gt;.resources</c> manifest resource of this assembly without deserializing any objects.
    /// Returns <c>null</c> when missing, linked externally, or unreadable; otherwise the set of keys whose stored type is not <c>ResourceTypeCode.String</c>.
    /// </summary>
    public HashSet<string>? EmbeddedResourceNonStringKeys(string baseName)
    {
        if (_embeddedResourceNonStringKeys.TryGetValue(baseName, out HashSet<string>? cached)) return cached;
        HashSet<string>? found = ReadEmbeddedResourceNonStringKeys(baseName + ".resources");
        _embeddedResourceNonStringKeys.Add(baseName, found);
        return found;
    }

    private bool FindSatelliteResourceFallback()
    {
        try
        {
            foreach (CustomAttributeHandle handle in Metadata.GetAssemblyDefinition().GetCustomAttributes())
            {
                CustomAttribute attribute = Metadata.GetCustomAttribute(handle);
                if (AttributeName(attribute.Constructor) != "System.Resources.NeutralResourcesLanguageAttribute") continue;
                BlobReader reader = Metadata.GetBlobReader(attribute.Value);
                if (reader.Length < 4 || reader.ReadUInt16() != 1) return true;
                _ = reader.ReadSerializedString();
                if (reader.RemainingBytes >= 6 && reader.ReadInt32() != 0) return true;
            }
            return false;
        }
        catch (BadImageFormatException)
        {
            return true;
        }
    }

    private HashSet<string>? ReadEmbeddedResourceNonStringKeys(string resourceName)
    {
        try
        {
            foreach (ManifestResourceHandle handle in Metadata.ManifestResources)
            {
                ManifestResource resource = Metadata.GetManifestResource(handle);
                if (Metadata.GetString(resource.Name) != resourceName) continue;
                if (!resource.Implementation.IsNil) return null;
                DirectoryEntry dir = _file.PEHeaders.CorHeader!.ResourcesDirectory;
                if (dir.Size <= 0) return null;
                PEMemoryBlock section = _file.GetSectionData(dir.RelativeVirtualAddress);
                int available = Math.Min(section.Length, dir.Size);
                int offset = checked((int)resource.Offset);
                if (offset < 0 || offset + 4 > available) return null;
                BlobReader reader = section.GetReader(offset, available - offset);
                int length = reader.ReadInt32();
                if (length <= 0 || length > reader.RemainingBytes) return null;
                byte[] bytes = reader.ReadBytes(length);
                var nonStrings = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
                using var stream = new MemoryStream(bytes, writable: false);
                using var resources = new ResourceReader(stream);
                IDictionaryEnumerator entry = resources.GetEnumerator();
                while (entry.MoveNext())
                {
                    if (entry.Key is not string key) return null;
                    resources.GetResourceData(key, out string typeName, out _);
                    if (typeName != "ResourceTypeCode.String") nonStrings.Add(key);
                }
                return nonStrings;
            }
            return null;
        }
        catch (Exception problem) when (problem is BadImageFormatException or FormatException or IOException or InvalidOperationException or ArgumentException or OverflowException)
        {
            return null;
        }
    }

    /// <summary>The types that were read so far as fields of a model.</summary>
    public Dictionary<(TypeDefinitionHandle Type, string Arguments), ModelRecord> Records { get; } = [];

    /// <summary>The own fields to which some method of this assembly makes a reference.</summary>
    public HashSet<FieldDefinitionHandle> ReferredFields => field ??= FindReferredFields();

    /// <summary>Which private fields have an array or object that nobody else has.</summary>
    public OwnFields OwnFields => field ??= new OwnFields(this);

    /// <summary>What only the instructions say of the members of other assemblies: which fields are static, and what is put into an object or taken out of one, so that it is a struct or a type parameter.</summary>
    public (HashSet<EntityHandle> StaticFields, HashSet<EntityHandle> Boxed) UsesOfOthers
    {
        get
        {
            if (field.StaticFields is null)
            {
                field = ([], []);
                foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
                {
                    int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
                    if (address == 0) continue;
                    foreach (CilInstruction instruction in CilCode.Read(BodyAt(address).GetILReader(), ""))
                    {
                        if (instruction.Operation is ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld) field.StaticFields.Add(CilStack.TokenOf(instruction));
                        else if (instruction.Operation is ILOpCode.Box or ILOpCode.Unbox) field.Boxed.Add(CilStack.TokenOf(instruction));
                    }
                }
            }
            return field;
        }
    }

    /// <summary>The own fields that exactly one instruction of this assembly writes, and none makes a reference to.</summary>
    public HashSet<FieldDefinitionHandle> FieldsWrittenOnce => field ??= FindFieldsWrittenOnce();

    /// <summary>The own static fields in which the compiler keeps a delegate.</summary>
    public HashSet<FieldDefinitionHandle> KeptDelegates => field ??= Proving.KeptDelegates.In(this);

    /// <summary>For each own static field, the methods of this assembly that read it.</summary>
    public Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>> UsesOfStaticFields => field ??= FindUsesOfStaticFields();

    /// <summary>Names for what the compiler has made of lambdas and local functions.</summary>
    public CompilerNames CompilerNames => field ??= new CompilerNames(this);

    /// <summary>The types by the names that they have in Lean. One that Lean cannot write has no model.</summary>
    public ILookup<string, TypeDefinitionHandle> TypesInLean => field ??= Metadata.TypeDefinitions.Select(t => (Type: t, Name: NameOf(t)))
        .Where(static t => !t.Name.AsSpan().ContainsAny('«', '»')).ToLookup(t => LeanNames.OfType(this, t.Type, []), static t => t.Type);

    public string Name { get; }

    /// <summary>The names of the assemblies that this one names. Its types may have moved on from there.</summary>
    public IReadOnlyCollection<string> References => field ??= [.. Metadata.AssemblyReferences.Select(r => Metadata.GetString(Metadata.GetAssemblyReference(r).Name)).Distinct()];

    /// <summary>For each type that a type here names as its base class or interface, wherever it is defined, the types that do so.</summary>
    public ILookup<(CodeAssembly Assembly, TypeDefinitionHandle Type), TypeDefinitionHandle> DirectlyBelow
    {
        get
        {
            using CodeLibrary.StrictUse strict = Library.Strict();
            return field ??= FindDirectlyBelow().ToLookup(static b => b.Above, static b => b.Type);
        }
    }

    private IEnumerable<((CodeAssembly, TypeDefinitionHandle) Above, TypeDefinitionHandle Type)> FindDirectlyBelow()
    {
        foreach (TypeDefinitionHandle type in Metadata.TypeDefinitions)
        {
            TypeDefinition definition = Metadata.GetTypeDefinition(type);
            foreach (EntityHandle above in definition.GetInterfaceImplementations().Select(i => Metadata.GetInterfaceImplementation(i).Interface).Prepend(definition.BaseType))
            {
                if (above.IsNil) continue;
                (CodeAssembly, TypeDefinitionHandle) found;
                try
                {
                    found = Locate(ReplacedTest.GenericOf(this, above));
                }
                catch (NotModeledException)
                {
                    // The library is not there, and .NET loads no type without what is above it.
                    continue;
                }
                yield return (found, type);
            }
        }
    }

    /// <summary>The assemblies in the same folder that this one refers to. One that cannot be read as such is left out.</summary>
    public IEnumerable<CodeAssembly> ReferencesBeside()
    {
        string folder = System.IO.Path.GetDirectoryName(System.IO.Path.GetFullPath(Path)) ?? ".";
        foreach (AssemblyReferenceHandle reference in Metadata.AssemblyReferences)
        {
            string name = Metadata.GetString(Metadata.GetAssemblyReference(reference).Name);
            if (!File.Exists(System.IO.Path.Combine(folder, name + ".dll"))) continue;
            CodeAssembly? found = null;
            try
            {
                found = Library.Load(name);
            }
            catch (NotModeledException)
            {
                // It is there, and is not what its name says.
            }
            if (found is not null) yield return found;
        }
    }

    /// <summary>The number the compiler gave this build of the module.</summary>
    public Guid ModuleId => Metadata.GetGuid(Metadata.GetModuleDefinition().Mvid);

    /// <summary>The names of the local variables of a method by their numbers, from the file that the compiler writes for debuggers. Empty without one.</summary>
    public IReadOnlyDictionary<int, string> LocalNames(MethodDefinitionHandle method)
    {
        var names = new Dictionary<int, string>();
        try
        {
            if (!_file.TryOpenAssociatedPortablePdb(Path, static p => File.Exists(p) ? new MemoryStream(File.ReadAllBytes(p)) : null, out MetadataReaderProvider? provider, out _) || provider is null) return names;
            using (provider)
            {
                MetadataReader debug = provider.GetMetadataReader();
                foreach (LocalVariableHandle variable in debug.GetLocalScopes(method).SelectMany(s => debug.GetLocalScope(s).GetLocalVariables()))
                    names.TryAdd(debug.GetLocalVariable(variable).Index, debug.GetString(debug.GetLocalVariable(variable).Name));
            }
        }
        catch (Exception problem) when (problem is BadImageFormatException or IOException or UnauthorizedAccessException)
        {
            // Names are only nice to have.
        }
        return names;
    }

    /// <exception cref="IOException">The file could not be read.</exception>
    /// <exception cref="BadImageFormatException">It is not a .NET assembly.</exception>
    public static CodeAssembly Open(CodeLibrary library, string path)
    {
        // The whole file at once: another build may replace it while it is being read.
        var file = new PEReader(new MemoryStream(File.ReadAllBytes(path)));
        try
        {
            if (!file.HasMetadata || !file.GetMetadataReader().IsAssembly)
                throw new BadImageFormatException($"{path} is not a .NET assembly.");
            return new CodeAssembly(library, file, path);
        }
        catch
        {
            file.Dispose();
            throw;
        }
    }

    /// <summary>An assembly that was written here and is in no file.</summary>
    /// <param name="library">The code that it belongs to.</param>
    /// <param name="file">What a file with it would have.</param>
    /// <param name="isMissing">Whether it stands for a library whose file is not there.</param>
    public static CodeAssembly Written(CodeLibrary library, byte[] file, bool isMissing = false) => new(library, new PEReader(new MemoryStream(file)), "") { IsMissing = isMissing };

    /// <summary>Whether it stands for a library whose file is not there. See <see cref="MissingLibrary"/>.</summary>
    public bool IsMissing { get; private init; }

    public void Dispose()
    {
        _metadata = null;
        _file.Dispose();
    }

    private HashSet<FieldDefinitionHandle> FindReferredFields()
        => [.. FieldsNamedBy(static o => o is ILOpCode.Ldflda or ILOpCode.Ldsflda).Keys, .. Metadata.FieldDefinitions.Where(f => ReachesField(Metadata.GetString(Metadata.GetFieldDefinition(f).Name)))];

    private HashSet<FieldDefinitionHandle> FindFieldsWrittenOnce()
        => [.. FieldsNamedBy(static o => o is ILOpCode.Stsfld or ILOpCode.Stfld).Where(f => f.Value == 1 && !ReferredFields.Contains(f.Key)).Select(static f => f.Key)];

    private Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>> FindUsesOfStaticFields()
    {
        var found = new Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address == 0) continue;
            foreach (CilInstruction instruction in CilCode.Read(BodyAt(address).GetILReader(), ""))
            {
                if (StaticFieldAt(instruction) is not { } field) continue;
                if (!found.TryGetValue(field, out HashSet<MethodDefinitionHandle>? methods)) found.Add(field, methods = []);
                methods.Add(handle);
            }
        }
        return found;
    }

    /// <summary>The own field that an instruction reads, or of which it gives the place or the name. An expression tree has the name of a field, and whoever compiles it gets what is in the field.</summary>
    public FieldDefinitionHandle? StaticFieldAt(CilInstruction instruction)
    {
        // The instructions for the fields of an object may name a static one, too. .NET does not look at the object then.
        if (instruction.Operation is not (ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Ldtoken or ILOpCode.Ldfld or ILOpCode.Ldflda)) return null;
        EntityHandle token = CilStack.TokenOf(instruction);
        bool isField = token.Kind == HandleKind.FieldDefinition || (token.Kind == HandleKind.MemberReference && Metadata.GetMemberReference((MemberReferenceHandle)token).GetKind() == MemberReferenceKind.Field);
        return isField && CodeTypes.OwnFieldOf(this, token) is { } field && (Metadata.GetFieldDefinition(field).Attributes & FieldAttributes.Static) != 0 ? field : null;
    }

    /// <summary>The own fields that instructions of some kind name, each with the number of these instructions.</summary>
    private Dictionary<FieldDefinitionHandle, int> FieldsNamedBy(Func<ILOpCode, bool> isAsked)
    {
        var tokens = new Dictionary<EntityHandle, int>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address == 0) continue;
            foreach (CilInstruction instruction in CilCode.Read(BodyAt(address).GetILReader(), ""))
                if (isAsked(instruction.Operation) && CilStack.TokenOf(instruction) is var token) tokens[token] = tokens.GetValueOrDefault(token) + 1;
        }
        var found = new Dictionary<FieldDefinitionHandle, int>();
        foreach ((EntityHandle token, int count) in tokens)
        {
            // A field of a generic class has the name of the class with its type arguments in front of it.
            if (CodeTypes.OwnFieldOf(this, token) is { } field) found[field] = found.GetValueOrDefault(field) + count;
        }
        return found;
    }

    public MethodBodyBlock BodyAt(int address) => _file.GetMethodBody(address);

    /// <summary>Bytes of the file, fewer than were asked for when there are no more.</summary>
    public ImmutableArray<byte> DataAt(int address, int length)
    {
        PEMemoryBlock block = _file.GetSectionData(address);
        return length == 0 ? [] : block.GetContent(0, Math.Min(length, block.Length));
    }

    /// <summary>The full name of a type, with <c>.</c> before a nested one.</summary>
    public string NameOf(EntityHandle type)
    {
        switch (type.Kind)
        {
            case HandleKind.TypeDefinition:
            {
                TypeDefinition definition = Metadata.GetTypeDefinition((TypeDefinitionHandle)type);
                TypeDefinitionHandle outer = definition.GetDeclaringType();
                return outer.IsNil ? Join(definition.Namespace, definition.Name) : $"{NameOf(outer)}.{Metadata.GetString(definition.Name)}";
            }
            case HandleKind.TypeReference:
            {
                TypeReference reference = Metadata.GetTypeReference((TypeReferenceHandle)type);
                return reference.ResolutionScope.Kind == HandleKind.TypeReference
                    ? $"{NameOf(reference.ResolutionScope)}.{Metadata.GetString(reference.Name)}"
                    : Join(reference.Namespace, reference.Name);
            }
            case HandleKind.TypeSpecification:
                return Metadata.GetTypeSpecification((TypeSpecificationHandle)type).DecodeSignature(Types, CilContext.None).Text;
            default:
                return type.Kind.ToString();
        }

        string Join(StringHandle space, StringHandle name)
            => space.IsNil ? Metadata.GetString(name) : $"{Metadata.GetString(space)}.{Metadata.GetString(name)}";
    }

    public bool TryFindType(string name, out TypeDefinitionHandle type)
    {
        if (HasTwo(name)) throw OneOfTwo(name);
        return _types!.TryGetValue(name, out type);
    }

    private readonly Dictionary<TypeDefinitionHandle, bool> _sharedNames = [];

    /// <summary>Whether a library that this one refers to, itself or by another one, has a type with the name of a type here. Two libraries of one maker can each have a copy of a hidden class.</summary>
    public bool SharesName(TypeDefinitionHandle type)
    {
        while (Metadata.GetTypeDefinition(type).GetDeclaringType() is { IsNil: false } around) type = around;
        if (_sharedNames.TryGetValue(type, out bool known)) return known;
        string name = NameOf(type);
        return _sharedNames[type] = !IsMissing && Path.Length > 0 && Library.ReferredBy(this).Exists(a => a.HasTwo(name) || a._types!.ContainsKey(name));
    }

    /// <summary>Whether two types of this assembly have one name: one stands in another type, and one in a namespace. C# does not allow that.</summary>
    public bool HasTwo(string name)
    {
        if (_types is null)
        {
            _types = [];
            foreach (TypeDefinitionHandle handle in Metadata.TypeDefinitions)
                if (NameOf(handle) is var own && !_types.TryAdd(own, handle)) _twice.Add(own);
        }
        return _twice.Contains(name);
    }

    /// <summary>The definition a type token names, wherever it is.</summary>
    public (CodeAssembly Assembly, TypeDefinitionHandle Type) Resolve(EntityHandle type)
    {
        (CodeAssembly home, TypeDefinitionHandle found) = Locate(type);
        // A model has the name only, and there both have one.
        if (type.Kind != HandleKind.TypeDefinition && home.NameOf(found) is var name && home.HasTwo(name)) throw OneOfTwo(name);
        return (home, found);
    }

    private static NotModeledException OneOfTwo(string name) => new($"{OneOf}types with the name {name}");

    /// <summary>The same, also for one of two types whose names are written in one way: <c>N.A</c> in a namespace and <c>N.A</c> in a class.</summary>
    private (CodeAssembly Assembly, TypeDefinitionHandle Type) Locate(EntityHandle type)
    {
        if (type.Kind == HandleKind.TypeDefinition) return (this, (TypeDefinitionHandle)type);
        if (type.Kind != HandleKind.TypeReference) throw new NotModeledException("a constructed type");
        if (!Library.Homes.TryGetValue((this, type), out (CodeAssembly Assembly, TypeDefinitionHandle) known)) Library.Homes.Add((this, type), known = Follow(type));
        return known.Assembly.IsMissing && Library.IsStrict ? throw CodeLibrary.NotThere(known.Assembly.Name) : known;
    }

    private (CodeAssembly Assembly, TypeDefinitionHandle Type) Follow(EntityHandle type)
    {
        string path = PathOf(type);
        EntityHandle scope = ScopeOf(type);
        if (scope.Kind == HandleKind.ModuleDefinition && FindAt(path) is { } here) return (this, here);
        if (scope.Kind != HandleKind.AssemblyReference) throw new NotModeledException("a type of another module");
        string assembly = LibraryOf(type);
        // .NET takes one of the two for both, unless a program loads each on its own.
        RequireOneVersion(assembly);
        CodeAssembly from = Library.Load(assembly);
        // The type can have moved on from there to one that is there. Then both names are of one type, and the library would have to say so.
        if (from.IsMissing && Library.IsElsewhere(path, assembly)) throw NotFound(type);
        return from.FindOrFollow(path, []);
    }

    private void RequireOneVersion(string library)
    {
        if (LibrariesInTwoVersions.Contains(library)) throw new NotModeledException($"a type of {OneOf}libraries with the name {library}");
    }

    private const string OneOf = "one of two ";

    private EntityHandle ScopeOf(EntityHandle type)
    {
        while (type.Kind == HandleKind.TypeReference) type = Metadata.GetTypeReference((TypeReferenceHandle)type).ResolutionScope;
        return type;
    }

    /// <summary>
    /// The namespace of a type, the name of the outermost type around it, and so on to its own name. No name in a file can have the character between them. <see cref="NameOf"/> has a dot in its place, so it does not say
    /// which part is a namespace.
    /// </summary>
    private string PathOf(EntityHandle type)
    {
        if (type.Kind == HandleKind.TypeDefinition)
        {
            TypeDefinition definition = Metadata.GetTypeDefinition((TypeDefinitionHandle)type);
            TypeDefinitionHandle outer = definition.GetDeclaringType();
            return $"{(outer.IsNil ? Metadata.GetString(definition.Namespace) : PathOf(outer))}\0{Metadata.GetString(definition.Name)}";
        }
        TypeReference reference = Metadata.GetTypeReference((TypeReferenceHandle)type);
        return $"{(reference.ResolutionScope.Kind == HandleKind.TypeReference ? PathOf(reference.ResolutionScope) : Metadata.GetString(reference.Namespace))}\0{Metadata.GetString(reference.Name)}";
    }

    /// <summary>All types by <see cref="PathOf"/>. Null for two that not even this tells apart, which no compiler makes.</summary>
    private Dictionary<string, TypeDefinitionHandle?> TypesByPath
    {
        get
        {
            if (field is not null) return field;
            var found = new Dictionary<string, TypeDefinitionHandle?>();
            foreach (TypeDefinitionHandle type in Metadata.TypeDefinitions)
                if (PathOf(type) is var path && !found.TryAdd(path, type)) found[path] = null;
            return field = found;
        }
    }

    /// <summary>Whether there is a type with this <see cref="PathOf"/>, or several.</summary>
    public bool HasAt(string path) => TypesByPath.ContainsKey(path);

    private TypeDefinitionHandle? FindAt(string path)
        => TypesByPath.TryGetValue(path, out TypeDefinitionHandle? type) ? type ?? throw OneOfTwo(Written(path)) : null;

    private static string Written(string path) => path.TrimStart('\0').Replace('\0', '.');

    /// <summary>The own type that a token would name if the library in which it says to look had sent the question on to here.</summary>
    public TypeDefinitionHandle? OwnTypeLike(EntityHandle type)
    {
        if (type.Kind == HandleKind.TypeSpecification)
        {
            try
            {
                CilType named = CilMethod.TypeAt(this, type, CilContext.None);
                type = (named.Kind == CilTypeKind.Generic ? named.Element! : named).Handle;
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
        return type.Kind == HandleKind.TypeReference ? FindAt(PathOf(type)) : null;
    }

    /// <summary>The names under which this assembly refers to two different libraries, other than those of .NET.</summary>
    private HashSet<string> LibrariesInTwoVersions => field ??= [.. Metadata.AssemblyReferences.Select(r => Metadata.GetAssemblyReference(r).GetAssemblyName())
        .DistinctBy(static r => r.FullName).GroupBy(static r => r.Name ?? "").Where(g => g.Count() > 1 && !Library.IsPartOfDotnet(g.Key)).Select(static g => g.Key)];

    private readonly Dictionary<EntityHandle, string> _identities = [];

    /// <summary>Which type a token names. The text is the same for every token of the program that names this type, and for no other one.</summary>
    /// <exception cref="NotModeledException">Its library is not there. It could have the type, or send the question on to another one, so nobody can tell whether a second token names the same type.</exception>
    public string IdentityOf(EntityHandle type)
    {
        if (_identities.TryGetValue(type, out string? known)) return known;
        CodeAssembly home;
        TypeDefinitionHandle found;
        try
        {
            (home, found) = Locate(type);
        }
        catch (NotModeledException problem) when (!problem.Construct.Contains(OneOf, StringComparison.Ordinal))
        {
            throw NotFound(type);
        }
        // Of these the program says no more than the names, and the two have one.
        if (home.IsMissing && home.HasTwo(home.NameOf(found))) throw NotFound(type);
        _identities.Add(type, known = string.Create(CultureInfo.InvariantCulture, $"{MetadataTokens.GetRowNumber(found)} of {home.Name} {home.ModuleId:N}"));
        return known;
    }

    private NotModeledException NotFound(EntityHandle type) => new($"a type with the name {NameOf(type)} that is not found");

    /// <summary>The library that is said to have a type. The type may have moved from there to another one.</summary>
    private string LibraryOf(EntityHandle type)
        => ScopeOf(type) is { Kind: HandleKind.AssemblyReference } scope ? Metadata.GetString(Metadata.GetAssemblyReference((AssemblyReferenceHandle)scope).Name) : Name;

    /// <summary>A type of this assembly, or of the one it has moved to.</summary>
    private (CodeAssembly Assembly, TypeDefinitionHandle Type) FindOrFollow(string path, HashSet<CodeAssembly> asked)
    {
        if (FindAt(path) is { } here) return (this, here);
        asked.Add(this);
        // A nested type moves with the outermost one.
        string outermost = path.IndexOf('\0', path.IndexOf('\0', StringComparison.Ordinal) + 1) is > 0 and int end ? path[..end] : path;
        foreach (string assembly in MovedTypes[outermost])
        {
            RequireOneVersion(assembly);
            CodeAssembly target = Library.Load(assembly);
            if (!asked.Contains(target)) return target.FindOrFollow(path, asked);
        }
        throw new NotModeledException($"the missing type {Written(path)}");
    }

    /// <summary>For each type that has moved, by its <see cref="PathOf"/>: the assemblies that it is said to be in now.</summary>
    private ILookup<string, string> MovedTypes => field ??= Metadata.ExportedTypes.Select(Metadata.GetExportedType).Where(static t => t.Implementation.Kind == HandleKind.AssemblyReference)
        .ToLookup(t => $"{Metadata.GetString(t.Namespace)}\0{Metadata.GetString(t.Name)}", t => Metadata.GetString(Metadata.GetAssemblyReference((AssemblyReferenceHandle)t.Implementation).Name));

    private readonly Dictionary<EntityHandle, bool> _coreTypes = [];

    /// <summary>Whether a type is the one of .NET itself. Anybody can write a type with the name of another.</summary>
    public bool IsOfCoreLib(EntityHandle type)
    {
        if (!_coreTypes.TryGetValue(type, out bool isCore))
        {
            try
            {
                isCore = Resolve(type).Assembly.Name == "System.Private.CoreLib";
            }
            catch (NotModeledException)
            {
                isCore = false;
            }
            _coreTypes.Add(type, isCore);
        }
        return isCore;
    }

    private readonly Dictionary<MethodDefinitionHandle, CilMethod> _declared = [];

    /// <summary>A method as it is declared, with its type parameters open. Its signature is read once.</summary>
    public CilMethod Declared(MethodDefinitionHandle handle)
    {
        if (!_declared.TryGetValue(handle, out CilMethod? method)) _declared.Add(handle, method = new CilMethod(this, handle));
        return method;
    }

    /// <summary>With which types the assembly itself uses what is generic in it.</summary>
    public CodeUses Uses => field ??= new CodeUses(this, forAnyClass: false);

    /// <summary>The same for its generic code itself, with parameters for which any class can stand.</summary>
    public CodeUses OpenUses => field ??= new CodeUses(this, forAnyClass: true);

    /// <summary>Its classes and structs, and what they are derived from.</summary>
    public ClassesBelow Classes => field ??= new ClassesBelow(this);

    /// <summary>Which structs of the assembly have which interfaces.</summary>
    public StructWays StructWays => field ??= new StructWays(this);

    public bool HasAttribute(CustomAttributeHandleCollection attributes, string name)
        => attributes.Any(a => AttributeName(a) == name);

    public string AttributeName(CustomAttributeHandle attribute) => AttributeName(Metadata.GetCustomAttribute(attribute).Constructor);

    /// <summary>Whether .NET finds an attribute here by which it goes itself, such as that of an inline array.</summary>
    public bool HasAttributeOfDotnet(CustomAttributeHandleCollection attributes, string name) => attributes.Any(a => IsAttributeOfDotnet(a, name));

    /// <summary>
    /// Whether .NET lets this library name what is private in some other one. No library of .NET declares the attribute. Those who want that do it themselves, and it names the other library.
    /// </summary>
    public bool IgnoresAccess => _ignoresAccess ??= HasAttributeOfDotnet(Metadata.GetAssemblyDefinition().GetCustomAttributes(), "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute");

    private bool? _ignoresAccess;

    /// <summary>
    /// The runtime compares the name of an attribute and the namespace beside it, as they stand in the file. It does not ask in which library the attribute is, in which other type it stands or which type arguments it has. So
    /// what it does is not decided by the whole name that C# has for the type.
    /// </summary>
    public bool IsAttributeOfDotnet(CustomAttributeHandle attribute, string name)
    {
        EntityHandle type = AttributeType(Metadata.GetCustomAttribute(attribute).Constructor);
        if (type.Kind == HandleKind.TypeSpecification)
        {
            BlobReader signature = Metadata.GetBlobReader(Metadata.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
            SignatureTypeCode code = signature.ReadSignatureTypeCode();
            if (code == SignatureTypeCode.GenericTypeInstance) code = signature.ReadSignatureTypeCode();
            if (code != SignatureTypeCode.TypeHandle) return false;
            type = signature.ReadTypeHandle();
        }
        (StringHandle space, StringHandle last) = type.Kind switch
        {
            HandleKind.TypeDefinition => (Metadata.GetTypeDefinition((TypeDefinitionHandle)type).Namespace, Metadata.GetTypeDefinition((TypeDefinitionHandle)type).Name),
            HandleKind.TypeReference => (Metadata.GetTypeReference((TypeReferenceHandle)type).Namespace, Metadata.GetTypeReference((TypeReferenceHandle)type).Name),
            _ => default,
        };
        return (space.IsNil ? Metadata.GetString(last) : $"{Metadata.GetString(space)}.{Metadata.GetString(last)}") == name;
    }

    /// <summary>Whether a type is one that the compiler has written, such as that behind an iterator, or stands inside of one.</summary>
    public bool IsMadeByCompiler(TypeDefinitionHandle type)
    {
        for (; !type.IsNil; type = Metadata.GetTypeDefinition(type).GetDeclaringType())
            if (HasAttribute(Metadata.GetTypeDefinition(type).GetCustomAttributes(), CompilerMark)) return true;
        return false;
    }

    /// <summary>
    /// Whether a type is a <c>record</c>. The compiler writes a method into it whose name nobody can write in C#. A struct has nothing of that kind, and is taken for one when it has both operators and either
    /// <c>PrintMembers</c> or <c>ToString</c> with the mark of the compiler. In a <c>record struct</c> nobody else may write the operators, but anybody can put the mark on them in another struct. And one whose author wrote
    /// both of the other methods is not found. So for a struct nothing follows from this but which methods a list names.
    /// </summary>
    public bool IsRecord(TypeDefinitionHandle type)
    {
        MethodDefinition[] methods = [.. Metadata.GetTypeDefinition(type).GetMethods().Select(Metadata.GetMethodDefinition)];
        return methods.Any(m => Metadata.StringComparer.Equals(m.Name, "<Clone>$")) || (CodeTypes.IsStruct(this, type) && IsMarked("op_Equality") && IsMarked("op_Inequality") && (IsMarked("PrintMembers") || IsMarked("ToString")));

        bool IsMarked(string name) => methods.Any(m => Metadata.StringComparer.Equals(m.Name, name) && HasAttribute(m.GetCustomAttributes(), CompilerMark));
    }

    private const string CompilerMark = "System.Runtime.CompilerServices.CompilerGeneratedAttribute";

    /// <summary>Whether a type has a name that nobody can write in C#, or stands in one, or is one of the attributes that the compiler puts into an assembly for itself.</summary>
    public bool HasHiddenName(TypeDefinitionHandle type)
    {
        for (; !type.IsNil; type = Metadata.GetTypeDefinition(type).GetDeclaringType())
            if (Metadata.GetTypeDefinition(type) is var definition && ((Metadata.GetString(definition.Name) is var name && name.Contains('<') && !IsForOneFile(name)) || HasAttribute(definition.GetCustomAttributes(), "Microsoft.CodeAnalysis.EmbeddedAttribute"))) return true;
        return false;
    }

    /// <summary>Whether a person wrote the type with this name, with the word <c>file</c>. The compiler puts the name of the file and a number of 64 digits in front of its own: <c>&lt;Prices&gt;F…__Rate</c>.</summary>
    private static bool IsForOneFile(string name)
        => name.IndexOf(">F", StringComparison.Ordinal) is > 0 and var end && name.Length > end + 68 && name.Skip(end + 2).Take(64).All(char.IsAsciiHexDigitUpper) && name.AsSpan(end + 66).StartsWith("__");

    /// <summary>
    /// Whether no class is derived from this one: it is sealed, or only the code of this assembly can name it, and has no such class.
    /// </summary>
    public bool IsLast(TypeDefinitionHandle type)
    {
        TypeDefinition definition = Metadata.GetTypeDefinition(type);
        // Of an interface there is no object at all, only of the types that have it. .NET does not mind when it says that it is sealed.
        if ((definition.Attributes & TypeAttributes.Interface) != 0) return false;
        if ((definition.Attributes & TypeAttributes.Sealed) != 0) return true;
        // Behind a generic class there may be any other.
        return definition.GetGenericParameters().Count == 0 && IsHidden(type) && (_bases ??= FindBases()) is { } bases && !bases.Contains(type);
    }

    /// <summary>The classes of this assembly that others in it are derived from.</summary>
    private HashSet<TypeDefinitionHandle>? _bases;

    private HashSet<TypeDefinitionHandle> FindBases()
    {
        using CodeLibrary.StrictUse strict = Library.Strict();
        var bases = new HashSet<TypeDefinitionHandle>();
        foreach (EntityHandle of in Metadata.TypeDefinitions.Select(t => Metadata.GetTypeDefinition(t).BaseType).Where(static t => !t.IsNil).Distinct())
        {
            try
            {
                // No compiler writes a type of the same file as one from elsewhere, but .NET finds it by that name, too.
                (CodeAssembly assembly, TypeDefinitionHandle type) = CilMethod.DefinitionOf(CilMethod.TypeAt(this, of, CilContext.None), this);
                if (assembly == this) bases.Add(type);
            }
            catch (NotModeledException)
            {
                // Without its base class .NET does not load a class. The library that is missing here can say that the class has moved to this assembly.
                if (OwnTypeLike(of) is { } own) bases.Add(own);
            }
        }
        return bases;
    }

    /// <summary>The own name of a method that a token names, without its type.</summary>
    public string NameOfMethod(EntityHandle method) => method.Kind switch
    {
        HandleKind.MethodDefinition => Metadata.GetString(Metadata.GetMethodDefinition((MethodDefinitionHandle)method).Name),
        HandleKind.MemberReference => Metadata.GetString(Metadata.GetMemberReference((MemberReferenceHandle)method).Name),
        _ => throw new NotModeledException("a damaged token"),
    };

    private readonly Dictionary<TypeDefinitionHandle, bool> _finalizers = [];

    /// <summary>Whether .NET may run a method of a class at a time of its own, when nobody has the object any more. The class can have it from a base class.</summary>
    public bool HasFinalizer(TypeDefinitionHandle type)
    {
        if (_finalizers.TryGetValue(type, out bool has)) return has;
        using CodeLibrary.StrictUse strict = Library.Strict();
        try
        {
            CodeAssembly core = Library.Load("System.Private.CoreLib");
            // A method with any name can say that it stands for this one, and one with this name can be a method like any other.
            has = !core.TryFindType("System.Object", out TypeDefinitionHandle root) || CilMethod.OfType(core, root).FirstOrDefault(static m => m.Name == "Finalize") is not { } nothing
                || VirtualMethods.On(this, type, [], nothing) is not { } found || !found.Equals(nothing);
        }
        catch (NotModeledException)
        {
            has = true;
        }
        _finalizers.Add(type, has);
        return has;
    }

    /// <summary>Whether only the code of this assembly can name a type.</summary>
    private bool IsHidden(TypeDefinitionHandle type)
    {
        if (Library.IsNothingHidden) return false;
        for (; !type.IsNil; type = Metadata.GetTypeDefinition(type).GetDeclaringType())
        {
            switch (Metadata.GetTypeDefinition(type).Attributes & TypeAttributes.VisibilityMask)
            {
                case TypeAttributes.NestedPrivate:
                    return true;
                case TypeAttributes.NotPublic or TypeAttributes.NestedAssembly or TypeAttributes.NestedFamANDAssem when !CodeTypes.HasFriends(this):
                    return true;
            }
        }
        return false;
    }

    private string AttributeName(EntityHandle constructor) => AttributeType(constructor) is { IsNil: false } type ? NameOf(type) : "";

    private EntityHandle AttributeType(EntityHandle constructor) => constructor.Kind switch
    {
        HandleKind.MethodDefinition => Metadata.GetMethodDefinition((MethodDefinitionHandle)constructor).GetDeclaringType(),
        HandleKind.MemberReference => Metadata.GetMemberReference((MemberReferenceHandle)constructor).Parent,
        _ => default,
    };
}

/// <summary>The assemblies a model is made from. Each is read once.</summary>
/// <param name="find">The path of an assembly by its simple name, or null.</param>
/// <param name="opened">Is given each assembly before it is used.</param>
internal sealed class CodeLibrary(Func<string, string?> find, Action<CodeAssembly>? opened = null) : IDisposable
{
    private readonly Dictionary<string, CodeAssembly> _loaded = [];

    /// <summary>All that were read from a file. When a file is opened again, the first one of it is only here.</summary>
    private readonly List<CodeAssembly> _read = [];

    /// <summary>Those that were only read to see what they do to the fields of others, by their paths.</summary>
    private readonly Dictionary<string, CodeAssembly> _besides = [];

    /// <summary>Those whose file is not there, as far as the program names them.</summary>
    private readonly Dictionary<string, CodeAssembly> _missing = [];

    /// <summary>
    /// Whether the program names fields of two types with this name, in libraries whose files are not there. When one of the types is derived from the other, both can be one field: an older program names it by the class that it was in.
    /// </summary>
    public bool HasTwoNames(string field)
    {
        if (_fieldsOfMissing is null)
        {
            _fieldsOfMissing = [];
            foreach (CodeAssembly assembly in Program)
                foreach (MemberReferenceHandle handle in assembly.Metadata.MemberReferences)
                {
                    MemberReference member = assembly.Metadata.GetMemberReference(handle);
                    if (member.GetKind() != MemberReferenceKind.Field) continue;
                    try
                    {
                        (CodeAssembly home, TypeDefinitionHandle type) = CilMethod.DefinitionOf(CilMethod.TypeAt(assembly, member.Parent, CilContext.None), assembly);
                        if (!home.IsMissing) continue;
                        string name = assembly.Metadata.GetString(member.Name);
                        if (!_fieldsOfMissing.TryGetValue(name, out HashSet<(CodeAssembly, TypeDefinitionHandle)>? types)) _fieldsOfMissing.Add(name, types = []);
                        types.Add((home, type));
                    }
                    catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
                    {
                        // A field that nobody can name here is not written by a model either.
                    }
                }
        }
        return _fieldsOfMissing.TryGetValue(field, out HashSet<(CodeAssembly, TypeDefinitionHandle)>? with) && with.Count > 1;
    }

    private Dictionary<string, HashSet<(CodeAssembly, TypeDefinitionHandle)>>? _fieldsOfMissing;

    private int _strict;

    /// <summary>Whether a library whose file is not there is refused now.</summary>
    public bool IsStrict => _strict > 0;

    /// <summary>
    /// Until this is disposed, a library whose file is not there is refused, and is not what the program says of it. Only a model with one memory can say of all the rest that nobody knows it. A model with places cannot, and
    /// neither can whoever asks what .NET loads, who writes a field, what is below a class, or what an old test runs.
    /// </summary>
    public StrictUse Strict() => new(this);

    /// <summary>See <see cref="Strict"/>.</summary>
    public readonly ref struct StrictUse
    {
        private readonly CodeLibrary _library;

        public StrictUse(CodeLibrary library)
        {
            _library = library;
            library._strict++;
        }

        public void Dispose() => _library._strict--;
    }

    public static NotModeledException NotThere(string name) => new($"the missing assembly {name}");

    /// <summary>Whether another library has a type with the name of one that was looked for.</summary>
    /// <param name="path">The name, see <see cref="CodeAssembly.HasAt"/>.</param>
    /// <param name="missing">The library without a file in which it was looked for.</param>
    public bool IsElsewhere(string path, string missing) => Program.Concat([.. _loaded.Values]).Any(a => a.Name != missing && a.HasAt(path));

    /// <summary>Whether anybody has asked for a library whose file is not there.</summary>
    public bool HasMissing => _missing.Count > 0;

    /// <summary>Types that have one of such a library above them, or not. See <see cref="MemoryTranslator.HasUnknownAbove"/>.</summary>
    public Dictionary<CilType, bool> WithUnknownAbove { get; } = new(ByHome);

    private readonly List<CodeAssembly> _opened = [];
    private List<CodeAssembly>? _program;

    public IEnumerable<CodeAssembly> All => _loaded.Values;

    /// <summary>
    /// The program, as far as it is known: the assemblies that were opened, those that they refer to and that lie beside them, and every other one that was loaded. The ones of .NET are left out.
    /// </summary>
    public IEnumerable<CodeAssembly> Program
    {
        get
        {
            // To answer this can load the core library, which must not happen while the loaded ones are gone through.
            _ = SourcesOfDotnet;
            _program ??= FindProgram();
            return [.. _program, .. _loaded.Values.Where(a => !a.IsPartOfDotnet && !_program.Contains(a))];
        }
    }

    /// <summary>The state of the sources that the core library was made from. Every other library of the same .NET is from the same one. Null when nobody can tell, and then none counts as a part of .NET.</summary>
    public string? SourcesOfDotnet
    {
        get
        {
            if (_hasSourcesOfDotnet) return field;
            _hasSourcesOfDotnet = true;
            try
            {
                field = Load("System.Private.CoreLib").MadeFrom;
            }
            catch (NotModeledException)
            {
                field = null;
            }
            return field;
        }
    }

    private bool _hasSourcesOfDotnet;

    /// <summary>Whether the library with a name is there, and is a part of .NET.</summary>
    public bool IsPartOfDotnet(string name)
    {
        try
        {
            return Load(name).IsPartOfDotnet;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>Whether a library of the program may name what is private in others. It does not matter in which: then nothing counts as private.</summary>
    public bool IsNothingHidden => Program.Any(static a => a.IgnoresAccess);

    /// <summary>Whether some assembly of the program gets a reference to a field by its name, with <c>[UnsafeAccessor]</c>. It does not matter who can name the field in C#. The type is not looked at.</summary>
    /// <param name="home">The assembly with the field.</param>
    /// <param name="field">The field.</param>
    public bool ReachesField(CodeAssembly home, FieldDefinitionHandle field)
    {
        string name = home.Metadata.GetString(home.Metadata.GetFieldDefinition(field).Name);
        return home.ReachesField(name) || Program.Any(from => from.ReachesField(name));
    }

    /// <summary>Whether ways out of different loops meet in every method that is asked for from now on. Otherwise they do where the model would have many copies without that.</summary>
    public bool RoundsMeet { get; set; }

    /// <summary>What was made of each method so far. Null while it is being translated.</summary>
    public Dictionary<CilMethod, MethodModel?> Models { get; } = [];

    /// <summary>What was made of each method for one memory so far, or why there is nothing.</summary>
    public Dictionary<CilMethod, (MethodModel? Model, NotModeledException? Refusal)> ModelsInMemory { get; } = [];

    /// <summary>What stands in the tables of the files, as models with one memory write it.</summary>
    public Dictionary<(CodeAssembly Assembly, FieldDefinitionHandle Field), string> TablesInMemory { get; } = [];

    /// <summary>What the callers of a method have to know about its model with one memory. There is nothing here for methods that call each other.</summary>
    public Dictionary<CilMethod, UntouchedObjects.Manners> MannersInMemory { get; } = [];

    /// <summary>What is known of the objects that come to calls, by its text.</summary>
    public Dictionary<string, Arrivals> Arrivals { get; } = [];

    /// <summary>The method of which was asked last who decides its unknown calls, with the answer.</summary>
    public (CilMethod Method, IReadOnlyList<OpenCall> Calls)? LastDecided { get; set; }

    /// <summary>Each method that was asked for as its model needs it, with all that is known of the objects that come to the calls of others.</summary>
    public Dictionary<CilMethod, CilMethod> Closest { get; } = [];

    /// <summary>What finished models have in them, for those who ask where objects go.</summary>
    public Dictionary<CilMethod, ModelSummary> Summaries { get; } = [];

    /// <summary>Why methods have no model with one memory, with all that they call. Null for one that has.</summary>
    public Dictionary<CilMethod, NotModeledException?> RefusedInMemory { get; } = [];

    /// <summary>The methods of which it is known whether a <c>finally</c> block can run in them after an exception was thrown.</summary>
    public Dictionary<CilMethod, bool> LastBlocks { get; } = [];

    /// <summary>Whether methods of .NET have a model with one memory, with all of .NET that they call.</summary>
    public Dictionary<CilMethod, bool> KnownOfDotnet { get; } = [];

    /// <summary>Whether an assembly belongs to the program: it is none of .NET, or it is the one that somebody asks about.</summary>
    public bool IsOfProgram(CodeAssembly assembly) => !assembly.IsPartOfDotnet || _opened.Contains(assembly);

    /// <summary>
    /// Why methods have no model, or null when that is not kept. Whoever asks about many methods that call the same ones wants it. A method in a circle of calls may be told another place
    /// in the circle than without it.
    /// </summary>
    public Dictionary<CilMethod, NotModeledException>? Refusals { get; set; }

    /// <summary>What is known of the static fields.</summary>
    public StaticFields StaticFields { get; } = new();

    /// <summary>Which types .NET loads.</summary>
    public LoadedTypes LoadedTypes { get; } = new();

    /// <summary>How the types stand in memory, for models with one memory.</summary>
    public MemoryLayouts MemoryLayouts => field ??= new MemoryLayouts(this);

    /// <summary>The classes of an assembly of which there can be objects, and those of them that are exceptions.</summary>
    public Dictionary<(CodeAssembly Assembly, bool OnlyExceptions), CilType[]> ClassesOf { get; } = [];

    /// <summary>What a type is derived from and has as interfaces. See <see cref="MemoryTranslator.AllAbove"/>.</summary>
    public Dictionary<CilType, TypeAbove[]> Above { get; } = new(ByHome);

    /// <summary>For a type, which others can be it or be below it.</summary>
    public Dictionary<CilType, Dictionary<CilType, bool>> CanStandBehind { get; } = new(ByHome);

    /// <summary>For a method that a call names, the one that an object of a class runs.</summary>
    public Dictionary<CilMethod, Dictionary<CilType, CilMethod?>> RunBy { get; } = [];

    /// <summary>
    /// The types that have a name in a memory. A memory knows the type of an object by it, so no two types may have one name. What C# writes for its own types belongs to these: a class can be called <c>@int</c>.
    /// </summary>
    private readonly Dictionary<string, (string Identity, CilType? Type)> _typeNames = s_ownNames.ToDictionary(static n => n, static n => (n, (CilType?)null));

    private static readonly string[] s_ownNames = ["bool", "char", "sbyte", "byte", "short", "ushort", "int", "uint", "long", "ulong", "nint", "nuint", "float", "double", "string", "object", "void", "variables"];

    private readonly Dictionary<string, string> _namesOfTypes = [];

    /// <summary>
    /// What a type is called in a memory. It is how C# writes it, and when another type is written in the same way, the second one of them has its assembly behind that. Null for a type that nobody can tell from others.
    /// </summary>
    /// <remarks>
    /// The name of <c>Box&lt;string&gt;</c> is made of that of <c>Box</c> and that of <c>string</c>. So it is the same one that a model for any class <c>T</c> makes of the name of <c>Box&lt;T&gt;</c> when <c>T</c> is <c>string</c>.
    /// </remarks>
    public string? NameOf(CilType type)
    {
        if (IdentityOf(type) is not { } identity) return null;
        if (_namesOfTypes.TryGetValue(identity, out string? known)) return known;
        if (NameOfParts(type) is not { } name) return null;
        if (type.Kind is CilTypeKind.Named)
        {
            // What a model for any class puts in for a type parameter begins with this mark.
            if (name.Contains(AnyClass.Mark, StringComparison.Ordinal)) return null;
            if (!IsFree()) name = $"{type.Text} of {type.Assembly!.Resolve(type.Handle).Assembly.Name}";
            while (!IsFree()) name += " (another one)";
        }
        // Only with commas and brackets in the names of the parts.
        else if (!IsFree()) return null;
        _typeNames[name] = (identity, type);
        _namesOfTypes.Add(identity, name);
        return name;

        bool IsFree() => !_typeNames.TryGetValue(name, out var taken) || taken.Identity == identity;
    }

    private readonly Dictionary<string, CilMethod> _methodsByName = [];

    /// <summary>The method that has a name in a model, or null when none was named so.</summary>
    public CilMethod? MethodNamed(string name) => _methodsByName.GetValueOrDefault(name);

    /// <summary>What a method is called in a model: as C# writes it, with the names of its types. Where another method of the type can have the same name, for some types or for all, the second one has a number behind it. So with the names of other types put in, this is the name that the method has for those. Null for a method that nobody can tell from others.</summary>
    public string? NameOf(CilMethod method)
    {
        string?[] arguments = [.. method.TypeArguments.Select(OfType)], parameters = [.. method.Signature.ParameterTypes.Select(OfType)];
        if (OfType(MemoryCode.TypeOf(method)) is not { } type || arguments.Contains(null) || parameters.Contains(null)) return null;
        string name = $"{type}.{method.Name}{(arguments.Length > 0 ? $"<{string.Join(", ", arguments)}>" : "")}({string.Join(", ", parameters)}){NumberOf(method)}";
        _methodsByName.TryAdd(name, method);
        return name;

        // The mark of `in` says nothing about which method it is. Two methods that differ only in the type of a function pointer have different numbers.
        string? OfType(CilType one) => one.Text == CilTypeReader.FunctionPointer ? "delegate*" : one.IsPlace && one.Modifier is not null ? OfType(one.Element!) is { } of ? of + "&" : null : NameOf(MemoryLayouts.Unmarked(one));
    }

    private readonly Dictionary<(CodeAssembly, MethodDefinitionHandle), string> _numbersOfMethods = [];

    /// <summary>What stands behind the name of a method when others of its type can have the same: conversions to several types, or <c>Add&lt;T&gt;(T one)</c> beside <c>Add&lt;T&gt;(int one)</c> when <c>T</c> is <c>int</c>.</summary>
    private string NumberOf(CilMethod method)
    {
        if (_numbersOfMethods.TryGetValue((method.Assembly, method.Handle), out string? known)) return known;
        CilMethod[] all = [.. CilMethod.OfType(method.Assembly, method.DeclaringType, method.Name)];
        MethodSignature<CilType> own = all.Single(m => m.Handle == method.Handle).Signature;
        CilMethod[] alike = [.. all.Where(m => m.Signature.GenericParameterCount == own.GenericParameterCount && m.Signature.ParameterTypes.Length == own.ParameterTypes.Length && m.Signature.ParameterTypes.Zip(own.ParameterTypes).All(static p => CanBeWrittenAlike(p.First, p.Second)))];
        int at = Array.FindIndex(alike, m => m.Handle == method.Handle);
        return _numbersOfMethods[(method.Assembly, method.Handle)] = at > 0 ? $" ({(at + 1).ToString(CultureInfo.InvariantCulture)})" : "";
    }

    private static bool CanBeWrittenAlike(CilType a, CilType b)
    {
        if (a.IsPlace && b.IsPlace) return CanBeWrittenAlike(a.Element!, b.Element!);
        return a.Text == b.Text || HasParameter(a) || HasParameter(b);
    }

    /// <summary>Whether a type in the signature of a declaration has a type parameter in it, or something of which the text does not say all.</summary>
    private static bool HasParameter(CilType type) => (type.Kind == CilTypeKind.Other && type.Element is null) || (type.Element is { } element && HasParameter(element)) || type.Arguments.Any(HasParameter);

    /// <summary>The name of a type, made of those of its parts.</summary>
    private string? NameOfParts(CilType type)
    {
        if (type.Kind == CilTypeKind.Generic)
        {
            string?[] arguments = [.. type.Arguments.Select(NameOf)];
            return arguments.Contains(null) || NameOfGeneric(type.Element!) is not { } declared ? null : $"{declared}<{string.Join(", ", arguments)}>";
        }
        if (type.Called.Length > 0)
        {
            string?[] called = [.. type.Called.Select(NameOf)];
            return called.Contains(null) ? null : $"delegate*{(type.IsUnmanaged ? " unmanaged" : "")}<{string.Join(", ", called)}>";
        }
        if (type.Element is not { } element) return type.Text;
        return NameOf(element) is { } of && type.Text.StartsWith(element.Text, StringComparison.Ordinal) ? of + type.Text[element.Text.Length..] : null;
    }

    /// <summary>What stands before the brackets of a generic type. <c>A&lt;T&gt;.B</c> and <c>A.B&lt;T&gt;</c> are written in the same way, too.</summary>
    private string? NameOfGeneric(CilType declared)
    {
        if (IdentityOf(declared) is not { } identity || declared.Text.Contains(AnyClass.Mark, StringComparison.Ordinal)) return null;
        if (_namesOfGeneric.TryGetValue(identity, out string? known)) return known;
        string name = CodeTypes.WithoutNumbers(declared.Text), parameters = CountOfParameters(declared);
        if (!_genericNames.Add(name + parameters))
        {
            name = $"{name} of {declared.Assembly!.Resolve(declared.Handle).Assembly.Name}";
            while (!_genericNames.Add(name + parameters)) name += " (another one)";
        }
        return _namesOfGeneric[identity] = name;

        // With another number of types between the brackets, the names of two types are not the same.
        static string CountOfParameters(CilType declared)
        {
            (CodeAssembly assembly, TypeDefinitionHandle handle) = declared.Assembly!.Resolve(declared.Handle);
            return "`" + assembly.Metadata.GetTypeDefinition(handle).GetGenericParameters().Count.ToString(CultureInfo.InvariantCulture);
        }
    }

    private readonly Dictionary<string, string> _namesOfGeneric = [];
    private readonly HashSet<string> _genericNames = [];

    /// <summary>Whether two types are one. That they are written in the same way is not enough: two assemblies can have a type with one name.</summary>
    public static bool IsOne(CilType a, CilType b)
        => ReferenceEquals(a, b) || (a.Text == b.Text && a.Kind == b.Kind && a.Kind switch
        {
            CilTypeKind.Primitive or CilTypeKind.AnyClass => true,
            CilTypeKind.Named => (a.Assembly == b.Assembly && a.Handle == b.Handle) || HaveOneHome(a, b),
            CilTypeKind.Other when a.Called.Length > 0 => a.IsUnmanaged == b.IsUnmanaged && AreOne(a.Called, b.Called),
            _ => a.Element is { } first ? b.Element is { } second && a.Dimensions == b.Dimensions && a.IsPlace == b.IsPlace && IsOne(first, second) && AreOne(a.Arguments, b.Arguments) : b.Element is null,
        });

    /// <summary>Types as keys. See <see cref="IsOne"/>.</summary>
    public static IEqualityComparer<CilType> ByHome { get; } = EqualityComparer<CilType>.Create(static (a, b) => a is null ? b is null : b is not null && IsOne(a, b), static t => t.Text.GetHashCode(StringComparison.Ordinal));

    private static bool HaveOneHome(CilType a, CilType b)
    {
        try
        {
            return a.Assembly!.Resolve(a.Handle) == b.Assembly!.Resolve(b.Handle);
        }
        catch (NotModeledException)
        {
            // An assembly that is not there. Nobody can say that the two are one.
            return false;
        }
    }

    /// <summary>Where the types are defined that other assemblies name.</summary>
    public Dictionary<(CodeAssembly From, EntityHandle Type), (CodeAssembly Assembly, TypeDefinitionHandle Type)> Homes { get; } = [];

    /// <summary>Whether two lists have the same types.</summary>
    public static bool AreOne(IReadOnlyList<CilType> a, IReadOnlyList<CilType> b)
    {
        if (a.Count != b.Count) return false;
        for (int i = 0; i < a.Count; i++)
            if (!IsOne(a[i], b[i])) return false;
        return true;
    }

    private static bool AreOne(ImmutableArray<CilType> a, ImmutableArray<CilType> b)
    {
        if (a.Length != b.Length) return false;
        for (int i = 0; i < a.Length; i++)
            if (!IsOne(a[i], b[i])) return false;
        return true;
    }

    /// <summary>The type that has a name in a memory, or null when no model has named it.</summary>
    public CilType? TypeNamed(string name) => _typeNames.TryGetValue(name, out (string, CilType? Type) found) ? found.Type : null;

    /// <summary>Type arguments as a key. Two that are written in the same way are not the same.</summary>
    public string KeyOf(IReadOnlyList<CilType> arguments) => string.Join(", ", arguments.Select(a => NameOf(a) ?? a.Text));

    /// <summary>Where a type is defined, and which one it is there. Null for one that is not known.</summary>
    private static string? IdentityOf(CilType type)
    {
        switch (type.Kind)
        {
            case CilTypeKind.Primitive:
                return type.Text;
            case CilTypeKind.Named:
                (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
                return $"{assembly.ModuleId:n}:{MetadataTokens.GetRowNumber(handle).ToString(CultureInfo.InvariantCulture)}";
            case CilTypeKind.Array:
                return IdentityOf(type.Element!) is { } element ? element + "[]" : null;
            case CilTypeKind.Generic:
                string?[] parts = [.. type.Arguments.Prepend(type.Element!).Select(IdentityOf)];
                return parts.Contains(null) ? null : $"<{string.Join(' ', parts)}>";
            case CilTypeKind.AnyClass:
                return type.Text;
            default:
                if (type.Called.Length > 0)
                {
                    string?[] called = [.. type.Called.Select(static t => AnyClass.IsIn(t) ? null : IdentityOf(t))];
                    return called.Contains(null) ? null : $"{(type.IsUnmanaged ? "unmanaged " : "")}*<{string.Join(' ', called)}>";
                }
                // An array with several dimensions, or a pointer.
                return type.Element is not null && type.Modifier is null && IdentityOf(type.Element) is { } of ? $"{type.Text} ({of})" : null;
        }
    }

    /// <summary>The methods that walk LINQ pipelines, by their names. Each has an assembly of its own, which no other refers to.</summary>
    private readonly Dictionary<string, CodeAssembly> _pipelines = [];

    /// <summary>The method that walks a LINQ pipeline.</summary>
    /// <param name="shape">Its steps and how it ends.</param>
    /// <param name="types">What stands for the type parameters.</param>
    public CilMethod PipelineOf(PipelineShape shape, IReadOnlyList<CilType> types)
    {
        if (!_pipelines.TryGetValue(shape.Name, out CodeAssembly? written)) _pipelines.Add(shape.Name, written = CodeAssembly.Written(this, LinqPipelines.Write(shape)));
        return new CilMethod(written, written.Metadata.MethodDefinitions.Single(), new CilContext([], types));
    }

    /// <summary>Structs that nobody has written, for type parameters that only a user of a library can fill.</summary>
    public StandIns StandIns => field ??= new StandIns(this);

    /// <summary>Which classes the objects have that methods give and that stand in fields.</summary>
    public ClassesGiven ClassesGiven { get; } = new();

    /// <summary>The same with all origins, for those who ask from where an object comes.</summary>
    public ClassesGiven Origins { get; } = new(forOrigins: true);

    /// <summary>Opens an assembly at a path. Others that refer to it by name get this one.</summary>
    public CodeAssembly Open(string path)
    {
        CodeAssembly assembly = Take(path);
        Keep(assembly.Name, assembly);
        // The same file again is read again, and is no other part of the program.
        _opened.RemoveAll(a => a.Path == assembly.Path);
        _opened.Add(assembly);
        _program = null;
        _referred.Clear();
        return assembly;
    }

    /// <summary>Reads an assembly, or takes the one that was read already to see what it does.</summary>
    private CodeAssembly Take(string path) => _besides.Remove(Path.GetFullPath(path), out CodeAssembly? read) ? read : Read(path);

    private CodeAssembly Read(string path)
    {
        CodeAssembly assembly = CodeAssembly.Open(this, path);
        _read.Add(assembly);
        return assembly;
    }

    private List<CodeAssembly> FindProgram() => WithReferred([.. _opened.Where(static a => !a.IsPartOfDotnet)]);

    private readonly Dictionary<CodeAssembly, List<CodeAssembly>> _referred = [];

    /// <summary>The libraries that one refers to, itself or by another one. .NET does not count, nor does one whose file is not there.</summary>
    public List<CodeAssembly> ReferredBy(CodeAssembly library) => _referred.TryGetValue(library, out List<CodeAssembly>? known) ? known : _referred[library] = WithReferred([library])[1..];

    /// <summary>Some libraries, and behind them all that they refer to.</summary>
    private List<CodeAssembly> WithReferred(List<CodeAssembly> found)
    {
        var seen = new HashSet<string>(found.Select(static a => a.Name), StringComparer.OrdinalIgnoreCase);
        for (int i = 0; i < found.Count; i++)
        {
            string folder = Path.GetDirectoryName(Path.GetFullPath(found[i].Path)) ?? ".";
            MetadataReader metadata = found[i].Metadata;
            foreach (AssemblyReference reference in metadata.AssemblyReferences.Select(metadata.GetAssemblyReference))
            {
                string name = metadata.GetString(reference.Name);
                if (seen.Add(name) && (_loaded.GetValueOrDefault(name) ?? ReadBeside(Path.Combine(folder, name + ".dll"))) is { IsPartOfDotnet: false } other) found.Add(other);
            }
        }
        return found;
    }

    private CodeAssembly? ReadBeside(string path)
    {
        path = Path.GetFullPath(path);
        if (_besides.TryGetValue(path, out CodeAssembly? known)) return known;
        try
        {
            if (!File.Exists(path)) return null;
            _besides.Add(path, known = Read(path));
            return known;
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or BadImageFormatException)
        {
            // It is there, and is not what its name says.
            return null;
        }
    }

    // One that is refused must not be there when the next question comes.
    private CodeAssembly Keep(string name, CodeAssembly assembly)
    {
        try
        {
            opened?.Invoke(assembly);
        }
        catch
        {
            _program = null;
            _referred.Clear();
            assembly.Dispose();
            throw;
        }
        // A type of a library whose file is not there can have moved to this one.
        if (HasMissing || (_loaded.TryGetValue(name, out CodeAssembly? before) && before != assembly)) Homes.Clear();
        _loaded[name] = assembly;
        return assembly;
    }

    public CodeAssembly Load(string name)
    {
        if ((_loaded.GetValueOrDefault(name) ?? StandIns.Named(name) ?? (IsStrict ? null : _missing.GetValueOrDefault(name))) is { } known) return known;
        if (find(name) is not { } path)
        {
            if (name.EndsWith(MissingLibrary.Unknown, StringComparison.Ordinal)) throw new NotModeledException($"a type of the missing assembly {name[..^MissingLibrary.Unknown.Length]}, of which nobody knows what is above it");
            if (IsStrict) throw NotThere(name);
            CodeAssembly missing = MissingLibrary.Read(this, name);
            return _missing[name] = missing;
        }
        try
        {
            return Keep(name, Take(path));
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or BadImageFormatException)
        {
            throw new NotModeledException($"the unreadable assembly {name}");
        }
    }

    /// <summary>Looks beside a file and then among the assemblies of .NET.</summary>
    /// <param name="path">The file.</param>
    /// <param name="framework">The folder with these, or null for those of the .NET that the file was built for.</param>
    /// <exception cref="DirectoryNotFoundException">The file is for another .NET than this program, and that is not installed.</exception>
    public static CodeLibrary Beside(string path, string? framework = null)
    {
        string folder = Path.GetDirectoryName(Path.GetFullPath(path)) ?? ".";
        framework ??= OtherDotnet(path, Path.GetDirectoryName(Path.TrimEndingDirectorySeparator(RuntimeEnvironment.GetRuntimeDirectory())));
        string runtime = AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES") as string ?? "";
        return new CodeLibrary(name =>
        {
            string beside = Path.Combine(folder, name + ".dll");
            if (File.Exists(beside)) return beside;
            if (framework is not null) return Path.Combine(framework, name + ".dll") is var there && File.Exists(there) ? there : null;
            return runtime.Split(Path.PathSeparator).FirstOrDefault(p => Path.GetFileNameWithoutExtension(p) == name);
        });
    }

    /// <summary>
    /// The folder of the .NET that a program or test project was built for, or null when it is the one that runs this. A model of a method of .NET has to come from the
    /// version that the tests will load: the same method can have another body in the next one. It is the newest release of this version that is installed, as <c>dotnet</c> takes it.
    /// </summary>
    /// <param name="path">The program or test project.</param>
    /// <param name="shared">Where each installed version has a folder.</param>
    /// <exception cref="DirectoryNotFoundException">That version is not installed.</exception>
    internal static string? OtherDotnet(string path, string? shared)
    {
        if (VersionOf(path) is not { } wanted || wanted.Major == Environment.Version.Major) return null;
        string? newest = shared is null || !Directory.Exists(shared) ? null
            : Directory.EnumerateDirectories(shared).Where(static d => !Path.GetFileName(d).Contains('-', StringComparison.Ordinal))
                .Select(static d => (Folder: d, Version: Version.TryParse(Path.GetFileName(d), out Version? version) ? version : null))
                .Where(d => d.Version is not null && d.Version.Major == wanted.Major && d.Version.Minor == wanted.Minor).OrderBy(static d => d.Version).LastOrDefault().Folder;
        return newest ?? throw new DirectoryNotFoundException(
            $"{path} is for .NET {wanted.ToString(2)}, and that is not installed beside the .NET {Environment.Version.ToString(2)} that runs diesis. Install it, or name its folder with --framework.");
    }

    /// <summary>The version of .NET that an assembly was built for, or null when it does not say so. A library for .NET Standard runs on any.</summary>
    private static Version? VersionOf(string path)
    {
        try
        {
            using var file = new PEReader(File.OpenRead(path));
            MetadataReader metadata = file.GetMetadataReader();
            foreach (CustomAttributeHandle handle in metadata.GetAssemblyDefinition().GetCustomAttributes())
            {
                CustomAttribute attribute = metadata.GetCustomAttribute(handle);
                if (attribute.Constructor.Kind != HandleKind.MemberReference
                    || metadata.GetMemberReference((MemberReferenceHandle)attribute.Constructor).Parent is not { Kind: HandleKind.TypeReference } type
                    || !metadata.StringComparer.Equals(metadata.GetTypeReference((TypeReferenceHandle)type).Name, "TargetFrameworkAttribute")) continue;
                BlobReader value = metadata.GetBlobReader(attribute.Value);
                value.ReadUInt16();
                var name = new FrameworkName(value.ReadSerializedString() ?? "");
                return name.Identifier == ".NETCoreApp" ? name.Version : null;
            }
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or BadImageFormatException or InvalidOperationException or ArgumentException)
        {
            // Whoever opens it next says what is wrong with it.
        }
        return null;
    }

    public void Dispose()
    {
        foreach (CodeAssembly assembly in _read.Concat(_pipelines.Values)) assembly.Dispose();
        StandIns.Dispose();
        foreach (CodeAssembly missing in _missing.Values) missing.Dispose();
        _read.Clear();
        _loaded.Clear();
        _besides.Clear();
        _pipelines.Clear();
    }
}

/// <summary>A method of an assembly, with what its signature says.</summary>
internal sealed partial class CilMethod : IEquatable<CilMethod>
{
    private readonly string? _about;
    private readonly bool _isNamedByTheRuntime;

    /// <param name="assembly">Where it is defined.</param>
    /// <param name="handle">Which one it is there.</param>
    /// <param name="context">What stands for the type parameters of its type and for its own. Without it, the method is as it is declared.</param>
    /// <param name="functions">The delegates that it is given.</param>
    /// <param name="initializer">Which part of a static constructor it is, if it is only a part.</param>
    /// <param name="knownTypes">The <c>System.Type</c> arguments whose runtime types are known.</param>
    public CilMethod(CodeAssembly assembly, MethodDefinitionHandle handle, CilContext? context = null, IReadOnlyList<CodeFunction>? functions = null, StaticInitializer? initializer = null, IReadOnlyList<CodeTypeArgument>? knownTypes = null)
    {
        Initializer = initializer;
        Functions = functions ?? [];
        KnownTypes = knownTypes ?? [];
        Context = context ?? CilContext.None;
        Assembly = assembly;
        Handle = handle;
        MethodDefinition definition = Definition;
        IsStatic = (definition.Attributes & MethodAttributes.Static) != 0;
        _isNamedByTheRuntime = IsNamedByTheRuntime(definition);
        Name = assembly.Metadata.GetString(definition.Name);
        // What a message asks for has to be there when the file is closed already.
        _about = Name.StartsWith('<') ? assembly.CompilerNames.AboutOf(handle) : null;
        TypeName = CodeTypes.TextOf(assembly.NameOf(definition.GetDeclaringType()), Context.OfType);
        Signature = definition.DecodeSignature(assembly.Types, Context);
        if (initializer is null) return;
        FieldDefinition field = assembly.Metadata.GetFieldDefinition(initializer.Field);
        Name = CodeTypes.NameOf(assembly.Metadata.GetString(field.Name));
        Signature = new MethodSignature<CilType>(Signature.Header, field.DecodeSignature(assembly.Types, CilContext.None), 0, 0, []);
        _about = $"{TypeName}.{Name}";
    }

    public CodeAssembly Assembly { get; }

    /// <summary>What the file says of it. It is asked for each time, since it has a way into the file of its own, which stays when the file is closed.</summary>
    public MethodDefinition Definition => Assembly.Metadata.GetMethodDefinition(Handle);

    public MethodDefinitionHandle Handle { get; }

    public string Name { get; }

    /// <summary>Which part of a static constructor it is, or null for a whole method.</summary>
    public StaticInitializer? Initializer { get; }

    public CilContext Context { get; }

    public IReadOnlyList<CilType> TypeArguments => Context.OfMethod;

    /// <summary>Whether it is generic, or in a generic type, and the type parameters are not known.</summary>
    public bool IsOpen => Signature.GenericParameterCount != TypeArguments.Count
        || Assembly.Metadata.GetTypeDefinition(DeclaringType).GetGenericParameters().Count != Context.OfType.Count;

    /// <summary>The type it belongs to, as a person writes it.</summary>
    public string TypeName { get; }

    public MethodSignature<CilType> Signature { get; }

    /// <summary>The delegates that a call hands over. A method has a model of its own for each choice of them.</summary>
    public IReadOnlyList<CodeFunction> Functions { get; }

    /// <summary>The known <c>System.Type</c> values that a call hands over. A method has a model of its own for each choice of them.</summary>
    public IReadOnlyList<CodeTypeArgument> KnownTypes { get; }

    /// <summary>For a method that a class inherits and that calls what the class has in its own way: the class. The method then has a model of its own for each such class. Else null.</summary>
    public CilType? On { get; init; }

    /// <summary>Which objects come to its calls when a certain method uses it. It then has a model of its own, with one memory, for this use. Else null.</summary>
    public Arrivals? Arrivals { get; private set; }

    /// <summary>The same method for another use, or without one.</summary>
    public CilMethod With(Arrivals? arrivals)
    {
        if (Equals(Arrivals, arrivals)) return this;
        var other = (CilMethod)MemberwiseClone();
        other.Arrivals = arrivals;
        other._hash = null;
        return other;
    }

    /// <summary>Whether it is a lambda without captured variables. It has an object without fields, of which nobody ever asks anything.</summary>
    /// <remarks>Anybody can write the mark of the compiler. So the code is asked whether that is so.</remarks>
    public bool HasNoObject => _hasNoObject ??= !IsStatic && !IsConstructor && !IsVirtual && Assembly.IsMadeByCompiler(DeclaringType) && !CodeTypes.IsStruct(Assembly, DeclaringType) && Assembly.IsLast(DeclaringType)
        && Assembly.Metadata.GetTypeDefinition(DeclaringType) is var type && type.GetFields().All(f => (Assembly.Metadata.GetFieldDefinition(f).Attributes & FieldAttributes.Static) != 0)
        && CodeTypes.IsPlainClass(Assembly, DeclaringType) && Address != 0
        && !CilCode.Read(Assembly.BodyAt(Address).GetILReader(), Display).Any(static i => i.Operation == ILOpCode.Ldarg_0
            || (i.Operation is ILOpCode.Ldarg_s or ILOpCode.Ldarg or ILOpCode.Ldarga_s or ILOpCode.Ldarga or ILOpCode.Starg_s or ILOpCode.Starg && i.Operand == 0));

    private bool? _hasNoObject;

    /// <summary>What a call hands over, <c>this</c> first.</summary>
    public IReadOnlyList<CodeParameter> Parameters => field ??= ReadParameters();

    public bool IsConstructor => _isNamedByTheRuntime && Name == ".ctor";

    /// <summary>Whether the method runs before the first use of its class. Without the mark for the runtime, one of the same name is a method like any other.</summary>
    public bool IsStaticConstructor => _isNamedByTheRuntime && Name == ".cctor" && IsStatic && Signature is { GenericParameterCount: 0, ParameterTypes.Length: 0 } && Signature.ReturnType.Is(PrimitiveTypeCode.Void);

    /// <summary>The method that .NET runs before the first use of a class. Nil when there is none.</summary>
    /// <exception cref="NotModeledException">
    /// There is one with a parameter, a result, an object or type parameters, and .NET does not load such a class. Or there are several, and .NET runs only one of them.
    /// </exception>
    public static MethodDefinitionHandle StaticConstructorOf(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        MethodDefinitionHandle[] marked = [.. assembly.Metadata.GetTypeDefinition(type).GetMethods()
            .Where(m => assembly.Metadata.GetMethodDefinition(m) is var method && IsNamedByTheRuntime(method) && assembly.Metadata.StringComparer.Equals(method.Name, ".cctor"))];
        if (marked is []) return default;
        return marked is [var only] && assembly.Declared(only).IsStaticConstructor ? only : throw new NotModeledException("a static constructor that .NET does not take");
    }

    public static bool IsNamedByTheRuntime(MethodDefinition method) => (method.Attributes & MethodAttributes.RTSpecialName) != 0;

    /// <summary>Whether it can write the <c>readonly</c> fields of its object: a constructor, or a setter that C# writes with <c>init</c>, whose result has a mark that says so.</summary>
    public bool WritesReadOnlyFields => IsConstructor || Signature.ReturnType.Modifier is { IsRequired: true, Type.Text: "System.Runtime.CompilerServices.IsExternalInit" };

    public bool IsMadeByCompiler => Assembly.HasAttribute(Definition.GetCustomAttributes(), "System.Runtime.CompilerServices.CompilerGeneratedAttribute");

    /// <summary>
    /// Whether the compiler has written the method for something that stands in the code in another way: a lambda, a property without a body, an event, a record. Then no list of methods has to name it.
    /// The mark of the compiler alone does not say so, since anybody can write it, and generators of code do. In a record, a method that has the mark and the name of one that the compiler writes there counts as such.
    /// </summary>
    public bool FollowsFromOtherCode => StandsInAnother || (IsMadeByCompiler && (IsPlainAccessor() || IsOfRecord() || IsOfEvent()));

    /// <summary>Whether it is a lambda, a local function, or what the compiler makes of an iterator or an async method: a part of the method around it.</summary>
    public bool StandsInAnother => (IsMadeByCompiler || Assembly.IsMadeByCompiler(DeclaringType)) && (Name.StartsWith('<') || Assembly.HasHiddenName(DeclaringType));

    /// <summary>Whether it does nothing but read or write a field whose name nobody can write in C#.</summary>
    private bool IsPlainAccessor()
    {
        if (!(Name.StartsWith("get_", StringComparison.Ordinal) || Name.StartsWith("set_", StringComparison.Ordinal))) return false;
        try
        {
            if (Address == 0) return false;
            CilInstruction[] code = [.. CilCode.Read(Assembly.BodyAt(Address).GetILReader(), Display).Where(static i => i.Operation is not (ILOpCode.Nop or ILOpCode.Ldarg_0 or ILOpCode.Ldarg_1 or ILOpCode.Volatile))];
            return code is [{ Operation: ILOpCode.Ldfld or ILOpCode.Ldsfld or ILOpCode.Stfld or ILOpCode.Stsfld } field, { Operation: ILOpCode.Ret }]
                && CodeTypes.FieldOf(Assembly, CilStack.TokenOf(field)) is var (owner, handle) && owner == Assembly && owner.Metadata.GetString(owner.Metadata.GetFieldDefinition(handle).Name).Contains('<');
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // Its code cannot be read. So it is listed, and refused when a model of it is asked for.
            return false;
        }
    }

    private bool IsOfRecord() => Assembly.IsRecord(DeclaringType) && (Name is "Equals" or "op_Equality" or "op_Inequality" or "GetHashCode" or "ToString" or "PrintMembers" or "Deconstruct" or "get_EqualityContract"
        || (IsConstructor && Signature.ParameterTypes is [var copied] && IsOfOwnType(copied)));

    /// <summary>Whether it adds to an event without a body, which has a field of its own name, or takes away from it.</summary>
    private bool IsOfEvent()
    {
        MetadataReader metadata = Assembly.Metadata;
        TypeDefinition type = metadata.GetTypeDefinition(DeclaringType);
        return type.GetEvents().Select(metadata.GetEventDefinition).Any(e => e.GetAccessors() is var both && (both.Adder == Handle || both.Remover == Handle)
            && type.GetFields().Any(f => metadata.StringComparer.Equals(metadata.GetFieldDefinition(f).Name, metadata.GetString(e.Name))));
    }

    /// <summary>
    /// Whether it is <c>==</c>, <c>!=</c> or <c>Equals</c> for two objects of a record, with the signature that the compiler gives them. Its own can all be given null, and do nothing with it but to say no. So a model leaves
    /// null out: whoever writes <c>a == null</c> gets the answer without it. Somebody else may have written an <c>Equals</c> with the mark of the compiler that says something else about null. Its model does not speak about that
    /// case, and a method that calls it with null is refused.
    /// </summary>
    private bool LeavesOutNull => IsMadeByCompiler && Assembly.IsRecord(DeclaringType) && Signature.ParameterTypes.All(IsOfOwnType)
        && (IsStatic ? Name is "op_Equality" or "op_Inequality" && Signature.ParameterTypes.Length == 2 : Name == "Equals" && Signature.ParameterTypes.Length == 1 && AsksForNullFirst());

    /// <summary>Whether <c>Equals</c> does nothing with its parameter before it has asked whether it is null, or leaves that question to the <c>Equals</c> of the record above.</summary>
    private bool AsksForNullFirst()
    {
        try
        {
            CilInstruction[] code = Address == 0 ? [] : [.. CilCode.Read(Assembly.BodyAt(Address).GetILReader(), Display).Where(static i => i.Operation != ILOpCode.Nop)];
            for (int i = 0; i + 1 < code.Length; i++)
            {
                if (code[i].Operation != ILOpCode.Ldarg_1) continue;
                // It may ask first whether both are one object.
                if (code[i + 1].Operation is ILOpCode.Beq or ILOpCode.Beq_s or ILOpCode.Bne_un or ILOpCode.Bne_un_s or ILOpCode.Ceq) continue;
                return code[i + 1].Operation is ILOpCode.Brfalse or ILOpCode.Brfalse_s or ILOpCode.Brtrue or ILOpCode.Brtrue_s
                    || (code[i + 1].Operation is ILOpCode.Call or ILOpCode.Callvirt && Resolve(Assembly, CilStack.TokenOf(code[i + 1]), Context) is { Name: "Equals" } above && !above.Equals(this) && above.LeavesOutNull);
            }
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // The translator reads the same code, and refuses it by name.
        }
        return false;
    }

    /// <summary>Whether a parameter has the type in which the method stands.</summary>
    private bool IsOfOwnType(CilType parameter)
        => (parameter is { IsPlace: true, Element: { } at } ? at : parameter) is var type && (type.Kind == CilTypeKind.Generic ? type.Element! : type) is { Kind: CilTypeKind.Named, Assembly: { } home } own
            && home.Resolve(own.Handle) == (Assembly, DeclaringType);

    /// <summary>
    /// Whether .NET can have the calculation of the result where a call of the method stands. It has it when the code has a single <c>ret</c> and runs straight into that from the calculation. In every other case the result goes
    /// through a variable: with several <c>ret</c>, with a jump to the only one, and when it was in a variable before.
    /// </summary>
    public bool ReturnsCalculation => _returnsCalculation ??= Address == 0 || EndsInCalculation(CilCode.Read(Assembly.BodyAt(Address).GetILReader(), Display));

    private bool? _returnsCalculation;

    private static bool EndsInCalculation(List<CilInstruction> code)
    {
        if (code.Count(static i => i.Operation == ILOpCode.Ret) > 1) return false;
        // To .NET, a jump to the next instruction is none, unless it asks something.
        HashSet<int> targets = [.. code.Where(static i => i.IsBranch && !IsNothing(i)).Select(static i => (int)i.Operand).Concat(code.SelectMany(static i => i.Targets))];
        int at = code.FindIndex(static i => i.Operation == ILOpCode.Ret);
        while (at > 0 && !targets.Contains(code[at].Offset) && IsNothing(code[at - 1])) at--;
        return at <= 0 || !(targets.Contains(code[at].Offset) || code[at - 1].Operation is ILOpCode.Ldloc_0 or ILOpCode.Ldloc_1 or ILOpCode.Ldloc_2 or ILOpCode.Ldloc_3 or ILOpCode.Ldloc_s or ILOpCode.Ldloc);

        static bool IsNothing(CilInstruction i) => i.Operation == ILOpCode.Nop || (i.Operation is ILOpCode.Br or ILOpCode.Br_s && i.Operand == i.Next);
    }

    /// <summary>Whether a call that names this method may run another one. A class can fill the place of each virtual method of an interface, also when the interface says that this is the last one.</summary>
    public bool IsOverridable => IsVirtual && (CodeTypes.IsInterface(Assembly, DeclaringType) || (!IsFinal && !Assembly.IsLast(DeclaringType)));

    public bool IsVirtual => (Definition.Attributes & MethodAttributes.Virtual) != 0;

    /// <summary>Whether C# has another form for a call of it, as for a property or an operator.</summary>
    public bool HasSpecialName => (Definition.Attributes & MethodAttributes.SpecialName) != 0;

    /// <summary>Whether it only says that there is such a method. The code for it stands elsewhere.</summary>
    public bool IsAbstract => (Definition.Attributes & MethodAttributes.Abstract) != 0;

    /// <summary>Whether no class further down can have another method in its place.</summary>
    public bool IsFinal => (Definition.Attributes & MethodAttributes.Final) != 0;

    /// <summary>Whether its name says more than a name, as that of the code of a property.</summary>
    public bool IsSpecialName => (Definition.Attributes & MethodAttributes.SpecialName) != 0;

    /// <summary>Whether a derived class in any assembly can see it.</summary>
    public bool IsForDerivedClasses => (Definition.Attributes & MethodAttributes.MemberAccessMask) is MethodAttributes.Public or MethodAttributes.Family or MethodAttributes.FamORAssem;

    private CodeParameter[] ReadParameters()
    {
        string?[] names = ParameterNames();
        var written = new bool[names.Length];
        var marked = new bool[names.Length];
        var onlyRead = new bool[names.Length];
        foreach (ParameterHandle handle in Definition.GetParameters())
        {
            Parameter parameter = Assembly.Metadata.GetParameter(handle);
            if (parameter.SequenceNumber >= 1 && parameter.SequenceNumber <= names.Length)
                written[parameter.SequenceNumber - 1] = (parameter.Attributes & (ParameterAttributes.Out | ParameterAttributes.In)) == ParameterAttributes.Out;
            if (parameter.SequenceNumber >= 1 && parameter.SequenceNumber <= names.Length)
                marked[parameter.SequenceNumber - 1] = Assembly.NullMarkOf(parameter, Definition) == 2 && !LeavesOutNull;
            if (parameter.SequenceNumber >= 1 && parameter.SequenceNumber <= names.Length && Signature.ParameterTypes[parameter.SequenceNumber - 1].IsPlace)
                onlyRead[parameter.SequenceNumber - 1] = Assembly.HasAttribute(parameter.GetCustomAttributes(), "System.Runtime.CompilerServices.IsReadOnlyAttribute")
                    || Assembly.HasAttribute(parameter.GetCustomAttributes(), "System.Runtime.CompilerServices.RequiresLocationAttribute");
        }
        CilType nothing = Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object);
        CilType?[] tested = TestedTypes();
        IEnumerable<CodeParameter> own = Signature.ParameterTypes.Select((t, i) => Functions.FirstOrDefault(f => f.Parameter == i) is { } function ? ObjectOf(function, names[i])
            : KnownTypes.FirstOrDefault(k => k.Parameter == i) is { } known ? new CodeParameter(names[i], nothing, false, false) { KnownType = known.Type }
            : tested[i] is { } one ? new CodeParameter(names[i], one, CodeTypes.HasPlace(one), false) { IsTested = true, MayBeNull = true }
            : t.IsPlace ? new CodeParameter(names[i], t.Element!, true, written[i]) { Way = written[i] ? ParameterWay.Out : onlyRead[i] ? ParameterWay.In : ParameterWay.Ref } : new CodeParameter(names[i], t, CodeTypes.HasPlace(t), false) { MayBeNull = marked[i] && t.IsReference });
        if (IsStatic) return [.. own];
        if (HasNoObject) return [new CodeParameter("self", nothing, false, false), .. own];
        TypeDefinitionHandle type = DeclaringType;
        CilType self = Assembly.Types.GetTypeFromDefinition(Assembly.Metadata, type, 0);
        return [new CodeParameter("self", On is { } below ? below : Context.OfType.Count == 0 ? self : Assembly.Types.GetGenericInstantiation(self, [.. Context.OfType]), true, IsConstructor) { IsThis = true, Way = CodeTypes.IsStruct(Assembly, type) ? ParameterWay.Ref : ParameterWay.Value }, .. own];

        // In place of a delegate, the object that it runs its method on.
        CodeParameter ObjectOf(CodeFunction function, string? name)
            => function.Method.IsStatic || function.Method.HasNoObject || function.Same is not null ? new CodeParameter(name, nothing, false, false) { Function = function }
                : function.Method.Parameters[0] is var self ? new CodeParameter(name, self.Type, CodeTypes.HasPlace(self.Type), false) { Function = function } : throw new InvalidOperationException();
    }

    /// <summary>For each parameter of the type <c>object</c>: the type for which the method tests it, as <c>Equals(object)</c> does. Null when there is none, or more than one.</summary>
    private CilType?[] TestedTypes()
    {
        var tested = new CilType?[Signature.ParameterTypes.Length];
        if (Address == 0 || Initializer is not null || IsOpen || (Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.Unmanaged)) != 0
            || !Signature.ParameterTypes.Any(static p => p.Is(PrimitiveTypeCode.Object))) return tested;
        var others = new HashSet<int>();
        try
        {
            int loaded = -1;
            foreach (CilInstruction instruction in CilCode.Read(Assembly.BodyAt(Address).GetILReader(), Display))
            {
                if (instruction.Operation == ILOpCode.Nop) continue;
                if (loaded >= 0 && loaded < tested.Length && instruction.Operation is ILOpCode.Isinst or ILOpCode.Castclass or ILOpCode.Unbox_any && Signature.ParameterTypes[loaded].Is(PrimitiveTypeCode.Object))
                {
                    CilType type = CodeTypes.AsInSignature(TypeAt(Assembly, CilStack.TokenOf(instruction), Context));
                    if (tested[loaded] is { } before && !before.SameAs(type)) others.Add(loaded);
                    tested[loaded] = type;
                }
                loaded = instruction.Operation switch
                {
                    >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3 => instruction.Operation - ILOpCode.Ldarg_0,
                    ILOpCode.Ldarg or ILOpCode.Ldarg_s => (int)instruction.Operand,
                    _ => -1,
                } - (IsStatic ? 0 : 1);
            }
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // The translator reads the same code, and refuses it by name.
            return new CilType?[tested.Length];
        }
        foreach (int number in others) tested[number] = null;
        return tested;
    }

    public bool IsStatic { get; }

    public bool ReturnsText => Signature.ReturnType.Is(PrimitiveTypeCode.String);

    /// <summary>The library and the function outside of .NET that a method stands for, or null.</summary>
    public (string Library, string Function)? Outside
        => (Definition.Attributes & MethodAttributes.PinvokeImpl) != 0 && Definition.GetImport() is { Module.IsNil: false } from ? (Assembly.Metadata.GetString(Assembly.Metadata.GetModuleReference(from.Module).Name), Assembly.Metadata.GetString(from.Name)) : null;

    /// <summary>The same, but null when its errors are kept for the caller. Such a call does more than the function.</summary>
    public (string Library, string Function)? Foreign => Outside is { } all && (Definition.GetImport().Attributes & MethodImportAttributes.SetLastError) == 0 ? all : null;

    public int Address => Definition.RelativeVirtualAddress;

    /// <summary>What a method has beside its signature, for whoever says from its code what a call of it does, without a model of the method.</summary>
    /// <exception cref="NotModeledException">It names a type that .NET may not load. Then a call fails, whatever the code does.</exception>
    public MethodBodyBlock BodyToFollow()
    {
        Assembly.Library.LoadedTypes.Require(this);
        return Assembly.BodyAt(Address);
    }

    /// <summary>
    /// The instructions of <see cref="BodyToFollow"/> that do something, for whoever knows what a method does when they are the ones that a compiler writes. There are none with a <c>try</c> block: the same instructions can
    /// say something else in it, and .NET does not run each of them there.
    /// </summary>
    /// <exception cref="NotModeledException">The method names a type that .NET may not load, or puts a value where one of another type belongs.</exception>
    public CilInstruction[] CodeToFollow()
    {
        MethodBodyBlock body = BodyToFollow();
        if (body.ExceptionRegions.Length > 0) return [];
        List<CilInstruction> code = CilCode.Read(body.GetILReader(), Display);
        if (OperandTypes.FindOther(this, LocalsOf(body), body, code) is var (_, construct)) throw new NotModeledException(construct, Display);
        return [.. code.Where(static i => i.Operation != ILOpCode.Nop)];
    }

    /// <summary>The types of the local variables.</summary>
    public CilType[] LocalsOf(MethodBodyBlock body)
        => body.LocalSignature.IsNil ? [] : [.. Assembly.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(Assembly.Types, Context)];

    public MethodImplAttributes Implementation => Definition.ImplAttributes;

    /// <summary>Whether .NET clears the locals of the method before it begins, and what it reserves on the stack.</summary>
    public bool ClearsLocals => Address != 0 && Assembly.BodyAt(Address).LocalVariablesInitialized;

    public bool IsIntrinsic => Assembly.HasAttribute(Definition.GetCustomAttributes(), "System.Runtime.CompilerServices.IntrinsicAttribute");

    public TypeDefinitionHandle DeclaringType => Definition.GetDeclaringType();

    /// <summary>The method as a person writes it, with the types of its parameters. Of the conversions of a type, several can differ only in what they give.</summary>
    public string Display => _about ?? $"{TypeName}.{(IsConstructor ? "new" : Name)}{TypeArgumentText}({string.Join(", ", Signature.ParameterTypes.Select(static p => p.Text))}){(Name is "op_Implicit" or "op_Explicit" or "op_CheckedExplicit" ? " to " + Signature.ReturnType.Text : "")}";

    /// <summary>A name that no other method has whose type has another name. A lambda has in it what the compiler calls it.</summary>
    public string NameInCode => $"{MemoryCode.TypeOf(this).Text}.{Name}{TypeArgumentText}({string.Join(", ", Signature.ParameterTypes.Select(static p => p.Text))})";

    private string TypeArgumentText => TypeArguments.Count == 0 ? "" : $"<{CilContext.TextOf(TypeArguments)}>";

    /// <summary>The names of the parameters, null where the assembly gives none.</summary>
    public string?[] ParameterNames()
    {
        var names = new string?[Signature.ParameterTypes.Length];
        foreach (ParameterHandle handle in Definition.GetParameters())
        {
            Parameter parameter = Assembly.Metadata.GetParameter(handle);
            // Number 0 is the result.
            if (parameter.SequenceNumber >= 1 && parameter.SequenceNumber <= names.Length && !parameter.Name.IsNil)
                names[parameter.SequenceNumber - 1] = Assembly.Metadata.GetString(parameter.Name);
        }
        return names;
    }

    /// <summary>A type that an instruction names, with what stands for the type parameters of the method around it.</summary>
    public static CilType TypeAt(CodeAssembly from, EntityHandle token, CilContext context) => token.Kind switch
    {
        HandleKind.TypeDefinition => from.Types.GetTypeFromDefinition(from.Metadata, (TypeDefinitionHandle)token, 0),
        HandleKind.TypeReference => from.Types.GetTypeFromReference(from.Metadata, (TypeReferenceHandle)token, 0),
        HandleKind.TypeSpecification => from.Metadata.GetTypeSpecification((TypeSpecificationHandle)token).DecodeSignature(from.Types, context),
        _ => throw new NotModeledException("a damaged token"),
    };

    /// <summary>The method a call names, wherever it is defined.</summary>
    /// <param name="from">The assembly with the call.</param>
    /// <param name="token">What the call names.</param>
    /// <param name="context">What stands for the type parameters of the method that calls.</param>
    public static CilMethod Resolve(CodeAssembly from, EntityHandle token, CilContext context)
    {
        if (token.Kind == HandleKind.MethodSpecification)
        {
            MethodSpecification generic = from.Metadata.GetMethodSpecification((MethodSpecificationHandle)token);
            CilMethod declared = Resolve(from, generic.Method, context);
            return new CilMethod(declared.Assembly, declared.Handle, declared.Context with { OfMethod = generic.DecodeSignature(from.Types, context) });
        }
        if (token.Kind == HandleKind.MethodDefinition) return new CilMethod(from, (MethodDefinitionHandle)token);
        if (token.Kind != HandleKind.MemberReference) throw new NotModeledException("an unknown kind of call");

        MemberReference reference = from.Metadata.GetMemberReference((MemberReferenceHandle)token);
        if (reference.Parent.Kind == HandleKind.MethodDefinition) throw new NotModeledException("a method with a variable number of arguments");
        string name = from.Metadata.GetString(reference.Name);
        // Both signatures have the type parameters as they are declared.
        MethodSignature<CilType> signature = reference.DecodeMethodSignature(from.Types, CilContext.None);
        CilType owner = CodeTypes.AsInSignature(TypeAt(from, reference.Parent, context));
        (CodeAssembly assembly, TypeDefinitionHandle type) = DefinitionOf(owner, from);
        CilMethod[] all = [.. OfType(assembly, type, name).Where(m => SameSignature(m.Signature, signature))];
        // A library can name a method by a class that has it only from one below. .NET looks there as well.
        for (int i = 0; all.Length == 0 && i < 100 && assembly.Metadata.GetTypeDefinition(type).BaseType is { IsNil: false, Kind: not HandleKind.TypeSpecification } below; i++)
        {
            (assembly, type) = assembly.Resolve(below);
            all = [.. OfType(assembly, type, name).Where(m => !m.IsConstructor && SameSignature(m.Signature, signature))];
            if (all.Length > 0) owner = CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, type, 0));
        }
        if (all.Length == 0) throw new NotModeledException($"the missing method {owner.Text}.{name}");
        // Their types have one name, and stand in different assemblies.
        if (all.Length > 1) throw new NotModeledException($"one of two methods {assembly.NameOf(type)}.{name} with types of the same names");
        CilMethod found = all[0];
        return owner.Arguments.IsEmpty ? found : new CilMethod(assembly, found.Handle, new CilContext(owner.Arguments, []));
    }

    /// <summary>Where a type is defined. The numbers and <c>bool</c> have a definition in .NET's own core.</summary>
    internal static (CodeAssembly Assembly, TypeDefinitionHandle Type) DefinitionOf(CilType type, CodeAssembly from)
    {
        if (type.Kind == CilTypeKind.Generic) type = type.Element!;
        if (type.Kind == CilTypeKind.Named) return type.Assembly!.Resolve(type.Handle);
        if (type.Kind != CilTypeKind.Primitive) throw new NotModeledException($"a method of {type.Text}");
        CodeAssembly core = from.Library.Load("System.Private.CoreLib");
        return core.TryFindType("System." + type.Primitive, out TypeDefinitionHandle found) ? (core, found) : throw new NotModeledException($"the type {type.Text}");
    }

    public static IEnumerable<CilMethod> OfType(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.Metadata.GetTypeDefinition(type).GetMethods().Select(assembly.Declared);

    /// <summary>Those that can be read, for a search. A method that is left out for a type that no model knows is one of which the search says nothing.</summary>
    public static IEnumerable<CilMethod> ReadableOf(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        foreach (MethodDefinitionHandle handle in assembly.Metadata.GetTypeDefinition(type).GetMethods())
        {
            CilMethod method;
            try
            {
                method = assembly.Declared(handle);
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                continue;
            }
            yield return method;
        }
    }

    /// <summary>Those with a name. The others are not read, and can have a type in them that no model knows.</summary>
    public static IEnumerable<CilMethod> OfType(CodeAssembly assembly, TypeDefinitionHandle type, string name)
        => assembly.Metadata.GetTypeDefinition(type).GetMethods().Where(m => assembly.Metadata.StringComparer.Equals(assembly.Metadata.GetMethodDefinition(m).Name, name)).Select(assembly.Declared);

    internal static bool SameSignature(MethodSignature<CilType> a, MethodSignature<CilType> b)
        => a.Header == b.Header && a.GenericParameterCount == b.GenericParameterCount && a.ReturnType.SameAs(b.ReturnType)
            && a.ParameterTypes.Length == b.ParameterTypes.Length
            && a.ParameterTypes.Zip(b.ParameterTypes).All(static p => p.First.SameAs(p.Second));

    public bool Equals(CilMethod? other) => other is not null && other.Assembly == Assembly && other.Handle == Handle
        && CodeLibrary.AreOne(Context.OfType, other.Context.OfType) && CodeLibrary.AreOne(TypeArguments, other.TypeArguments)
        && Equals(Arrivals, other.Arrivals) && Functions.SequenceEqual(other.Functions) && KnownTypes.SequenceEqual(other.KnownTypes) && Initializer == other.Initializer && (On is null ? other.On is null : other.On is not null && CodeLibrary.IsOne(On, other.On));

    public override bool Equals(object? obj) => Equals(obj as CilMethod);

    // A generic method can be there for thousands of types.
    public override int GetHashCode() => _hash ??= HashCode.Combine(Assembly, Handle, Initializer, Arrivals, KnownTypes.Count, On?.Text, CilContext.TextOf(Context.OfType), CilContext.TextOf(TypeArguments));

    private int? _hash;
}

/// <summary>How a method is given something.</summary>
internal enum ParameterWay
{
    Value,
    Ref,
    Out,

    /// <summary><c>in</c> or <c>ref readonly</c>: the place of somebody else, which the method does not write to.</summary>
    In,
}

/// <summary>Something that a call hands to a method.</summary>
/// <param name="Name">Its name, or null when the assembly has none.</param>
/// <param name="Type">The type of the value. For a reference to a place, that of the value in it.</param>
/// <param name="IsPlace">Whether the method is given the place of a value and not the value, as with <c>this</c>, <c>ref</c>, <c>out</c> and <c>in</c>, and with arrays and objects.</param>
/// <param name="IsOnlyWritten">Whether the method may not read what is there before: <c>out</c>, and <c>this</c> for a constructor.</param>
internal sealed record CodeParameter(string? Name, CilType Type, bool IsPlace, bool IsOnlyWritten)
{
    /// <summary>The word with which C# gives it to a method. The struct that a method is called on is given in its place, too, and C# has no word for that.</summary>
    public ParameterWay Way { get; init; }

    public bool IsThis { get; init; }

    /// <summary>Whether C# writes its type with a <c>?</c>, for a type whose variables have references.</summary>
    public bool MayBeNull { get; init; }

    /// <summary>Whether it is an <c>object</c> in the code, which the method tests for <see cref="Type"/>.</summary>
    public bool IsTested { get; init; }

    /// <summary>The delegate that a call hands over here. <see cref="Type"/> is then that of the object it runs its method on.</summary>
    public CodeFunction? Function { get; init; }

    /// <summary>The known runtime type that a call hands over for a <c>System.Type</c> parameter.</summary>
    public KnownType? KnownType { get; init; }
}

/// <summary>A delegate that a call hands over.</summary>
/// <param name="Parameter">For which parameter of the signature.</param>
/// <param name="Method">The method that it runs.</param>
/// <param name="Same">If the call hands over the object that it runs it on for another parameter, too: the number of that one, with <c>this</c> as the first.</param>
internal sealed record CodeFunction(int Parameter, CilMethod Method, int? Same);

/// <summary>A known <c>System.Type</c> that a call hands over.</summary>
/// <param name="Parameter">For which parameter of the signature.</param>
/// <param name="Type">The runtime type.</param>
internal sealed record CodeTypeArgument(int Parameter, KnownType Type);
