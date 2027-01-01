// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Security.Cryptography;
using System.Text;

namespace Diesis.Proving;

/// <summary>
/// Structs that nobody has written. A library often leaves a struct to whoever uses it, as with <c>For&lt;TAction&gt;() where TAction : struct, IAction</c>. Here such a struct has no field, and has the interfaces that <c>where</c> asks for and no
/// others. Its methods have no code, so a model says of each that nobody knows what it does. With that, it holds for each struct without a field that has these interfaces and no others, whatever its methods do.
/// </summary>
/// <remarks>
/// Each stands in an assembly of its own that is written here, so everything that reads types reads it as any other. <c>ToString</c>, <c>Equals</c>, <c>GetHashCode</c> and what an interface has code for itself are among the methods without code,
/// since a struct can have its own.
/// </remarks>
internal sealed class StandIns(CodeLibrary library) : IDisposable
{
    /// <summary>What the names of these structs begin with. What comes behind it is what the struct has: <c>SomeStruct.Shop.IAction</c> for <c>Shop.IAction</c>.</summary>
    public const string Space = "SomeStruct";

    /// <summary>Writes the code of a method, for whoever wants to run it, and gives its place.</summary>
    /// <param name="file">The file that is written.</param>
    /// <param name="signature">What the method takes and gives.</param>
    public delegate int Code(StandInFile file, MethodSignature<CilType> signature);

    private readonly Dictionary<string, string> _byKey = [];
    private readonly Dictionary<string, (StandInFile File, CodeAssembly Assembly)> _byName = [];

    /// <summary>The struct that has some interfaces.</summary>
    /// <param name="interfaces">The interfaces. Open types in them become type parameters of the struct.</param>
    /// <param name="self">The open type that stands for the struct itself in them, as in <c>IAdds&lt;TSelf&gt;</c>.</param>
    /// <exception cref="NotModeledException">One of them has a method that cannot be written here.</exception>
    public CilType With(IReadOnlyList<CilType> interfaces, CilType self)
    {
        CilType[] open = [.. AnyClass.ParametersOf(interfaces).Where(o => o.Text != self.Text)];
        // The same struct for all methods that ask for the same, whatever they call their type parameters.
        var own = new CilType(CilTypeKind.AnyClass, $"{AnyClass.Mark}?self");
        Dictionary<string, CilType> names = open.Select((o, i) => (o.Text, new CilType(CilTypeKind.AnyClass, $"{AnyClass.Mark}?{i}"))).Append((self.Text, own)).ToDictionary();
        CilType[] asked = [.. interfaces.Select(i => Put(i, names))];
        string[] texts = [.. asked.Select(a => library.NameOf(a) ?? throw CannotBeWritten(a.Text))];
        string key = string.Join(" and ", texts);
        if (!_byKey.TryGetValue(key, out string? name))
        {
            string wish = $"{Space}.{(asked.Length == 0 ? "Plain" : NameFor(texts, asked.Length == 1 && asked[0].Arguments.Select(static a => a.Text).SequenceEqual(names.Values.SkipLast(1).Select(static n => n.Text))))}", number = open.Length > 0 ? "`" + open.Length : "";
            name = wish + number;
            // Two names of types can differ only in letters that a name here does not have.
            for (int i = 2; _byName.ContainsKey(name); i++) name = $"{wish}_{i}{number}";
            var file = new StandInFile(library, name, new Guid(SHA256.HashData(Encoding.UTF8.GetBytes(key)).AsSpan(0, 16)), asked, own, open.Length);
            _byName.Add(name, (file, CodeAssembly.Written(library, file.Write(null))));
            _byKey.Add(key, name);
        }
        CodeAssembly assembly = _byName[name].Assembly;
        if (!assembly.TryFindType(name, out TypeDefinitionHandle handle)) throw new InvalidOperationException(name);
        CilType declared = assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, (byte)SignatureTypeKind.ValueType);
        return open.Length == 0 ? declared : assembly.Types.GetGenericInstantiation(declared, [.. open]);
    }

    /// <summary>The names of the assemblies with the structs that somebody has asked for so far.</summary>
    public IEnumerable<string> Names => _byName.Keys;

    /// <summary>The assembly of such a struct by its name, or null.</summary>
    public CodeAssembly? Named(string assembly) => _byName.TryGetValue(assembly, out (StandInFile, CodeAssembly Assembly) found) ? found.Assembly : null;

    /// <summary>The same assembly with code in its methods.</summary>
    public byte[]? FileOf(string assembly, Code code) => _byName.TryGetValue(assembly, out (StandInFile File, CodeAssembly) found) ? found.File.Write(code) : null;

    public static bool IsOne(CilType type) => type.Kind is CilTypeKind.Named or CilTypeKind.Generic && (type.Element ?? type).Assembly is { Path: "" } from && from.Name.StartsWith(Space + ".", StringComparison.Ordinal);

    /// <summary>Those of these structs that stand in some types.</summary>
    public static IEnumerable<CilType> In(IEnumerable<CilType> types) => types.SelectMany(static t => (IsOne(t) ? [t] : (IEnumerable<CilType>)[]).Concat(In(t.Kind == CilTypeKind.Generic ? t.Arguments : t.Element is { } element ? [element] : [])));

    internal static NotModeledException CannotBeWritten(string what) => new($"a struct with {what}, which nobody has written here,");

    /// <summary>A name that says which interfaces a struct has. It is made of nothing but these, so it is the same one whatever was asked for before.</summary>
    /// <param name="asked">The names of the interfaces.</param>
    /// <param name="isPlain">Whether it is one interface with nothing but the type parameters of the struct in it, in their order.</param>
    private static string NameFor(string[] asked, bool isPlain)
    {
        string first = CodeTypes.WithoutNumbers(asked[0].Split('<')[0]);
        string rest = isPlain ? "" : string.Join("_and_", asked.Select((a, i) => i > 0 ? a : a[first.Length..])).Replace(AnyClass.Mark + "?self", "itself", StringComparison.Ordinal).Replace(AnyClass.Mark + "?", "T", StringComparison.Ordinal)
            .Replace("<", "_of_", StringComparison.Ordinal).Replace("[]", "_array", StringComparison.Ordinal).Replace(", ", "_", StringComparison.Ordinal).Replace(">", "", StringComparison.Ordinal);
        return string.Concat(first.Select(static c => char.IsAsciiLetterOrDigit(c) || c is '_' or '.' ? c : '_').Concat(rest.Select(static c => char.IsAsciiLetterOrDigit(c) ? c : '_')));
    }

    /// <summary>A type with others in the place of the open ones in it.</summary>
    private static CilType Put(CilType type, Dictionary<string, CilType> names)
    {
        if (!AnyClass.IsIn(type)) return type;
        return type switch
        {
            { Kind: CilTypeKind.AnyClass } => names[type.Text],
            { Kind: CilTypeKind.Array, Element: { } element } => new CilType(CilTypeKind.Array, Put(element, names).Text + "[]") { Element = Put(element, names) },
            { Kind: CilTypeKind.Generic, Element: { } declared } => declared.Assembly!.Types.GetGenericInstantiation(declared, [.. type.Arguments.Select(a => Put(a, names))]),
            _ => throw CannotBeWritten(type.Text),
        };
    }

    public void Dispose()
    {
        foreach ((_, CodeAssembly assembly) in _byName.Values) assembly.Dispose();
        _byName.Clear();
        _byKey.Clear();
    }
}

/// <summary>The file with one such struct.</summary>
/// <param name="library">The code that it belongs to.</param>
/// <param name="name">The name of the struct and of its assembly.</param>
/// <param name="id">The number of the module.</param>
/// <param name="interfaces">What the struct has.</param>
/// <param name="self">The open type that stands for the struct itself in these.</param>
/// <param name="open">How many other open types there are.</param>
internal sealed class StandInFile(CodeLibrary library, string name, Guid id, CilType[] interfaces, CilType self, int open)
{
    private Dictionary<CodeAssembly, AssemblyReferenceHandle> _assemblies = [];
    private Dictionary<(CodeAssembly, TypeDefinitionHandle), TypeReferenceHandle> _types = [];
    private TypeDefinitionHandle _own;

    public MetadataBuilder Metadata { get; private set; } = new();

    /// <summary>The code of the methods.</summary>
    public MethodBodyStreamEncoder Bodies { get; private set; } = new(new BlobBuilder());

    /// <param name="code">Writes the code of each method. Without it none has any.</param>
    public byte[] Write(StandIns.Code? code)
    {
        (_assemblies, _types, Metadata) = ([], [], new MetadataBuilder());
        var bodies = new BlobBuilder();
        Bodies = new MethodBodyStreamEncoder(bodies);
        Metadata.AddModule(0, Metadata.GetOrAddString(name + ".dll"), Metadata.GetOrAddGuid(id), default, default);
        Metadata.AddAssembly(Metadata.GetOrAddString(name), new Version(1, 0, 0, 0), default, default, default, AssemblyHashAlgorithm.None);
        CodeAssembly core = library.Load("System.Private.CoreLib");
        FieldDefinitionHandle noField = MetadataTokens.FieldDefinitionHandle(1);
        MethodDefinitionHandle first = MetadataTokens.MethodDefinitionHandle(1);
        Metadata.AddTypeDefinition(default, default, Metadata.GetOrAddString("<Module>"), default, noField, first);
        _own = Metadata.AddTypeDefinition(TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout | TypeAttributes.BeforeFieldInit, Metadata.GetOrAddString(name[..name.LastIndexOf('.')]),
            Metadata.GetOrAddString(name[(name.LastIndexOf('.') + 1)..]), OfCore("System.ValueType"), noField, first);
        // As the C# compiler does for a struct without a field.
        Metadata.AddTypeLayout(_own, 0, 1);
        // The tables of a file are in order.
        var parameters = new List<(EntityHandle Of, int Count)> { (_own, open) };
        var listed = new List<EntityHandle>();
        foreach (string one in (string[])["Equals", "GetHashCode", "ToString"]) AddMethod(CilMethod.OfType(core, Found("System.Object")).Single(m => m.Name == one && m.IsVirtual), one, MethodAttributes.ReuseSlot);
        foreach (CilType above in interfaces.SelectMany(i => MemoryTranslator.AllAbove(i, core)).Select(static a => a.Type).Distinct(CodeLibrary.ByHome))
        {
            (CodeAssembly home, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(above, core);
            if (!CodeTypes.IsInterface(home, handle)) throw StandIns.CannotBeWritten(above.Text);
            EntityHandle spec = Spec(above);
            listed.Add(spec);
            foreach (CilMethod declared in CilMethod.OfType(home, handle).Where(static m => m.IsVirtual && !m.IsFinal && !m.IsPrivate))
            {
                var method = new CilMethod(home, declared.Handle, new CilContext(above.Arguments, []));
                // Under its own name, two interfaces with a method of one name have two here, as nobody says that they do the same.
                MethodDefinitionHandle body = AddMethod(method, $"{above.Text.Replace(AnyClass.Mark + "?", "T", StringComparison.Ordinal)}.{declared.Name}", MethodAttributes.NewSlot);
                Metadata.AddMethodImplementation(_own, body, Metadata.AddMemberReference(spec, Metadata.GetOrAddString(declared.Name), SignatureOf(declared)));
            }
        }
        foreach (EntityHandle one in listed.OrderBy(CodedIndex.TypeDefOrRefOrSpec)) Metadata.AddInterfaceImplementation(_own, one);
        foreach ((EntityHandle of, int count) in parameters.OrderBy(static p => CodedIndex.TypeOrMethodDef(p.Of)))
            for (int i = 0; i < count; i++) Metadata.AddGenericParameter(of, GenericParameterAttributes.None, Metadata.GetOrAddString($"T{i}"), i);

        var file = new BlobBuilder();
        new ManagedPEBuilder(PEHeaderBuilder.CreateLibraryHeader(), new MetadataRootBuilder(Metadata), bodies, deterministicIdProvider: _ => new BlobContentId(id, 1)).Serialize(file);
        return file.ToArray();

        MethodDefinitionHandle AddMethod(CilMethod method, string called, MethodAttributes slot)
        {
            MethodAttributes attributes = MethodAttributes.Public | MethodAttributes.HideBySig | (method.IsStatic ? MethodAttributes.Static : MethodAttributes.Virtual | MethodAttributes.Final | slot);
            MethodDefinitionHandle added = Metadata.AddMethodDefinition(attributes, MethodImplAttributes.IL, Metadata.GetOrAddString(called), SignatureOf(method), code?.Invoke(this, method.Signature) ?? -1, MetadataTokens.ParameterHandle(1));
            if (method.Signature.GenericParameterCount is > 0 and var count) parameters.Add((added, count));
            return added;
        }

        TypeDefinitionHandle Found(string type) => core.TryFindType(type, out TypeDefinitionHandle handle) ? handle : throw new NotModeledException($"the type {type}");

        TypeReferenceHandle OfCore(string type) => Reference(core, Found(type));
    }

    // ---- types and signatures -------------------------------------------------------------

    private TypeReferenceHandle Reference(CodeAssembly home, TypeDefinitionHandle type)
    {
        if (_types.TryGetValue((home, type), out TypeReferenceHandle known)) return known;
        // Whoever reads the reference finds the assembly by its name.
        if (library.Load(home.Name) != home) throw StandIns.CannotBeWritten($"a type of an older build of {home.Name}");
        TypeDefinition definition = home.Metadata.GetTypeDefinition(type);
        EntityHandle scope = definition.GetDeclaringType() is { IsNil: false } around ? Reference(home, around) : Assembly(home);
        return _types[(home, type)] = Metadata.AddTypeReference(scope, Metadata.GetOrAddString(home.Metadata.GetString(definition.Namespace)), Metadata.GetOrAddString(home.Metadata.GetString(definition.Name)));
    }

    private AssemblyReferenceHandle Assembly(CodeAssembly home)
    {
        if (!_assemblies.TryGetValue(home, out AssemblyReferenceHandle known)) _assemblies.Add(home, known = Metadata.AddAssemblyReference(Metadata.GetOrAddString(home.Name), new Version(0, 0, 0, 0), default, default, default, default));
        return known;
    }

    /// <summary>A type as an instruction or a table names it.</summary>
    public EntityHandle Spec(CilType type)
    {
        if (type is { Kind: CilTypeKind.Named, Assembly: { } from } && from.Resolve(type.Handle) is var (home, handle)) return Reference(home, handle);
        var blob = new BlobBuilder();
        Write(new BlobEncoder(blob).TypeSpecificationSignature(), type);
        return Metadata.AddTypeSpecification(Metadata.GetOrAddBlob(blob));
    }

    private BlobHandle SignatureOf(CilMethod method)
    {
        MethodSignature<CilType> signature = method.Signature;
        var blob = new BlobBuilder();
        new BlobEncoder(blob).MethodSignature(genericParameterCount: signature.GenericParameterCount, isInstanceMethod: !method.IsStatic).Parameters(signature.ParameterTypes.Length, result =>
        {
            CilType type = signature.ReturnType;
            if (type.Is(PrimitiveTypeCode.Void))
            {
                if (type.Modifier is { } mark) result.CustomModifiers().AddModifier(Spec(mark.Type), !mark.IsRequired);
                result.Void();
            }
            else Write(result.Type, result.CustomModifiers, type);
        }, all =>
        {
            foreach (CilType type in signature.ParameterTypes)
            {
                ParameterTypeEncoder parameter = all.AddParameter();
                Write(parameter.Type, parameter.CustomModifiers, type);
            }
        });
        return Metadata.GetOrAddBlob(blob);
    }

    private void Write(Func<bool, SignatureTypeEncoder> to, Func<CustomModifiersEncoder> marks, CilType type)
    {
        for (; type.Modifier is { } mark; type = type.IsPlace ? type with { Modifier = null } : type.Element!) marks().AddModifier(Spec(mark.Type), !mark.IsRequired);
        Write(to(type.IsPlace), type.IsPlace ? type.Element! : type);
    }

    public void Write(SignatureTypeEncoder to, CilType type)
    {
        switch (type)
        {
            case { Modifier: not null } or { IsPlace: true }: throw StandIns.CannotBeWritten(type.Text);
            case { Kind: CilTypeKind.Primitive, Primitive: not (PrimitiveTypeCode.Void or PrimitiveTypeCode.TypedReference) }:
                to.PrimitiveType(type.Primitive);
                break;
            case { Kind: CilTypeKind.Named, Assembly: { } from }:
                to.Type(Spec(type), CodeTypes.IsStruct(type));
                break;
            case { Kind: CilTypeKind.Array }:
                Write(to.SZArray(), type.Element!);
                break;
            case { Kind: CilTypeKind.Generic, Element: { } declared }:
                GenericTypeArgumentsEncoder arguments = to.GenericInstantiation(Spec(declared), type.Arguments.Length, CodeTypes.IsStruct(declared));
                foreach (CilType argument in type.Arguments) Write(arguments.AddArgument(), argument);
                break;
            case { Kind: CilTypeKind.AnyClass } when type.Text == self.Text && open == 0:
                to.Type(_own, isValueType: true);
                break;
            case { Kind: CilTypeKind.AnyClass } when type.Text == self.Text:
                GenericTypeArgumentsEncoder own = to.GenericInstantiation(_own, open, isValueType: true);
                for (int i = 0; i < open; i++) own.AddArgument().GenericTypeParameter(i);
                break;
            case { Kind: CilTypeKind.AnyClass }:
                to.GenericTypeParameter(NumberIn(type.Text, AnyClass.Mark + "?"));
                break;
            case { Kind: CilTypeKind.Other, Element: null } when type.Text.StartsWith("!!", StringComparison.Ordinal):
                to.GenericMethodTypeParameter(NumberIn(type.Text, "!!"));
                break;
            case { Kind: CilTypeKind.Other, Element: null } when type.Text.StartsWith('!'):
                to.GenericTypeParameter(NumberIn(type.Text, "!"));
                break;
            case { Kind: CilTypeKind.Other, Element: { } element } when type.Text == element.Text + "*":
                if (element.Is(PrimitiveTypeCode.Void)) to.VoidPointer();
                else Write(to.Pointer(), element);
                break;
            default: throw StandIns.CannotBeWritten(type.Text);
        }

        static int NumberIn(string text, string before) => int.Parse(text[before.Length..], System.Globalization.CultureInfo.InvariantCulture);
    }
}
