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

/// <summary>Something of the project that an old test uses.</summary>
/// <param name="Text">As a person writes it.</param>
/// <param name="Model">The name that a model of it has, or null when it can have none.</param>
/// <param name="Owner">The type it belongs to, with its assembly before a comma and a blank.</param>
internal sealed record CodeUse(string Text, string? Model, string Owner)
{
    /// <summary>
    /// For a field, for a type that is named as such, and for a method of the compiler that works with fields: which ones. A theorem speaks about them when it speaks about the structure of the type, and that has them. Null for
    /// a method that a person has written.
    /// </summary>
    public IReadOnlyList<FieldDefinitionHandle>? Fields { get; init; }

    /// <summary>With <see cref="Fields"/>: a text for the types that stand for the type parameters of the type. Null when nobody can tell which these are.</summary>
    public string? With { get; init; }

    /// <summary>With <see cref="Fields"/>: whether there can be no such theorem, since one of them is static or has no model.</summary>
    public bool HasNoStructure { get; init; }

    /// <summary>For a method, the token of its declaration.</summary>
    public int Token { get; init; }

    /// <summary>For a method of the compiler that works with no field: the tokens of those of its own type that it calls. So <c>==</c> of a record calls <c>Equals</c>.</summary>
    public IReadOnlyList<int> Through { get; init; } = [];

    /// <summary>The method, where the call says which one it is.</summary>
    public CilMethod? Method { get; init; }

    /// <summary>For a call that cannot be followed to a method: why.</summary>
    public string? Refusal { get; init; }

    /// <summary>For a method that ran: whether it is generic. Then a theorem for any type arguments counts, since .NET does not say what stood for the type parameters.</summary>
    public bool IsOpen { get; init; }

    /// <summary>A text that no other method, field or type has. Two libraries can each have a type with one name, and <c>F(Level)</c> and <c>Of&lt;Level&gt;</c> are written in one way for both.</summary>
    public string Key { get; init; } = $"{Text} of {Owner}";

    /// <summary>Whether this is what a model was made of. Two names in the code can be one in Lean, so the name of the model is not enough.</summary>
    public bool Is(CodeUse modeled) => Owner == modeled.Owner && (IsOpen ? Token == modeled.Token : Key == modeled.Key);

    /// <summary>
    /// For a method of the compiler: whether another use says what this one says. <c>==</c> of a record works with no field itself. It calls <c>Equals</c>, which does, or which a person has written. But when only <c>==</c> ran,
    /// since one object was compared with itself, nothing else says it.
    /// </summary>
    public bool IsSaidByOthers(IReadOnlyCollection<CodeUse> uses)
    {
        var seen = new HashSet<CodeUse>();
        return Through.Count > 0 && Leads(this);

        // In damaged code two of them can call each other. Then neither says it for the other.
        bool Leads(CodeUse from)
        {
            if (!seen.Add(from)) return false;
            CodeUse[] next = [.. uses.Where(u => u.Method is not null && u.Owner == from.Owner && from.Through.Contains(u.Token))];
            return next.Length == 0 ? from != this : next.Any(Leads);
        }
    }

    /// <summary>Whether a theorem that speaks about a structure speaks about these fields. It says nothing about a static one, or about one that the structure leaves out.</summary>
    public bool IsIn(ModelRecord structure)
    {
        if (Fields is null) return false;
        // An object has the fields and the methods of its base class, too.
        for (ModelRecord? at = structure; at is not null; at = Fields.Count > 0 || Method is not null ? at.Base : null)
        {
            if (at.Definition is var (assembly, type) && Owner == ReplacedTest.OwnerOf(assembly, type) && (With is null ? IsOpen : With == ReplacedTest.KeyOf(at.Arguments))
                && Fields.All(f => at.Fields.Any(m => m.Home == assembly && m.Handle == f))) return true;
        }
        return false;
    }
}

/// <summary>
/// Which methods of a project an old test calls itself, read from its compiled form. A theorem takes the place of the test only if it speaks
/// about these. Nothing is run.
/// </summary>
/// <remarks>
/// It follows the test through the methods, lambdas and local types of its own assembly. Where a call goes to a method that others may override, those of the
/// types that the test names are meant, and of those that the methods and fields it uses are declared with. A call that only .NET or a package makes, such as that of <c>Equals</c> while two lists are compared, cannot be seen here:
/// <see cref="WatchedTest"/> sees it.
/// </remarks>
internal sealed class ReplacedTest
{
    private readonly CodeAssembly _own;
    private readonly Func<string, bool> _isProject;
    private readonly HashSet<MethodDefinitionHandle> _claimed;
    private readonly HashSet<MethodDefinitionHandle> _methods = [];
    private readonly Stack<MethodDefinitionHandle> _open = new();
    private readonly HashSet<TypeDefinitionHandle> _ownTypes = [];
    private readonly HashSet<TypeDefinitionHandle> _made = [];
    private readonly HashSet<(CodeAssembly Assembly, TypeDefinitionHandle Type)> _types = [];
    private readonly HashSet<(string Name, int Parameters)> _calledByName = [];
    private readonly Dictionary<string, (string Name, int Parameters, string Owner, string? With)> _abstract = [];
    private readonly Dictionary<(CodeAssembly Assembly, TypeDefinitionHandle Type, string? With), NamedType> _named = [];
    private readonly Dictionary<string, CodeUse> _uses = [];
    private readonly HashSet<string> _madeByCompiler = [];

    private ReplacedTest(CodeAssembly own, Func<string, bool> isProject, IEnumerable<CilMethod> claimed)
    {
        _own = own;
        _isProject = isProject;
        _claimed = [.. claimed.Where(m => m.Assembly == own).Select(static m => m.Handle)];
    }

    /// <param name="own">The assembly of the test.</param>
    /// <param name="tests">Its methods where the test begins.</param>
    /// <param name="objects">The classes of the objects that they run on. Such a class may inherit the test, and its own constructor runs first.</param>
    /// <param name="isProject">Whether an assembly, by its simple name, is part of the project and neither .NET nor a package.</param>
    /// <param name="claimed">The methods a claim is about. Those that stand beside the test are used by it and not part of it.</param>
    public static IReadOnlyCollection<CodeUse> Read(CodeAssembly own, IEnumerable<MethodDefinitionHandle> tests, IEnumerable<TypeDefinitionHandle> objects, Func<string, bool> isProject, IEnumerable<CilMethod> claimed)
    {
        var read = new ReplacedTest(own, isProject, claimed);
        foreach (MethodDefinitionHandle test in tests) read.Reach(test);
        foreach (TypeDefinitionHandle type in objects) read.Make(type);
        while (read._open.TryPop(out MethodDefinitionHandle method)) read.Follow(method);
        read.FindOverriding();
        return read._uses.Values;
    }

    private MetadataReader Metadata => _own.Metadata;

    private void Reach(MethodDefinitionHandle method)
    {
        if (_claimed.Contains(method)) Use(new CilMethod(_own, method));
        else if (_methods.Add(method)) _open.Push(method);
    }

    private void Follow(MethodDefinitionHandle handle)
    {
        MethodDefinition method = Metadata.GetMethodDefinition(handle);
        Mention(method.GetDeclaringType());
        // Where there is an object, one of its constructors has run. That of a test class is called by the test framework.
        if ((method.Attributes & MethodAttributes.Static) == 0) ReachConstructors(method.GetDeclaringType());
        // A test framework can hand objects to a test.
        Mention(Whole(method.DecodeSignature(NamedTypes.Provider, null)), () => Whole(method.DecodeSignature(_own.Types, CilContext.None)));
        if (method.RelativeVirtualAddress == 0) return;
        MethodBodyBlock body = _own.BodyAt(method.RelativeVirtualAddress);
        // The state of an async method is only a local variable.
        if (!body.LocalSignature.IsNil && Metadata.GetStandaloneSignature(body.LocalSignature) is var locals) Mention(locals.DecodeLocalSignature(NamedTypes.Provider, null), () => locals.DecodeLocalSignature(_own.Types, CilContext.None));
        foreach (CilInstruction instruction in CilCode.Read(body.GetILReader(), Metadata.GetString(method.Name)))
        {
            if (!HasToken(instruction.Operation)) continue;
            EntityHandle token = CilStack.TokenOf(instruction);
            switch (token.Kind)
            {
                case HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification:
                    Mention(token);
                    if (instruction.Operation == ILOpCode.Ldtoken) UseType(token);
                    break;
                case HandleKind.MethodDefinition or HandleKind.MemberReference or HandleKind.MethodSpecification or HandleKind.FieldDefinition:
                    Member(token);
                    break;
                default:
                    break;
            }
        }
    }

    private static ImmutableArray<T> Whole<T>(MethodSignature<T> signature) => [signature.ReturnType, .. signature.ParameterTypes];

    private void ReachConstructors(TypeDefinitionHandle type)
    {
        foreach (MethodDefinitionHandle method in Metadata.GetTypeDefinition(type).GetMethods())
            if (Metadata.StringComparer.Equals(Metadata.GetMethodDefinition(method).Name, ".ctor")) Reach(method);
    }

    /// <summary>Notes a class of which a test framework makes an object, and the classes whose objects it hands to that: xUnit finds them in <c>IClassFixture&lt;T&gt;</c>.</summary>
    private void Make(TypeDefinitionHandle type)
    {
        if (!_made.Add(type)) return;
        Mention(type);
        ReachConstructors(type);
        for (EntityHandle at = type; at is { IsNil: false, Kind: HandleKind.TypeDefinition };)
        {
            TypeDefinition definition = Metadata.GetTypeDefinition((TypeDefinitionHandle)at);
            foreach (InterfaceImplementationHandle one in definition.GetInterfaceImplementations())
            {
                if (Metadata.GetInterfaceImplementation(one).Interface is not { Kind: HandleKind.TypeSpecification } face) continue;
                ImmutableArray<EntityHandle> named = Metadata.GetTypeSpecification((TypeSpecificationHandle)face).DecodeSignature(NamedTypes.Provider, null);
                if (!_own.NameOf(named[0]).EndsWith("Fixture`1", StringComparison.Ordinal)) continue;
                foreach (EntityHandle fixture in named.Skip(1))
                {
                    if (fixture.Kind == HandleKind.TypeDefinition) Make((TypeDefinitionHandle)fixture);
                    else if (IsOfProject(fixture) && _own.Resolve(fixture) is var (assembly, owner))
                        foreach (CilMethod method in CilMethod.OfType(assembly, owner).Where(static m => m.Name == ".ctor")) Use(method);
                }
            }
            at = definition.BaseType.IsNil ? default : GenericOf(_own, definition.BaseType);
        }
    }

    private static bool HasToken(ILOpCode operation) => operation is ILOpCode.Jmp or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldobj or ILOpCode.Castclass
        or ILOpCode.Isinst or ILOpCode.Unbox or ILOpCode.Unbox_any or ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld
        or ILOpCode.Stobj or ILOpCode.Box or ILOpCode.Newarr or ILOpCode.Ldelema or ILOpCode.Ldelem or ILOpCode.Stelem or ILOpCode.Ldtoken or ILOpCode.Ldftn or ILOpCode.Ldvirtftn
        or ILOpCode.Initobj or ILOpCode.Constrained;

    // ---- types ----------------------------------------------------------------------------------

    /// <param name="names">The types that a signature names, and those that stand for their type parameters.</param>
    /// <param name="types">The same signature with what belongs together.</param>
    private void Mention(ImmutableArray<ImmutableArray<EntityHandle>> names, Func<ImmutableArray<CilType>> types)
    {
        foreach (EntityHandle name in names.SelectMany(static t => t)) MentionByName(name);
        try
        {
            foreach (CilType type in types()) Note(type);
        }
        catch (NotModeledException)
        {
            // Nobody can tell which type arguments belong to which type.
            foreach (EntityHandle name in names.SelectMany(static t => t)) Note(_own, name, null);
        }
    }

    /// <summary>Notes the types in a signature of the test, each with what stands for its type parameters.</summary>
    private void Note(CilType type)
    {
        if (type.Text == CilTypeReader.FunctionPointer) throw new NotModeledException("a function pointer");
        if (type.Kind == CilTypeKind.Named) Note(_own, type.Handle, []);
        else if (type.Kind == CilTypeKind.Generic) Note(_own, type.Element!.Handle, type.Arguments);
        else if (type.Element is not null) Note(type.Element);
        foreach (CilType argument in type.Arguments) Note(argument);
    }

    /// <summary>A type of the test or the project as it is named somewhere, with the types above it.</summary>
    /// <param name="Owner">The name with which <see cref="CodeUse.Owner"/> is compared.</param>
    /// <param name="With">A text for the types that stand for its type parameters. Null when nobody can tell which these are.</param>
    /// <param name="Arguments">These types. Null when nobody can tell.</param>
    private sealed record NamedType(string Owner, string? With, IReadOnlyList<CilType>? Arguments)
    {
        /// <summary>The base class and the interfaces, and those above them. The type itself is the first one.</summary>
        public List<NamedType> Whole { get; } = [];
    }

    /// <param name="from">Where the name stands.</param>
    /// <param name="name">The name of the type, without type arguments.</param>
    /// <param name="arguments">What stands for the type parameters. Null when nobody can tell.</param>
    private NamedType? Note(CodeAssembly from, EntityHandle name, IReadOnlyList<CilType>? arguments)
    {
        if (name.IsNil || ((from != _own || name.Kind != HandleKind.TypeDefinition) && !_isProject(AssemblyOf(from, name)))) return null;
        (CodeAssembly assembly, TypeDefinitionHandle type) = from.Resolve(name);
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        // In code for every type the type parameters stand for themselves.
        string? with = arguments?.Count == definition.GetGenericParameters().Count && !arguments.Any(static a => a.Text.Contains('!')) ? KeyOf(arguments) : null;
        if (with is null) arguments = null;
        if (_named.TryGetValue((assembly, type, with), out NamedType? known)) return known;
        _named.Add((assembly, type, with), known = new NamedType(OwnerOf(assembly, type), with, arguments));
        known.Whole.Add(known);
        foreach (EntityHandle above in definition.GetInterfaceImplementations().Select(i => assembly.Metadata.GetInterfaceImplementation(i).Interface).Prepend(definition.BaseType))
            if (!above.IsNil && Note(assembly, GenericOf(assembly, above), ArgumentsOf(above)) is { } noted) known.Whole.AddRange(noted.Whole.Except(known.Whole));
        return known;

        IReadOnlyList<CilType>? ArgumentsOf(EntityHandle above)
        {
            try
            {
                return CilMethod.TypeAt(assembly, above, new CilContext(arguments ?? [], [])).Arguments;
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
    }

    /// <summary>
    /// Notes a type that the test names. Of a type beside the test everything counts that can run without a call that names it: what it overrides, and its static constructor.
    /// </summary>
    private void Mention(EntityHandle type)
    {
        if (type.Kind == HandleKind.TypeSpecification)
        {
            Mention([Metadata.GetTypeSpecification((TypeSpecificationHandle)type).DecodeSignature(NamedTypes.Provider, null)], () => [CilMethod.TypeAt(_own, type, CilContext.None)]);
        }
        else if (type.Kind is HandleKind.TypeDefinition or HandleKind.TypeReference)
        {
            MentionByName(type);
            Note(_own, type, []);
        }
    }

    /// <summary>The same without what stands for its type parameters, which a signature says elsewhere.</summary>
    private void MentionByName(EntityHandle type)
    {
        switch (type.Kind)
        {
            case HandleKind.TypeDefinition when _ownTypes.Add((TypeDefinitionHandle)type):
            {
                TypeDefinition definition = Metadata.GetTypeDefinition((TypeDefinitionHandle)type);
                foreach (MethodDefinitionHandle method in definition.GetMethods())
                {
                    MethodDefinition declared = Metadata.GetMethodDefinition(method);
                    if ((declared.Attributes & MethodAttributes.Virtual) != 0 || Metadata.StringComparer.Equals(declared.Name, ".cctor")) Reach(method);
                }
                foreach ((EntityHandle method, _) in FillersOf(_own, (TypeDefinitionHandle)type)) Member(method);
                if (!definition.BaseType.IsNil) Mention(definition.BaseType);
                foreach (InterfaceImplementationHandle filled in definition.GetInterfaceImplementations()) Mention(Metadata.GetInterfaceImplementation(filled).Interface);
                break;
            }
            case HandleKind.TypeReference when IsOfProject(type):
                MentionOfProject(_own.Resolve(type));
                break;
            default:
                break;
        }
    }

    /// <summary>Notes a type of the project. A base class can have what the type itself does not override, and an interface can have code for a method of another one that it asks for.</summary>
    private void MentionOfProject((CodeAssembly Assembly, TypeDefinitionHandle Type) found)
    {
        if (!_types.Add(found)) return;
        MetadataReader metadata = found.Assembly.Metadata;
        TypeDefinition definition = metadata.GetTypeDefinition(found.Type);
        foreach (EntityHandle above in definition.GetInterfaceImplementations().Select(i => metadata.GetInterfaceImplementation(i).Interface).Prepend(definition.BaseType))
            if (!above.IsNil && GenericOf(found.Assembly, above) is { IsNil: false } named && _isProject(AssemblyOf(found.Assembly, named))) MentionOfProject(found.Assembly.Resolve(named));
    }

    private bool IsOfProject(EntityHandle type) => _isProject(AssemblyOf(_own, type));

    private static string AssemblyOf(CodeAssembly from, EntityHandle type)
    {
        while (type.Kind == HandleKind.TypeReference)
        {
            EntityHandle scope = from.Metadata.GetTypeReference((TypeReferenceHandle)type).ResolutionScope;
            if (scope.Kind == HandleKind.AssemblyReference) return from.Metadata.GetString(from.Metadata.GetAssemblyReference((AssemblyReferenceHandle)scope).Name);
            type = scope;
        }
        return from.Name;
    }

    /// <summary>The declaration behind a type: for <c>List&lt;int&gt;</c> it is <c>List&lt;T&gt;</c>. None for an array and a type parameter.</summary>
    private static EntityHandle GenericOf(CodeAssembly from, EntityHandle type)
    {
        if (type.Kind != HandleKind.TypeSpecification) return type;
        TypeSpecification built = from.Metadata.GetTypeSpecification((TypeSpecificationHandle)type);
        return from.Metadata.GetBlobReader(built.Signature).ReadSignatureTypeCode() == SignatureTypeCode.GenericTypeInstance
            ? built.DecodeSignature(NamedTypes.Provider, null)[0] : default;
    }

    // ---- calls ----------------------------------------------------------------------------------

    private void Member(EntityHandle token)
    {
        switch (token.Kind)
        {
            case HandleKind.MethodDefinition:
                Reach((MethodDefinitionHandle)token);
                Mention(Metadata.GetMethodDefinition((MethodDefinitionHandle)token).GetDeclaringType());
                break;
            case HandleKind.FieldDefinition:
                Mention(Metadata.GetFieldDefinition((FieldDefinitionHandle)token).GetDeclaringType());
                break;
            case HandleKind.MethodSpecification:
                MethodSpecification generic = Metadata.GetMethodSpecification((MethodSpecificationHandle)token);
                Mention(generic.DecodeSignature(NamedTypes.Provider, null), () => generic.DecodeSignature(_own.Types, CilContext.None));
                Member(generic.Method, token);
                break;
            default:
                Member(token, token);
                break;
        }
    }

    /// <param name="token">A method or a reference to a member.</param>
    /// <param name="whole">With the types that a generic method is called with.</param>
    private void Member(EntityHandle token, EntityHandle whole)
    {
        if (token.Kind != HandleKind.MemberReference)
        {
            Member(token);
            return;
        }
        MemberReference reference = Metadata.GetMemberReference((MemberReferenceHandle)token);
        string name = Metadata.GetString(reference.Name);
        if (reference.Parent.Kind == HandleKind.MethodDefinition)
        {
            Reach((MethodDefinitionHandle)reference.Parent);
            return;
        }
        Mention(reference.Parent);
        EntityHandle type = GenericOf(_own, reference.Parent);
        if (type.IsNil) return;
        if (type.Kind == HandleKind.TypeDefinition)
        {
            foreach (MethodDefinitionHandle method in Metadata.GetTypeDefinition((TypeDefinitionHandle)type).GetMethods())
                if (Metadata.StringComparer.Equals(Metadata.GetMethodDefinition(method).Name, name)) Reach(method);
            return;
        }
        bool isMethod = reference.GetKind() == MemberReferenceKind.Method;
        int parameters = isMethod ? reference.DecodeMethodSignature(NamedTypes.Provider, null).ParameterTypes.Length : 0;
        if (!IsOfProject(type))
        {
            // It may run what a type of the project has in its place.
            if (isMethod) _calledByName.Add((name, parameters));
            return;
        }
        // `Shop.Newest().ToString()` calls a method of .NET, and no other place says what the object is.
        Mention([isMethod ? reference.DecodeMethodSignature(NamedTypes.Provider, null).ReturnType : reference.DecodeFieldSignature(NamedTypes.Provider, null)], () =>
        {
            var context = new CilContext(CodeTypes.ArgumentsAround(_own, token), whole.Kind == HandleKind.MethodSpecification ? Metadata.GetMethodSpecification((MethodSpecificationHandle)whole).DecodeSignature(_own.Types, CilContext.None) : []);
            return [isMethod ? reference.DecodeMethodSignature(_own.Types, context).ReturnType : reference.DecodeFieldSignature(_own.Types, context)];
        });
        (CodeAssembly assembly, TypeDefinitionHandle owner) = _own.Resolve(type);
        if (!isMethod)
        {
            FieldDefinitionHandle field = default;
            IReadOnlyList<CilType>? arguments = null;
            try
            {
                field = CodeTypes.FieldOf(_own, token).Field;
                arguments = CodeTypes.ArgumentsAround(_own, token);
            }
            catch (NotModeledException)
            {
                // Nobody can tell which one it is. So no theorem speaks about it.
            }
            Add(UseOf($"the field {assembly.NameOf(owner)}.{name}", assembly, owner, arguments, [field]));
            return;
        }
        CilMethod called;
        try
        {
            called = CilMethod.Resolve(_own, whole, CilContext.None);
        }
        catch (NotModeledException problem)
        {
            // There is no model of it, but it has a name.
            string text = $"{assembly.NameOf(owner)}.{(name == ".ctor" ? "new" : name)}";
            var use = new CodeUse(text, null, OwnerOf(assembly, owner)) { Refusal = problem.Construct };
            Add(use);
            _calledByName.Add((name, parameters));
            if (assembly.Metadata.GetTypeDefinition(owner).GetMethods().Select(assembly.Metadata.GetMethodDefinition)
                .Any(m => m.RelativeVirtualAddress == 0 && assembly.Metadata.StringComparer.Equals(m.Name, name))) _abstract[use.Key] = (name, parameters, use.Owner, null);
            return;
        }
        NoteCall(called);
    }

    /// <summary>For fields of a type. Without fields it is the type itself.</summary>
    /// <param name="text">What it is called in a message.</param>
    /// <param name="assembly">The library of the type.</param>
    /// <param name="type">The type.</param>
    /// <param name="arguments">What stands for its type parameters. Null, or too few, when nobody can tell.</param>
    /// <param name="fields">The fields.</param>
    private static CodeUse UseOf(string text, CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments, FieldDefinitionHandle[] fields)
    {
        // In code for every type the type parameters stand for themselves.
        string? with = arguments?.Count == assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Count && !arguments.Any(static a => a.Text.Contains('!')) ? KeyOf(arguments) : null;
        string owner = OwnerOf(assembly, type), key = $"{text} of {owner}";
        var use = new CodeUse(text, null, owner) { Fields = fields, With = with };
        return with is null ? use with { Key = $"{key} with any types" } : use with { HasNoStructure = fields.Length > 0 && !HasStructure(), Key = with.Length > 0 ? $"{key} with {with}" : key };

        bool HasStructure()
        {
            try
            {
                return use.IsIn(CodeTypes.RecordOf(assembly, type, arguments!));
            }
            catch (NotModeledException)
            {
                return false;
            }
        }
    }

    /// <summary>A text that stands for these types and for no others. Null when a library is missing, and nobody can tell which they are.</summary>
    public static string? KeyOf(IReadOnlyList<CilType> types)
    {
        try
        {
            return CilContext.KeyOf(types);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>
    /// For a method that the compiler has written for a declaration, such as that of a property without a body: the fields with which it works. What it does to them follows from the declaration, but only a theorem about them says
    /// what became of them. One that works with none, such as <c>ToString</c> of a record, still needs a theorem about the type. Null when it works with none and is a part of another method, or gives the type of a record: only the
    /// methods of the record ask for that.
    /// </summary>
    public static CodeUse? UseOfFields(CilMethod method)
    {
        if (method.Address == 0) return null;
        var fields = new List<FieldDefinitionHandle>();
        var through = new List<int>();
        foreach (CilInstruction instruction in CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display))
        {
            if (instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt && OwnMethodOf(method, CilStack.TokenOf(instruction)) is { } called) through.Add(called);
            if (instruction.Operation is not (ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld or ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld)) continue;
            FieldDefinitionHandle field = default;
            try
            {
                if (CodeTypes.OwnFieldOf(method.Assembly, CilStack.TokenOf(instruction)) is { } own && method.Assembly.Metadata.GetFieldDefinition(own).GetDeclaringType() == method.DeclaringType) field = own;
            }
            catch (NotModeledException)
            {
                // No theorem speaks about a field that nobody can name.
            }
            if (!fields.Contains(field)) fields.Add(field);
        }
        if (fields.Count == 0 && (method.StandsInAnother || method.Name == "get_EqualityContract")) return null;
        CodeUse use = UseOf(method), ofFields = UseOf(use.Text, method.Assembly, method.DeclaringType, method.Context.OfType, [.. fields]);
        return use with { Fields = ofFields.Fields, With = ofFields.With, HasNoStructure = ofFields.HasNoStructure, Through = fields.Count == 0 ? through : [] };
    }

    /// <summary>The token of a method, when it belongs to the same type as the one that calls it.</summary>
    private static int? OwnMethodOf(CilMethod method, EntityHandle token)
    {
        try
        {
            CilMethod called = CilMethod.Resolve(method.Assembly, token, method.Context);
            return called.Assembly == method.Assembly && called.DeclaringType == method.DeclaringType ? MetadataTokens.GetToken(called.Handle) : null;
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    public static CodeUse UseOf(CilMethod method)
    {
        string? model = null;
        try
        {
            model = LeanNames.Of(method);
        }
        catch (NotModeledException)
        {
            // A name that Lean cannot write.
        }
        int token = MetadataTokens.GetToken(method.Handle);
        string text = method.Display, owner = OwnerOf(method.Assembly, method.DeclaringType), with;
        try
        {
            with = $"{CilContext.KeyOf(method.Context.OfType)} and {CilContext.KeyOf(method.TypeArguments)}";
        }
        catch (NotModeledException)
        {
            // Nobody can tell which types these are. So it is like no other use.
            with = Guid.NewGuid().ToString();
        }
        return new CodeUse(text, model, owner) { Token = token, Method = method, Key = $"{text} of {owner}, {token:x8} with {with}" };
    }

    private CodeUse Use(CilMethod method)
    {
        CodeUse use = UseOf(method);
        // The methods of a property without a body, for example, follow from the declaration.
        if (!(method.IsMadeByCompiler && method.FollowsFromOtherCode))
        {
            Add(use);
        }
        else if (_madeByCompiler.Add(use.Key))
        {
            if (UseOfFields(method) is { } ofFields) Add(ofFields);
            LookThrough(method, use);
        }
        return use;
    }

    /// <summary>What the compiler writes itself, such as the methods of a property without a body, follows from the declaration. It can still call what a person has written: <c>==</c> of a record calls its <c>Equals</c>.</summary>
    private void LookThrough(CilMethod method, CodeUse use)
    {
        if (method.Address == 0) return;
        foreach (CilInstruction instruction in CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display))
        {
            if (instruction.Operation is not (ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Jmp) || !IsOfProject(method.Assembly, CilStack.TokenOf(instruction))) continue;
            CilMethod called;
            try
            {
                called = CilMethod.Resolve(method.Assembly, CilStack.TokenOf(instruction), method.Context);
            }
            catch (NotModeledException problem)
            {
                // It cannot be named, and a person may have written it. The test needs it, whatever a claim says of the method here and its type.
                Add(new CodeUse($"what {use.Text} calls", null, "") { Refusal = problem.Construct, Key = $"what {use.Key} calls" });
                continue;
            }
            NoteCall(called);
        }
    }

    private void NoteCall(CilMethod called)
    {
        (string, int) key = (called.Name, called.Signature.ParameterTypes.Length);
        if (called.IsOverridable) _calledByName.Add(key);
        if (called.Address == 0 && called.IsOverridable) _abstract[Use(called).Key] = (called.Name, called.Signature.ParameterTypes.Length, OwnerOf(called.Assembly, called.DeclaringType), WithOf(called));
        else Use(called);

        static string? WithOf(CilMethod method) => method.Context.OfType.Any(static a => a.Text.Contains('!')) ? null : KeyOf(method.Context.OfType);
    }

    /// <summary>Whether a method is one of the project, and neither one of .NET nor of a package.</summary>
    private bool IsOfProject(CodeAssembly from, EntityHandle method) => method.Kind switch
    {
        HandleKind.MethodDefinition => true,
        HandleKind.MethodSpecification => IsOfProject(from, from.Metadata.GetMethodSpecification((MethodSpecificationHandle)method).Method),
        _ => GenericOf(from, from.Metadata.GetMemberReference((MemberReferenceHandle)method).Parent) is { IsNil: false } parent && _isProject(AssemblyOf(from, parent)),
    };

    private void UseType(EntityHandle token)
    {
        EntityHandle type = GenericOf(_own, token);
        if (type.Kind != HandleKind.TypeReference || !IsOfProject(type)) return;
        (CodeAssembly assembly, TypeDefinitionHandle owner) = _own.Resolve(type);
        IReadOnlyList<CilType>? arguments = null;
        try
        {
            arguments = CilMethod.TypeAt(_own, token, CilContext.None).Arguments;
        }
        catch (NotModeledException)
        {
            // A type argument that no model has. Then nobody can tell which type it is.
        }
        Add(UseOf($"typeof({assembly.NameOf(owner)})", assembly, owner, arguments, []));
    }

    private void Add(CodeUse use) => _uses.TryAdd(use.Key, use);

    /// <summary>The name with which <see cref="CodeUse.Owner"/> is compared.</summary>
    public static string OwnerOf(CodeAssembly assembly, TypeDefinitionHandle type) => $"{assembly.Name}, {assembly.NameOf(type)}";

    public static string OwnerOf(Type type) => $"{type.Assembly.GetName().Name}, {LoadedCode.NameInCode(type)}";

    /// <summary>A call that names a method of a base type or an interface runs the one of the object. All that the named types have in its place count.</summary>
    private void FindOverriding()
    {
        var filled = new HashSet<(string Name, int Parameters, string Owner, string? With)>();
        foreach (TypeDefinitionHandle type in _ownTypes)
        {
            NamedType own = Note(_own, type, [])!;
            foreach (MethodDefinitionHandle method in Metadata.GetTypeDefinition(type).GetMethods())
                if ((Metadata.GetMethodDefinition(method).Attributes & MethodAttributes.Virtual) != 0) Fill(own, method, Metadata.GetString(Metadata.GetMethodDefinition(method).Name));
            foreach ((EntityHandle method, string name) in FillersOf(_own, type))
                if (method.Kind == HandleKind.MethodDefinition) Fill(own, (MethodDefinitionHandle)method, name);
        }
        // What is found can call more by name.
        for (int before = -1; before != _calledByName.Count;)
        {
            before = _calledByName.Count;
            foreach ((CodeAssembly assembly, TypeDefinitionHandle type) in _types)
            {
                NamedType[] each = [.. _named.Where(n => n.Key.Assembly == assembly && n.Key.Type == type).Select(static n => n.Value)];
                IEnumerable<(EntityHandle, string)> written = assembly.Metadata.GetTypeDefinition(type).GetMethods().Select(m => (Method: m, Definition: assembly.Metadata.GetMethodDefinition(m)))
                    .Where(static m => (m.Definition.Attributes & MethodAttributes.Virtual) != 0).Select(m => ((EntityHandle)m.Method, assembly.Metadata.GetString(m.Definition.Name)));
                foreach ((EntityHandle body, string name) in written.Concat(FillersOf(assembly, type).Where(f => IsOfProject(assembly, f.Body))))
                {
                    // A type that is named in a way in which nobody can follow it has one of every kind.
                    foreach (NamedType? named in each.Length > 0 ? each : (NamedType?[])[null])
                    {
                        var context = new CilContext(named?.Arguments ?? [], []);
                        CilMethod method = body.Kind == HandleKind.MethodDefinition ? new CilMethod(assembly, (MethodDefinitionHandle)body, context) : CilMethod.Resolve(assembly, body, context);
                        (string Name, int Parameters) key = (LastPart(name), method.Signature.ParameterTypes.Length);
                        if (method.Address == 0 || !_calledByName.Contains(key)) continue;
                        filled.Add((key.Name, key.Parameters, OwnerOf(assembly, type), named?.With));
                        Use(method);
                    }
                }
            }
        }
        // A method without a body stands for those that were just found, when they belong to a type below its own one.
        foreach ((string text, (string Name, int Parameters, string Owner, string? With) called) in _abstract)
            if (_named.Values.Any(n => n.Whole.Exists(w => w.Owner == called.Owner && (w.With is null || called.With is null || w.With == called.With)) && n.Whole.Exists(w => filled.Contains((called.Name, called.Parameters, w.Owner, w.With))))) _uses.Remove(text);

        void Fill(NamedType own, MethodDefinitionHandle method, string name)
        {
            if (Metadata.GetMethodDefinition(method) is { RelativeVirtualAddress: not 0 } declared) filled.Add((LastPart(name), declared.DecodeSignature(NamedTypes.Provider, null).ParameterTypes.Length, own.Owner, own.With));
        }
    }

    /// <summary>
    /// The methods that a type names for a place of an interface or of a base class, each with the name that the place has there. A static one is not virtual, and nothing else tells what it is there for.
    /// It can be one of a base class, and it can have another name than the place.
    /// </summary>
    private static IEnumerable<(EntityHandle Body, string Name)> FillersOf(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.Metadata.GetTypeDefinition(type).GetMethodImplementations().Select(assembly.Metadata.GetMethodImplementation).Select(i => (i.MethodBody, assembly.NameOfMethod(i.MethodDeclaration)));

    /// <summary>A method that fills a place of one interface only has the name of that interface before its own.</summary>
    private static string LastPart(string name) => name.LastIndexOf('.') is > 0 and int dot ? name[(dot + 1)..] : name;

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
