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
/// It follows the test through the methods, lambdas and local types of its own assembly. Where a call goes to a method that others may override, those of the objects that there can be are meant. A call that only .NET or a
/// package makes, such as that of <c>Equals</c> while two lists are compared, cannot be seen here: <see cref="WatchedTest"/> sees it.
/// </remarks>
internal sealed partial class ReplacedTest
{
    private readonly CodeAssembly _own;
    private readonly Func<string, bool> _isProject;
    private readonly HashSet<MethodDefinitionHandle> _claimed;
    private readonly HashSet<MethodDefinitionHandle> _methods = [];
    private readonly Stack<MethodDefinitionHandle> _open = new();
    private readonly HashSet<TypeDefinitionHandle> _ownTypes = [];
    private readonly HashSet<TypeDefinitionHandle> _made = [];
    private readonly HashSet<(string Name, int Parameters)> _calledByName = [];
    private readonly Dictionary<string, (string Name, int Parameters, NamedType Of)> _abstract = [];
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
        foreach (MethodDefinitionHandle test in tests) read.ReachFromOutside(test);
        foreach (TypeDefinitionHandle type in objects) read.Make(type);
        // What is found can call more.
        do
        {
            while (read._open.TryPop(out MethodDefinitionHandle method)) read.Follow(method);
        }
        while (read.FindOverriding());
        read.TakeAwayWhatIsFilled();
        return read._uses.Values;
    }

    /// <summary>The fields and the types of the project that methods of a test assembly name. They ran, whoever has called them, and so which methods they call is known already.</summary>
    /// <param name="own">The assembly of the test.</param>
    /// <param name="ran">The methods.</param>
    /// <param name="isProject">Whether an assembly, by its simple name, is part of the project and neither .NET nor a package.</param>
    public static IEnumerable<CodeUse> ReadRan(CodeAssembly own, IEnumerable<MethodDefinitionHandle> ran, Func<string, bool> isProject)
    {
        var read = new ReplacedTest(own, isProject, []);
        foreach (MethodDefinitionHandle method in ran) read.Follow(method);
        return read._uses.Values.Where(static u => u is { Method: null, Refusal: null });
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
        ImmutableArray<ImmutableArray<EntityHandle>> names = Whole(method.DecodeSignature(NamedTypes.Provider, null));
        Mention(names, () => Whole(method.DecodeSignature(_own.Types, CilContext.None)));
        // A test framework can hand objects to a test, and the project to a method that it calls by way of its own base class or interface.
        if (_calledFromOutside.Contains(handle) || (method.Attributes & MethodAttributes.Virtual) != 0) Receive(_own, names, () => method.DecodeSignature(_own.Types, CilContext.None).ParameterTypes, true);
        if (method.RelativeVirtualAddress == 0) return;
        MethodBodyBlock body = _own.BodyAt(method.RelativeVirtualAddress);
        // The state of an async method is only a local variable.
        if (!body.LocalSignature.IsNil && Metadata.GetStandaloneSignature(body.LocalSignature) is var locals) Mention(locals.DecodeLocalSignature(NamedTypes.Provider, null), () => locals.DecodeLocalSignature(_own.Types, CilContext.None));
        foreach (ExceptionRegion region in body.ExceptionRegions)
        {
            if (region.CatchType.IsNil) continue;
            Mention(region.CatchType);
            ReceiveAt(region.CatchType);
        }
        foreach (CilInstruction instruction in CilCode.Read(body.GetILReader(), Metadata.GetString(method.Name)))
        {
            if (!HasToken(instruction.Operation)) continue;
            EntityHandle token = CilStack.TokenOf(instruction);
            switch (token.Kind)
            {
                case HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification:
                    Mention(token);
                    if (instruction.Operation == ILOpCode.Ldtoken) UseType(token);
                    if (instruction.Operation is ILOpCode.Castclass or ILOpCode.Isinst or ILOpCode.Unbox_any) ReceiveAt(token);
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
        foreach (MethodDefinitionHandle method in ConstructorsOf(type)) Reach(method);
    }

    private IEnumerable<MethodDefinitionHandle> ConstructorsOf(TypeDefinitionHandle type)
        => Metadata.GetTypeDefinition(type).GetMethods().Where(m => Metadata.StringComparer.Equals(Metadata.GetMethodDefinition(m).Name, ".ctor"));

    /// <summary>Notes a class of which a test framework makes an object, and the classes whose objects it hands to that: xUnit finds them in <c>IClassFixture&lt;T&gt;</c>.</summary>
    private void Make(TypeDefinitionHandle type)
    {
        if (!_made.Add(type)) return;
        Mention(type);
        foreach (MethodDefinitionHandle method in ConstructorsOf(type)) ReachFromOutside(method);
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
        if (type.Kind == CilTypeKind.Named) Note(type.Assembly!, type.Handle, []);
        else if (type.Kind == CilTypeKind.Generic) Note(type.Element!.Assembly!, type.Element.Handle, type.Arguments);
        else if (type.Element is not null) Note(type.Element);
        foreach (CilType argument in type.Arguments) Note(argument);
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
        if (type.Kind != HandleKind.TypeDefinition || !_ownTypes.Add((TypeDefinitionHandle)type)) return;
        TypeDefinition definition = Metadata.GetTypeDefinition((TypeDefinitionHandle)type);
        foreach (MethodDefinitionHandle method in definition.GetMethods())
        {
            MethodDefinition declared = Metadata.GetMethodDefinition(method);
            if ((declared.Attributes & MethodAttributes.Virtual) != 0 || Metadata.StringComparer.Equals(declared.Name, ".cctor")) Reach(method);
        }
        foreach ((EntityHandle method, _) in FillersOf(_own, (TypeDefinitionHandle)type)) Member(method);
        if (!definition.BaseType.IsNil) Mention(definition.BaseType);
        foreach (InterfaceImplementationHandle filled in definition.GetInterfaceImplementations()) Mention(Metadata.GetInterfaceImplementation(filled).Interface);
    }

    private bool IsOfProject(EntityHandle type) => _isProject(AssemblyOf(_own, type));

    /// <summary>The name of the assembly in which a type is looked for.</summary>
    public static string AssemblyOf(CodeAssembly from, EntityHandle type)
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
    public static EntityHandle GenericOf(CodeAssembly from, EntityHandle type)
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
                ReachByCall((MethodDefinitionHandle)token);
                Mention(Metadata.GetMethodDefinition((MethodDefinitionHandle)token).GetDeclaringType());
                break;
            case HandleKind.FieldDefinition:
                Mention(Metadata.GetFieldDefinition((FieldDefinitionHandle)token).GetDeclaringType());
                UseField((FieldDefinitionHandle)token, token);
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
        bool isMethod = reference.GetKind() == MemberReferenceKind.Method;
        if (type.Kind == HandleKind.TypeDefinition)
        {
            TypeDefinition own = Metadata.GetTypeDefinition((TypeDefinitionHandle)type);
            if (isMethod)
            {
                foreach (MethodDefinitionHandle method in own.GetMethods().Where(m => Metadata.StringComparer.Equals(Metadata.GetMethodDefinition(m).Name, name))) ReachByCall(method);
                return;
            }
            foreach (FieldDefinitionHandle field in own.GetFields().Where(f => Metadata.StringComparer.Equals(Metadata.GetFieldDefinition(f).Name, name))) UseField(field, token);
            return;
        }
        MethodSignature<ImmutableArray<EntityHandle>> names = isMethod ? reference.DecodeMethodSignature(NamedTypes.Provider, null) : default;
        int parameters = isMethod ? names.ParameterTypes.Length : 0;
        if (!IsOfProject(type))
        {
            if (!isMethod) return;
            // It may run what a type of the project has in its place.
            NoteName(name, parameters, hasCode: MayRunAnother(type, names.Header.IsInstance));
            if (whole.Kind == HandleKind.MethodSpecification) ReceiveChosen(reference, (MethodSpecificationHandle)whole);
            return;
        }
        (CodeAssembly assembly, TypeDefinitionHandle owner) = _own.Resolve(type);
        if (!isMethod)
        {
            Receive(_own, [reference.DecodeFieldSignature(NamedTypes.Provider, null)], () => [reference.DecodeFieldSignature(_own.Types, new CilContext(CodeTypes.ArgumentsAround(_own, token), []))], false);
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
            MethodDefinition[] all = [.. assembly.Metadata.GetTypeDefinition(owner).GetMethods().Select(assembly.Metadata.GetMethodDefinition).Where(m => assembly.Metadata.StringComparer.Equals(m.Name, name))];
            NoteName(name, parameters, hasCode: !all.All(static m => m.RelativeVirtualAddress == 0));
            if (all.Any(static m => m.RelativeVirtualAddress == 0) && Note(assembly, owner, null, isNamed: false) is { } of) _abstract[use.Key] = (name, parameters, of);
            ReceiveByName(_own, Whole(names), false);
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
        ReceiveFrom(method);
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
        CodeUse use = Use(called);
        if (!called.IsOverridable) return;
        NoteName(called.Name, called.Signature.ParameterTypes.Length, hasCode: called.Address != 0);
        if (called.Address == 0 && Note(called.Assembly, called.DeclaringType, called.Context.OfType, isNamed: false) is { } of) _abstract[use.Key] = (called.Name, called.Signature.ParameterTypes.Length, of);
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

    /// <summary>
    /// The methods that a type names for a place of an interface or of a base class, each with the name that the place has there. A static one is not virtual, and nothing else tells what it is there for.
    /// It can be one of a base class, and it can have another name than the place.
    /// </summary>
    private static IEnumerable<(EntityHandle Body, string Name)> FillersOf(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.Metadata.GetTypeDefinition(type).GetMethodImplementations().Select(assembly.Metadata.GetMethodImplementation).Select(i => (i.MethodBody, assembly.NameOfMethod(i.MethodDeclaration)));

    /// <summary>A method that fills a place of one interface only has the name of that interface before its own.</summary>
    private static string LastPart(string name) => name.LastIndexOf('.') is > 0 and int dot ? name[(dot + 1)..] : name;

    /// <summary>Finds the types that a signature names, the outermost first.</summary>
    public sealed class NamedTypes : ISignatureTypeProvider<ImmutableArray<EntityHandle>, object?>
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
