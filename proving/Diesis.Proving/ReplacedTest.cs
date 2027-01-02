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

    /// <summary>Whether nobody can read off the code what runs there: the test calls a delegate that it does not make, or a method by its name. Running the test shows it.</summary>
    public bool IsUnread { get; init; }

    /// <summary>Whether it only may be that the test needs it: nobody can read off the code of which class an object is, or what .NET asks of one that it is given. Running the test shows that, too.</summary>
    public bool IsPerhaps { get; init; }

    /// <summary>Whether it is an object that another test can have left in a field. Whoever runs the test alone does not see what it does with that one.</summary>
    public bool IsLeft { get; init; }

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
/// Which methods of a project an old test needs, read from its compiled form. A theorem takes the place of the test only if it speaks about these. Nothing is run.
/// </summary>
/// <remarks>
/// It follows the test through the methods, lambdas and local types of its own assembly, see <see cref="TestWalk"/>. What these hand to .NET or to a package counts with everything that can run there, see <see cref="KnownCode"/>. So
/// the list is whole only for a positive reason: whatever has none is in it by its own name, as a <see cref="CodeUse.IsUnread"/>, and no theorem takes the place of that.
/// </remarks>
internal sealed partial class ReplacedTest
{
    private readonly CodeAssembly _own;
    private readonly Func<string, bool> _isProject;
    private readonly HashSet<MethodDefinitionHandle> _claimed;
    private readonly HashSet<(CilMethod Method, bool IsGiven)> _methods = [];
    private readonly Stack<(CilMethod Method, bool IsGiven)> _open = new();
    private readonly HashSet<(TypeDefinitionHandle, string)> _ownTypes = [];
    private readonly HashSet<TypeDefinitionHandle> _ofFramework = [];
    private readonly HashSet<string> _begins = [];
    private readonly Dictionary<string, CodeUse> _uses = [];
    private readonly Dictionary<CilMethod, CodeUse> _used = [];
    private readonly HashSet<(CilMethod, bool)> _madeByCompiler = [];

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
    /// <param name="followed">Gets the methods of the assembly that have been followed.</param>
    /// <param name="runsAlone">Whether the test also runs, without the others. Then the answer also has what these can leave behind for it.</param>
    public static IReadOnlyCollection<CodeUse> Read(CodeAssembly own, IEnumerable<MethodDefinitionHandle> tests, IEnumerable<TypeDefinitionHandle> objects, Func<string, bool> isProject, IEnumerable<CilMethod> claimed,
        ICollection<MethodDefinitionHandle>? followed = null, bool runsAlone = false)
    {
        var read = new ReplacedTest(own, isProject, claimed);
        TypeDefinitionHandle[] classes = [.. objects];
        foreach (MethodDefinitionHandle test in tests) read.ReachTest(test, classes);
        foreach (TypeDefinitionHandle type in classes) read.Make(type);
        // What runs when the assembly is loaded.
        read.Mention(own.Metadata.TypeDefinitions.First(), [], true);
        if (read.Runs.AnswersAtRunTime is { } answers) read.Add(new CodeUse($"an object of {answers}, which says at run time what it is", null, "") { IsUnread = true });
        while (read._open.TryPop(out (CilMethod Method, bool IsGiven) next))
        {
            try
            {
                read.Follow(next.Method, next.IsGiven);
            }
            catch (NotModeledException problem)
            {
                read.Leave(next.Method, problem);
            }
        }
        if (followed is not null) foreach ((CilMethod method, _) in read._methods) followed.Add(method.Handle);
        if (runsAlone) read.AddWhatOthersLeave();
        return read._uses.Values;
    }

    /// <summary>The fields and the types of the project that methods of a test assembly name. They ran, whoever has called them, and so which methods they call is known already.</summary>
    /// <param name="own">The assembly of the test.</param>
    /// <param name="ran">The methods.</param>
    /// <param name="isProject">Whether an assembly, by its simple name, is part of the project and neither .NET nor a package.</param>
    public static IEnumerable<CodeUse> ReadRan(CodeAssembly own, IEnumerable<MethodDefinitionHandle> ran, Func<string, bool> isProject)
    {
        var read = new ReplacedTest(own, isProject, []);
        foreach (MethodDefinitionHandle method in ran) read.NoteNames(new CilMethod(own, method));
        return read._uses.Values.Where(static u => u is { Method: null, Refusal: null, IsUnread: false });
    }

    private MetadataReader Metadata => _own.Metadata;

    /// <summary>Begins with a test. Its class can inherit it from a generic one, and says then for which types.</summary>
    private void ReachTest(MethodDefinitionHandle test, TypeDefinitionHandle[] classes)
    {
        TypeDefinitionHandle home = Metadata.GetMethodDefinition(test).GetDeclaringType();
        _begins.Add(Metadata.GetString(Metadata.GetMethodDefinition(test).Name));
        IReadOnlyList<CilType>?[] given = [.. classes.SelectMany(c => TypesAbove.Of(_own, c, null)).Where(a => a.Assembly == _own && a.Type == home).Select(static a => a.Arguments)];
        foreach (IReadOnlyList<CilType>? arguments in given.Length == 0 ? [null] : given) Reach(new CilMethod(_own, test, ContextOf(arguments ?? [])), false);
    }

    /// <summary>Notes a method of the test that runs.</summary>
    /// <param name="method">The method.</param>
    /// <param name="isGiven">Whether the code of the test calls it, and has looked at what it hands over.</param>
    private void Reach(CilMethod method, bool isGiven)
    {
        // TUnit writes classes that name all tests of an assembly. It runs the one that is asked for.
        if (_own.NameOf(method.DeclaringType).EndsWith("__TUnitInfrastructure", StringComparison.Ordinal)) return;
        // A framework calls the test itself, or an override of it, and hands over what it wants.
        isGiven |= Runs.IsForTheTestOnly(method) && !_begins.Contains(method.Name);
        // A method can call itself for one more type each time, without an end.
        if (method.Context != CilContext.None && method.Context.OfType.Concat(method.TypeArguments).Any(static t => HeightOf(t) > Highest)) (method, isGiven) = (new CilMethod(_own, method.Handle), false);
        if (_claimed.Contains(method.Handle)) Use(method, false);
        else if (!_methods.Contains((method, false)) && _methods.Add((method, isGiven))) _open.Push((method, isGiven));
    }

    /// <summary>How many types can stand one in another for a type parameter before nobody asks any more which they are.</summary>
    private const int Highest = 4;

    public static int HeightOf(CilType type) => 1 + type.Arguments.Append(type.Kind == CilTypeKind.Generic ? null : type.Element).Max(static t => t is null ? 0 : HeightOf(t));

    private void Follow(CilMethod method, bool isGiven)
    {
        NoteNames(method);
        if (method.Address != 0) CallAll(Runs.WalkOf(method, isGiven), method, false);
        else if (_own.AccessorOf(method.Handle) is { } reached) CallBehind(method, reached.Kind, reached.Name);
        else if (!method.IsAbstract && !CodeTypes.IsDelegate(_own, method.DeclaringType)) AddUnread(method, "which has no code here");
    }

    /// <summary>Notes the types and the fields that a method of the test names.</summary>
    private void NoteNames(CilMethod method)
    {
        Mention(method.DeclaringType, method.Context.OfType, true);
        Mention([method.Signature.ReturnType, .. method.Signature.ParameterTypes]);
        if (method.Address == 0) return;
        MethodBodyBlock body = _own.BodyAt(method.Address);
        // The state of an async method is only a local variable.
        if (!body.LocalSignature.IsNil) Mention(Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(_own.Types, method.Context));
        foreach (ExceptionRegion region in body.ExceptionRegions)
            if (!region.CatchType.IsNil) Mention(region.CatchType, method.Context);
        foreach (CilInstruction instruction in CilCode.Read(body.GetILReader(), method.Display))
        {
            if (!HasToken(instruction.Operation)) continue;
            EntityHandle token = CilStack.TokenOf(instruction);
            switch (token.Kind)
            {
                case HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification:
                    Mention(token, method.Context);
                    if (instruction.Operation == ILOpCode.Ldtoken) UseType(token);
                    break;
                case HandleKind.FieldDefinition:
                    Mention(Metadata.GetFieldDefinition((FieldDefinitionHandle)token).GetDeclaringType(), [], true);
                    break;
                case HandleKind.MemberReference when Metadata.GetMemberReference((MemberReferenceHandle)token).GetKind() == MemberReferenceKind.Field:
                    UseField((MemberReferenceHandle)token, method.Context);
                    break;
                case HandleKind.MethodDefinition or HandleKind.MemberReference or HandleKind.MethodSpecification:
                    MentionIn(token, method.Context, instruction.Operation == ILOpCode.Newobj);
                    break;
                default:
                    break;
            }
        }
    }

    /// <summary>Notes a method of the test that cannot be followed, and the methods that its code names. What it does with objects stays open.</summary>
    private void Leave(CilMethod method, NotModeledException problem)
    {
        AddUnread(method, $"which cannot be followed, since it has {problem.Construct}");
        RunNamed(method);
    }

    private void RunNamed(CilMethod method)
    {
        if (method.Address == 0) return;
        foreach (CilInstruction instruction in CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display))
        {
            if (instruction.Operation is not (ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Jmp)) continue;
            try
            {
                Run(CilMethod.Resolve(method.Assembly, CilStack.TokenOf(instruction), method.Context), false);
            }
            catch (NotModeledException)
            {
                // Nobody can tell which one it is, and running shows it.
            }
        }
    }

    private static CilContext ContextOf(IReadOnlyList<CilType> arguments) => arguments.Count == 0 ? CilContext.None : new CilContext(arguments, []);

    /// <summary>Notes a class of which a test framework makes an object, and the classes whose objects it hands to that: xUnit finds them in <c>IClassFixture&lt;T&gt;</c>. What else a framework does, <see cref="AroundATest"/> says.</summary>
    private void Make(TypeDefinitionHandle type)
    {
        if (!_ofFramework.Add(type)) return;
        foreach (MethodDefinitionHandle constructor in Metadata.GetTypeDefinition(type).GetMethods().Where(m => Metadata.StringComparer.Equals(Metadata.GetMethodDefinition(m).Name, ".ctor"))) Reach(new CilMethod(_own, constructor), false);
        Mention(type, [], true);
        foreach ((CodeAssembly home, TypeDefinitionHandle one, IReadOnlyList<CilType>? arguments) in TypesAbove.Of(_own, type, null).Prepend((_own, type, [])))
        {
            if (!home.NameOf(one).EndsWith("Fixture`1", StringComparison.Ordinal)) continue;
            foreach (CilType fixture in arguments ?? [])
            {
                if (fixture.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) continue;
                (CodeAssembly assembly, TypeDefinitionHandle owner) = CilMethod.DefinitionOf(fixture, _own);
                if (assembly == _own) Make(owner);
                else if (_isProject(assembly.Name)) foreach (CilMethod method in CilMethod.OfType(assembly, owner).Where(static m => m.IsConstructor)) Use(method, false);
            }
        }
    }

    private static bool HasToken(ILOpCode operation) => operation is ILOpCode.Jmp or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldobj or ILOpCode.Castclass
        or ILOpCode.Isinst or ILOpCode.Unbox or ILOpCode.Unbox_any or ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld
        or ILOpCode.Stobj or ILOpCode.Box or ILOpCode.Newarr or ILOpCode.Ldelema or ILOpCode.Ldelem or ILOpCode.Stelem or ILOpCode.Ldtoken or ILOpCode.Ldftn or ILOpCode.Ldvirtftn
        or ILOpCode.Initobj or ILOpCode.Constrained;

    // ---- types ----------------------------------------------------------------------------------

    private void Mention(ImmutableArray<CilType> types)
    {
        foreach (CilType type in types) Mention(type);
    }

    private void Mention(EntityHandle type, CilContext context, bool isOfTest = false) => Mention(CilMethod.TypeAt(_own, type, context), isOfTest);

    /// <summary>Notes a type that the test names, and those that it is made of.</summary>
    private void Mention(CilType type, bool isOfTest = false)
    {
        if (type.Kind is CilTypeKind.Named or CilTypeKind.Generic && (type.Element ?? type) is { Handle: { Kind: HandleKind.TypeDefinition } handle } named && named.Assembly == _own) Mention((TypeDefinitionHandle)handle, type.Arguments, isOfTest);
        else if (type.Kind != CilTypeKind.Generic && type.Element is { } element) Mention(element);
        Mention(type.Arguments);
    }

    /// <summary>Notes a type beside the test. Of such a one everything counts that can run without a call that names it: what it overrides, and its static constructor.</summary>
    /// <param name="type">The type.</param>
    /// <param name="arguments">What stands for its type parameters.</param>
    /// <param name="isOfTest">Whether only the code of the type is named, and no object of it. When it is a base class of the test, its objects are those of the test.</param>
    private void Mention(TypeDefinitionHandle type, IReadOnlyList<CilType> arguments, bool isOfTest)
    {
        // In code for every type the type parameters stand for themselves.
        string? with = arguments.Count == 0 && _ownTypes.Contains((type, "")) ? "" : arguments.Count == Metadata.GetTypeDefinition(type).GetGenericParameters().Count && !arguments.Any(static a => a.Text.Contains('!') || HeightOf(a) > Highest) ? KeyOf(arguments) : null;
        if (!_ownTypes.Add((type, with ?? "any"))) return;
        CilContext context = with is null ? CilContext.None : ContextOf(arguments);
        TypeDefinition definition = Metadata.GetTypeDefinition(type);
        foreach (MethodDefinitionHandle method in definition.GetMethods())
        {
            MethodDefinition declared = Metadata.GetMethodDefinition(method);
            if ((declared.Attributes & MethodAttributes.Virtual) != 0 || Metadata.StringComparer.Equals(declared.Name, ".cctor")) Reach(new CilMethod(_own, method, context), false);
        }
        foreach ((EntityHandle method, _) in MethodsOfObjects.FillersOf(_own, type)) Run(CilMethod.Resolve(_own, method, context), true);
        if (!definition.BaseType.IsNil) Mention(definition.BaseType, context, isOfTest);
        foreach (InterfaceImplementationHandle filled in definition.GetInterfaceImplementations()) Mention(Metadata.GetInterfaceImplementation(filled).Interface, context);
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
        BlobReader signature = from.Metadata.GetBlobReader(from.Metadata.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
        if (signature.ReadSignatureTypeCode() != SignatureTypeCode.GenericTypeInstance) return default;
        // A class or a struct.
        signature.ReadByte();
        return signature.ReadTypeHandle();
    }

    // ---- calls ----------------------------------------------------------------------------------

    /// <summary>Notes the types that a call names.</summary>
    private void MentionIn(EntityHandle token, CilContext context, bool isNew)
    {
        if (token.Kind == HandleKind.MethodSpecification)
        {
            MethodSpecification generic = Metadata.GetMethodSpecification((MethodSpecificationHandle)token);
            Mention(generic.DecodeSignature(_own.Types, context));
            token = generic.Method;
        }
        EntityHandle around = token.Kind == HandleKind.MethodDefinition ? Metadata.GetMethodDefinition((MethodDefinitionHandle)token).GetDeclaringType() : Metadata.GetMemberReference((MemberReferenceHandle)token).Parent;
        if (around.Kind != HandleKind.MethodDefinition) Mention(around, context, !isNew);
    }

    private void UseField(MemberReferenceHandle token, CilContext context)
    {
        MemberReference reference = Metadata.GetMemberReference(token);
        Mention(reference.Parent, context);
        EntityHandle type = GenericOf(_own, reference.Parent);
        if (type.IsNil || type.Kind == HandleKind.TypeDefinition || !IsOfProject(type)) return;
        (CodeAssembly assembly, TypeDefinitionHandle owner) = _own.Resolve(type);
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
        AddField(assembly, owner, Metadata.GetString(reference.Name), arguments, field);
    }

    private void AddField(CodeAssembly assembly, TypeDefinitionHandle owner, string name, IReadOnlyList<CilType>? arguments, FieldDefinitionHandle field)
        => Add(UseOf($"the field {assembly.NameOf(owner)}.{name}", assembly, owner, arguments, [field]));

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

    /// <param name="method">A method that the test needs.</param>
    /// <param name="isPerhaps">Whether it only may be that it runs.</param>
    private void Use(CilMethod method, bool isPerhaps)
    {
        if (!_used.TryGetValue(method, out CodeUse? use)) _used.Add(method, use = UseOf(method));
        // The methods of a property without a body, for example, follow from the declaration.
        if (!(method.IsMadeByCompiler && method.FollowsFromOtherCode))
        {
            Add(use with { IsPerhaps = isPerhaps });
            return;
        }
        if (!_madeByCompiler.Add((method, isPerhaps))) return;
        if (UseOfFields(method) is { } ofFields) Add(ofFields with { IsPerhaps = isPerhaps });
        UseStart(method.Assembly, method.DeclaringType, isPerhaps);
        if (method.Address == 0) return;
        // It can still call what a person has written: `==` of a record calls its `Equals`.
        try
        {
            CallAll(Runs.WalkOf(method, false), method, isPerhaps);
        }
        catch (NotModeledException problem)
        {
            // The test needs what it calls, whatever a claim says of the method here and its type.
            RunNamed(method);
            Add(new CodeUse($"what {use.Text} calls", null, "") { Refusal = problem.Construct, Key = $"what {use.Key} calls" });
        }
    }

    /// <summary>Notes the static constructor of a type, where .NET runs it before the first method of the type. A theorem about the fields says nothing about it.</summary>
    private void UseStart(CodeAssembly assembly, TypeDefinitionHandle type, bool isPerhaps)
    {
        if ((assembly.Metadata.GetTypeDefinition(type).Attributes & TypeAttributes.BeforeFieldInit) == 0 && CilMethod.StaticConstructorOf(assembly, type) is { IsNil: false } constructor)
            Add(UseOf(new CilMethod(assembly, constructor)) with { IsPerhaps = isPerhaps });
    }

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

    private void Add(CodeUse use)
    {
        if (!_uses.TryGetValue(use.Key, out CodeUse? known) || (known.IsPerhaps && !use.IsPerhaps)) _uses[use.Key] = use;
    }

    /// <summary>The name with which <see cref="CodeUse.Owner"/> is compared.</summary>
    public static string OwnerOf(CodeAssembly assembly, TypeDefinitionHandle type) => $"{assembly.Name}, {assembly.NameOf(type)}";

    public static string OwnerOf(Type type) => $"{type.Assembly.GetName().Name}, {LoadedCode.NameInCode(type)}";
}
