// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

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
    private readonly HashSet<string> _methods = [];

    /// <summary>Those of them that are followed without a word about what they are called with. It is asked most of the time.</summary>
    private readonly HashSet<MethodDefinitionHandle> _followed = [];
    private readonly HashSet<MethodDefinitionHandle> _reached = [];
    private readonly Stack<(CilMethod Method, IReadOnlyList<Births>? Given)> _open = new();
    private readonly HashSet<(TypeDefinitionHandle, string)> _ownTypes = [];

    /// <summary>The objects that a test framework makes, by each of the own types that they have. Of one that a class inherits, they are not all that there can be.</summary>
    private readonly Dictionary<TypeDefinitionHandle, Births> _ofFramework = [];
    private readonly Dictionary<string, CodeUse> _uses = [];
    private readonly Dictionary<CilMethod, CodeUse> _used = [];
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
        TypeDefinitionHandle[] classes = [.. objects];
        MethodDefinitionHandle[] all = [.. tests];
        foreach (MethodDefinitionHandle test in all) read.ReachTest(test, classes, all.Length);
        foreach (TypeDefinitionHandle type in classes) read.Make(type);
        foreach ((TypeDefinitionHandle type, Births made) in read._ofFramework)
        {
            read.Mention(type, [], true);
            if (made.Contains(read.ObjectOf(type))) read.ReachConstructors(type, [], made);
        }
        // What is found can call more.
        do
        {
            while (read._open.TryPop(out (CilMethod Method, IReadOnlyList<Births>? Given) next)) read.Follow(next.Method, next.Given);
        }
        while (read.FindMade());
        return read._uses.Values;
    }

    private MetadataReader Metadata => _own.Metadata;

    /// <summary>Notes a method of the test that runs.</summary>
    /// <param name="method">The method.</param>
    /// <param name="given">What it is called with, <c>this</c> first. Null when nobody knows the caller.</param>
    private void Reach(CilMethod method, IReadOnlyList<Births>? given)
    {
        // A method can call itself for one more type each time, without an end.
        if ((method.Context != CilContext.None && method.Context.OfType.Concat(method.TypeArguments).Any(static t => HeightOf(t) > Highest)) || !Runs.ObjectsIn(_own).IsReadWith(method, given)) (method, given) = (new CilMethod(_own, method.Handle), null);
        if (_claimed.Contains(method.Handle)) Use(method, given);
        else if (given is null && method.Context == CilContext.None && !_reached.Add(method.Handle)) return;
        else if (_methods.Add(ObjectsInCode.KeyOf(method, given))) _open.Push((method, given));
    }

    private void Reach(MethodDefinitionHandle method) => Reach(new CilMethod(_own, method), null);

    /// <summary>How many types can stand one in another for a type parameter before nobody asks any more which they are.</summary>
    private const int Highest = 4;

    private static int HeightOf(CilType type) => 1 + type.Arguments.Append(type.Kind == CilTypeKind.Generic ? null : type.Element).Max(static t => t is null ? 0 : HeightOf(t));

    private void Follow(CilMethod method, IReadOnlyList<Births>? given)
    {
        _followed.Add(method.Handle);
        Mention(method.DeclaringType, method.Context.OfType, true);
        // Where there is an object, one of its constructors has run. That of a test class is called by the test framework.
        if (!method.IsStatic) ReachConstructors(method.DeclaringType, method.Context.OfType, given?[0]);
        Mention([method.Signature.ReturnType, .. method.Signature.ParameterTypes]);
        if (method.Address == 0)
        {
            if (_own.AccessorOf(method.Handle) is { } reached) CallBehind(method, reached.Kind, reached.Name);
            return;
        }
        MethodBodyBlock body = _own.BodyAt(method.Address);
        // The state of an async method is only a local variable.
        if (!body.LocalSignature.IsNil) Mention(Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(_own.Types, method.Context));
        foreach (ExceptionRegion region in body.ExceptionRegions)
            if (!region.CatchType.IsNil) Mention(region.CatchType, method.Context);
        MethodObjects objects = Runs.ObjectsIn(_own).In(method, given);
        NoteMade(objects.Made);
        List<CilInstruction> code = CilCode.Read(body.GetILReader(), method.Display);
        for (int i = 0; i < code.Count; i++)
        {
            if (!HasToken(code[i].Operation)) continue;
            EntityHandle token = CilStack.TokenOf(code[i]);
            switch (token.Kind)
            {
                case HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification:
                    Mention(token, method.Context);
                    if (code[i].Operation == ILOpCode.Ldtoken) UseType(token);
                    break;
                case HandleKind.FieldDefinition:
                    Mention(Metadata.GetFieldDefinition((FieldDefinitionHandle)token).GetDeclaringType(), [], true);
                    break;
                case HandleKind.MemberReference when Metadata.GetMemberReference((MemberReferenceHandle)token).GetKind() == MemberReferenceKind.Field:
                    UseField((MemberReferenceHandle)token, method.Context);
                    break;
                case HandleKind.MethodDefinition or HandleKind.MemberReference or HandleKind.MethodSpecification:
                    CallIn(method, code, i, objects);
                    break;
                default:
                    break;
            }
        }
    }

    private void ReachConstructors(TypeDefinitionHandle type, IReadOnlyList<CilType> arguments, Births? objects)
    {
        foreach (MethodDefinitionHandle method in Metadata.GetTypeDefinition(type).GetMethods().Where(m => Metadata.StringComparer.Equals(Metadata.GetMethodDefinition(m).Name, ".ctor")))
        {
            var constructor = new CilMethod(_own, method, ContextOf(arguments));
            if (Runs.ObjectsIn(_own).GivenByAll(method) is { } given) Reach(constructor, [objects ?? given[0], .. given.Skip(1)]);
            else ReachOn(objects, constructor);
        }
    }

    /// <summary>Notes a method that is called with anything. Null when nobody knows the object.</summary>
    private void ReachOn(Births? objects, CilMethod method)
        => Reach(method, objects is null || method.IsStatic ? null : [objects, .. method.Signature.ParameterTypes.Select(static _ => Birth.Unknown)]);

    private static CilContext ContextOf(IReadOnlyList<CilType> arguments) => arguments.Count == 0 ? CilContext.None : new CilContext(arguments, []);

    /// <summary>Notes a class of which a test framework makes an object, and the classes whose objects it hands to that: xUnit finds them in <c>IClassFixture&lt;T&gt;</c>.</summary>
    private void Make(TypeDefinitionHandle type)
    {
        Birth made = ObjectOf(type);
        if (_ofFramework.GetValueOrDefault(type)?.Contains(made) == true) return;
        for (EntityHandle at = type; at is { IsNil: false, Kind: HandleKind.TypeDefinition };)
        {
            _ofFramework[(TypeDefinitionHandle)at] = (_ofFramework.GetValueOrDefault((TypeDefinitionHandle)at) ?? []).Add(made);
            TypeDefinition definition = Metadata.GetTypeDefinition((TypeDefinitionHandle)at);
            foreach (InterfaceImplementationHandle one in definition.GetInterfaceImplementations())
            {
                CilType named = CilMethod.TypeAt(_own, Metadata.GetInterfaceImplementation(one).Interface, CilContext.None);
                if (named.Element?.Text.EndsWith("Fixture`1", StringComparison.Ordinal) != true) continue;
                foreach (EntityHandle fixture in named.Arguments.Select(static a => (a.Element ?? a).Handle))
                {
                    if (fixture.Kind == HandleKind.TypeDefinition) Make((TypeDefinitionHandle)fixture);
                    else if (IsOfProject(fixture) && _own.Resolve(fixture) is var (assembly, owner))
                        foreach (CilMethod method in CilMethod.OfType(assembly, owner).Where(static m => m.Name == ".ctor")) Use(method, null);
                }
            }
            at = definition.BaseType.IsNil ? default : GenericOf(_own, definition.BaseType);
        }
    }

    /// <summary>The object of a class of which a test framework makes one.</summary>
    private Birth ObjectOf(TypeDefinitionHandle type)
    {
        CilType named = _own.Types.GetTypeFromDefinition(Metadata, type, 0);
        TypeDefinition definition = Metadata.GetTypeDefinition(type);
        return (definition.Attributes & TypeAttributes.Abstract) != 0 || definition.GetGenericParameters().Count > 0 ? Birth.Elsewhere(named) : Birth.Made(named);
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
        Births? objects = isOfTest ? _ofFramework.GetValueOrDefault(type) : null;
        if (_ownTypes.Contains((type, with ?? "any")) || !_ownTypes.Add((type, (with ?? "any") + (objects is null ? "" : " of the test")))) return;
        CilContext context = with is null ? CilContext.None : ContextOf(arguments);
        TypeDefinition definition = Metadata.GetTypeDefinition(type);
        foreach (MethodDefinitionHandle method in definition.GetMethods())
        {
            MethodDefinition declared = Metadata.GetMethodDefinition(method);
            if ((declared.Attributes & MethodAttributes.Virtual) != 0 || Metadata.StringComparer.Equals(declared.Name, ".cctor")) ReachOn(objects, new CilMethod(_own, method, context));
        }
        foreach ((EntityHandle method, _) in MethodsOfObjects.FillersOf(_own, type))
        {
            if (method.Kind == HandleKind.MethodDefinition) ReachOn(objects, new CilMethod(_own, (MethodDefinitionHandle)method, context));
            else Call(method, context, null);
        }
        if (!definition.BaseType.IsNil) Mention(definition.BaseType, context, isOfTest);
        foreach (InterfaceImplementationHandle filled in definition.GetInterfaceImplementations()) Mention(Metadata.GetInterfaceImplementation(filled).Interface, context);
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

    /// <summary>Notes what an instruction calls, or of what it makes a delegate.</summary>
    private void CallIn(CilMethod caller, List<CilInstruction> code, int at, MethodObjects objects)
    {
        CilType? constrained = CilStack.TypeBefore(code, at) is { } type ? CilMethod.TypeAt(caller.Assembly, CilStack.TokenOf(type), caller.Context) : null;
        // An expression tree names a method with `ldtoken`, and calls it of an object.
        bool isOfObject = constrained is not null || code[at].Operation is ILOpCode.Callvirt or ILOpCode.Ldvirtftn or ILOpCode.Ldtoken;
        Births[]? given = objects.Calls.GetValueOrDefault(code[at].Offset);
        // What a delegate is called with is up to others.
        bool isCalled = code[at].Operation is not (ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Ldtoken);
        Call(CilStack.TokenOf(code[at]), caller.Context, isCalled ? given : null, !isOfObject ? null : constrained is not null ? [Birth.Elsewhere(constrained)] : given?[0] ?? Birth.Unknown, code[at].Operation == ILOpCode.Newobj);
    }

    /// <param name="token">How the code of the test names a method.</param>
    /// <param name="context">What stands for the type parameters there.</param>
    /// <param name="given">What the method is called with. Null when nobody knows.</param>
    /// <param name="objects">The objects whose method runs. Null when it is the one that the token names.</param>
    /// <param name="isNew">Whether the call makes an object.</param>
    private void Call(EntityHandle token, CilContext context, IReadOnlyList<Births>? given, Births? objects = null, bool isNew = false)
    {
        EntityHandle declared = token;
        if (token.Kind == HandleKind.MethodSpecification)
        {
            MethodSpecification generic = Metadata.GetMethodSpecification((MethodSpecificationHandle)token);
            Mention(generic.DecodeSignature(_own.Types, context));
            declared = generic.Method;
        }
        EntityHandle around = declared.Kind == HandleKind.MethodDefinition ? Metadata.GetMethodDefinition((MethodDefinitionHandle)declared).GetDeclaringType() : Metadata.GetMemberReference((MemberReferenceHandle)declared).Parent;
        if (around.Kind == HandleKind.MethodDefinition)
        {
            // A call with more arguments than the method has parameters.
            Reach((MethodDefinitionHandle)around);
            return;
        }
        Mention(around, context, !isNew);
        EntityHandle type = GenericOf(_own, around);
        // What an array has for its elements is in .NET.
        if (type.IsNil) return;
        CilMethod called, named;
        try
        {
            called = named = Runs.ObjectsIn(_own).Called(token, context);
            // A theorem is about the type arguments that the code of the test names.
            if (called.Assembly != _own && context != CilContext.None) named = Runs.ObjectsIn(_own).Called(token, CilContext.None);
        }
        catch (NotModeledException problem)
        {
            CallByName(declared, type, problem);
            return;
        }
        if (objects is null || !called.IsOverridable) Run(named, given, _own);
        else CallOn(called, named, objects, given, _own);
        if (called is { Name: "CreateInstance", TypeArguments: [{ } made] } && called.Assembly.IsPartOfDotnet) CallNew(made);
        if (CanRunAnything(called)) Add(new CodeUse($"{called.Display}, which can run any method of the project", null, OwnerOf(called.Assembly, called.DeclaringType)) { IsUnread = true });
        // A run does not show it.
        if (CanReadAnything(called)) Add(new CodeUse($"{called.Display}, which can find any field of the project", null, OwnerOf(called.Assembly, called.DeclaringType)));
        CallDelegates(called, given);
        GiveToOthers(called, given);
    }

    /// <summary>A call of a method that nobody can tell from others with its name.</summary>
    private void CallByName(EntityHandle token, EntityHandle type, NotModeledException problem)
    {
        string name = _own.NameOfMethod(token);
        if (type.Kind == HandleKind.TypeDefinition)
        {
            foreach (MethodDefinitionHandle method in Metadata.GetTypeDefinition((TypeDefinitionHandle)type).GetMethods().Where(m => Metadata.StringComparer.Equals(Metadata.GetMethodDefinition(m).Name, name))) Reach(method);
        }
        else if (IsOfProject(type))
        {
            // There is no model of it, but it has a name.
            (CodeAssembly assembly, TypeDefinitionHandle owner) = _own.Resolve(type);
            Add(new CodeUse($"{assembly.NameOf(owner)}.{(name == ".ctor" ? "new" : name)}", null, OwnerOf(assembly, owner)) { Refusal = problem.Construct });
        }
        else
        {
            // It may run what a type of the project has in its place, or has with the same name.
            foreach (CilMethod method in Runs.Named(name)) Run(method, null, _own);
        }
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
    /// <param name="given">What it is called with. Null when nobody knows.</param>
    private void Use(CilMethod method, IReadOnlyList<Births>? given)
    {
        if (!_used.TryGetValue(method, out CodeUse? use)) _used.Add(method, use = UseOf(method));
        // The methods of a property without a body, for example, follow from the declaration.
        if (!(method.IsMadeByCompiler && method.FollowsFromOtherCode))
        {
            Add(use);
        }
        else if (_madeByCompiler.Add($"{use.Key} {ObjectsInCode.KeyOf(method, given)}"))
        {
            if (UseOfFields(method) is { } ofFields) Add(ofFields);
            LookThrough(method, use, given);
        }
    }

    /// <summary>What the compiler writes itself, such as the methods of a property without a body, follows from the declaration. It can still call what a person has written: <c>==</c> of a record calls its <c>Equals</c>.</summary>
    private void LookThrough(CilMethod method, CodeUse use, IReadOnlyList<Births>? given)
    {
        if (method.Address == 0) return;
        MethodObjects? objects = null;
        try
        {
            objects = Runs.ObjectsIn(method.Assembly).In(method, given);
        }
        catch (NotModeledException)
        {
            // Then nothing is known of the objects there.
        }
        List<CilInstruction> code = CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display);
        for (int i = 0; i < code.Count; i++)
        {
            if (code[i].Operation is not (ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Jmp)) continue;
            EntityHandle token = CilStack.TokenOf(code[i]), type = CilStack.TypeBefore(code, i) is { } before ? CilStack.TokenOf(before) : default;
            bool isOfProject = IsOfProject(method.Assembly, token);
            // It writes out a number or a struct with a method of .NET, and the struct can have its own.
            if (!isOfProject && type.IsNil) continue;
            CilMethod called;
            CilType? constrained;
            try
            {
                called = CilMethod.Resolve(method.Assembly, token, method.Context);
                constrained = type.IsNil ? null : CilMethod.TypeAt(method.Assembly, type, method.Context);
            }
            catch (NotModeledException problem)
            {
                // It cannot be named, and a person may have written it. The test needs it, whatever a claim says of the method here and its type.
                if (isOfProject) Add(new CodeUse($"what {use.Text} calls", null, "") { Refusal = problem.Construct, Key = $"what {use.Key} calls" });
                continue;
            }
            Births[]? handed = objects?.Calls.GetValueOrDefault(code[i].Offset);
            bool isOfObject = constrained is not null || code[i].Operation is ILOpCode.Callvirt or ILOpCode.Ldvirtftn;
            if (isOfObject && called.IsOverridable) CallOn(called, called, constrained is not null ? [Birth.Elsewhere(constrained)] : handed?[0] ?? Birth.Unknown, handed, method.Assembly);
            else Run(called, handed, method.Assembly);
        }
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
}
