// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Of which types the objects of a test can be.</summary>
/// <remarks>
/// A call that names a method of an interface or of a base class runs the one of the object. An object that the test makes itself has a type that its code names. Any other one comes from outside: a method or a field of the
/// project gives it, or the test framework, or code of the test that is not followed. Only its declared type is known then, and it can be of every type below that one. What .NET and a package give is what somebody gave them.
/// </remarks>
internal sealed partial class ReplacedTest
{
    /// <summary>How deep a type can stand in the arguments of others. A method of <c>Row&lt;T&gt;</c> that gives a <c>Row&lt;Row&lt;T&gt;&gt;</c> leads to more types without an end.</summary>
    private const int Deepest = 4;

    private readonly Dictionary<(CodeAssembly Assembly, TypeDefinitionHandle Type, string? With), NamedType> _named = [];
    private readonly HashSet<MethodDefinitionHandle> _calledFromOutside = [];
    private readonly HashSet<(NamedType Type, bool IsOfTest)> _received = [];
    private readonly Dictionary<(FieldDefinitionHandle Field, string Type), CilType> _fields = [];

    /// <summary>Those of <see cref="_calledByName"/> for which no abstract method of the project stays in the list when nobody knows the type of the object.</summary>
    private readonly HashSet<(string Name, int Parameters)> _calledWithCode = [];

    private readonly HashSet<(NamedType Type, EntityHandle Body)> _ran = [];
    private readonly HashSet<(string Name, int Parameters, NamedType Type)> _filled = [];
    private List<CodeAssembly>? _project;

    /// <summary>Whether an object comes from outside for which the code of the test has only a type parameter.</summary>
    private bool _receivesAny;

    /// <summary>A type of the test or the project, with what stands for its type parameters.</summary>
    /// <param name="assembly">Where it is defined.</param>
    /// <param name="type">Its definition.</param>
    /// <param name="with">A text for the types that stand for its type parameters. Null when nobody can tell which these are.</param>
    /// <param name="arguments">These types. Null when nobody can tell.</param>
    private sealed class NamedType(CodeAssembly assembly, TypeDefinitionHandle type, string? with, IReadOnlyList<CilType>? arguments)
    {
        public CodeAssembly Assembly => assembly;

        public TypeDefinitionHandle Type => type;

        public string? With => with;

        public IReadOnlyList<CilType>? Arguments => arguments;

        /// <summary>Whether the code of the test, or a declaration that it uses, names the type. Otherwise it is only below one of which an object comes from outside.</summary>
        public bool IsNamed { get; set; }

        /// <summary>The type itself, its base class and interfaces, and those above them, as far as they belong to the test or the project.</summary>
        public List<NamedType> Whole { get; } = [];

        private TypeAttributes Attributes => assembly.Metadata.GetTypeDefinition(type).Attributes;

        /// <summary>Whether there can be an object of this very type.</summary>
        public bool HasObjects => (Attributes & TypeAttributes.Abstract) == 0;

        public bool IsSealed => (Attributes & TypeAttributes.Sealed) != 0;

        /// <summary>Whether an object for some type arguments is also one for others, as with <c>IEnumerable&lt;out T&gt;</c>.</summary>
        public bool IsVariant => assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Any(p => (assembly.Metadata.GetGenericParameter(p).Attributes & GenericParameterAttributes.VarianceMask) != 0);

        /// <summary>Whether an object of this type may be one of another type. It is not only when that is certain.</summary>
        public bool MayBe(NamedType other) => Is(other, other.IsVariant);

        /// <summary>The same when only equal type arguments count, and not those that fit as well.</summary>
        public bool IsWithTheSame(NamedType other) => Is(other, false);

        private bool Is(NamedType other, bool withAny) => Whole.Exists(w => w.Assembly == other.Assembly && w.Type == other.Type && (w.With is null || other.With is null || w.With == other.With || withAny));
    }

    /// <summary>Whether a type belongs to the test or the project.</summary>
    private bool IsKnown(CodeAssembly from, EntityHandle type) => !type.IsNil && ((from == _own && type.Kind == HandleKind.TypeDefinition) || _isProject(AssemblyOf(from, type)));

    /// <param name="from">Where the name stands.</param>
    /// <param name="name">The name of the type, without type arguments.</param>
    /// <param name="arguments">What stands for the type parameters. Null when nobody can tell.</param>
    /// <param name="isNamed">Whether the test or a declaration names the type.</param>
    private NamedType? Note(CodeAssembly from, EntityHandle name, IReadOnlyList<CilType>? arguments, bool isNamed = true)
    {
        if (!IsKnown(from, name)) return null;
        (CodeAssembly assembly, TypeDefinitionHandle type) = from.Resolve(name);
        // In code for every type the type parameters stand for themselves.
        string? with = arguments?.Count == CountOf(assembly, type) && !arguments.Any(static a => a.Text.Contains('!')) ? KeyOf(arguments) : null;
        if (with is null) arguments = null;
        if (!_named.TryGetValue((assembly, type, with), out NamedType? known))
        {
            _named.Add((assembly, type, with), known = new NamedType(assembly, type, with, arguments));
            known.Whole.Add(known);
            foreach ((EntityHandle above, IReadOnlyList<CilType>? given) in Above(assembly, type, new CilContext(arguments ?? [], [])))
                if (Note(assembly, above, given, isNamed) is { } noted) known.Whole.AddRange(noted.Whole.Except(known.Whole));
        }
        if (isNamed) known.Whole.ForEach(static part => part.IsNamed = true);
        return known;
    }

    private static int CountOf(CodeAssembly assembly, TypeDefinitionHandle type) => assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Count;

    /// <summary>The base class and the interfaces of a type, each without its type arguments and beside them. These are null when nobody can tell.</summary>
    private static IEnumerable<(EntityHandle Type, IReadOnlyList<CilType>? Arguments)> Above(CodeAssembly assembly, TypeDefinitionHandle type, CilContext context)
    {
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        foreach (EntityHandle above in definition.GetInterfaceImplementations().Select(i => assembly.Metadata.GetInterfaceImplementation(i).Interface).Prepend(definition.BaseType))
        {
            if (above.IsNil) continue;
            IReadOnlyList<CilType>? arguments;
            try
            {
                arguments = CilMethod.TypeAt(assembly, above, context).Arguments;
            }
            catch (NotModeledException)
            {
                arguments = null;
            }
            yield return (GenericOf(assembly, above), arguments);
        }
    }

    // ---- objects from outside -------------------------------------------------------------------

    private void ReachFromOutside(MethodDefinitionHandle method)
    {
        _calledFromOutside.Add(method);
        Reach(method);
    }

    /// <summary>Notes what the test gets from outside.</summary>
    /// <param name="from">Where the declaration stands.</param>
    /// <param name="names">The types that a declaration names, and those that stand for their type parameters.</param>
    /// <param name="types">The same with what belongs together.</param>
    /// <param name="isOfTest">Whether an object can also be of a type of the test that only its declared type leads to. The project gives back only those that it was given.</param>
    private void Receive(CodeAssembly from, ImmutableArray<ImmutableArray<EntityHandle>> names, Func<IEnumerable<CilType>> types, bool isOfTest)
    {
        try
        {
            foreach (CilType type in types()) Receive(type, isOfTest);
        }
        catch (NotModeledException)
        {
            ReceiveByName(from, names, isOfTest);
        }
    }

    /// <summary>The same when nobody can tell which type arguments belong to which type, and whether one of them is a type parameter.</summary>
    private void ReceiveByName(CodeAssembly from, ImmutableArray<ImmutableArray<EntityHandle>> names, bool isOfTest)
    {
        foreach (EntityHandle name in names.SelectMany(static t => t)) Receive(Note(from, name, null), isOfTest);
        _receivesAny = true;
    }

    /// <summary>The same for one type. Several objects can be in what comes, as in a list or a tuple.</summary>
    private void Receive(CilType type, bool isOfTest)
    {
        if (type.Text == CilTypeReader.FunctionPointer) throw new NotModeledException("a function pointer");
        foreach (CilType argument in type.Arguments) Receive(argument, isOfTest);
        if (type.Kind == CilTypeKind.Named) Receive(Note(type.Assembly!, type.Handle, []), isOfTest);
        else if (type.Kind == CilTypeKind.Generic) Receive(Note(type.Element!.Assembly!, type.Element.Handle, DepthOf(type) > Deepest ? null : type.Arguments), isOfTest);
        else if (type.Element is not null) Receive(type.Element, isOfTest);
        else if (type.Text.StartsWith('!')) _receivesAny = true;

        static int DepthOf(CilType type) => type.Kind == CilTypeKind.Generic ? 1 + type.Arguments.Max(DepthOf) : type.Element is null ? 0 : 1 + DepthOf(type.Element);
    }

    private void Receive(NamedType? type, bool isOfTest)
    {
        if (type is null || !_received.Add((type, isOfTest))) return;
        if (type.Assembly == _own) MentionByName(type.Type);
        ReceiveWhatIsIn(type.Assembly, type.Type, new CilContext(type.Arguments ?? [], []), isOfTest);
        FindBelow(type, isOfTest);
    }

    /// <summary>A class of the project can be a list of objects: <c>class Basket : List&lt;IItem&gt;</c>. That a type compares with itself, as in <c>IEquatable&lt;Price&gt;</c>, gives nobody an object.</summary>
    private void ReceiveWhatIsIn(CodeAssembly assembly, TypeDefinitionHandle type, CilContext context, bool isOfTest)
    {
        foreach ((EntityHandle above, IReadOnlyList<CilType>? arguments) in Above(assembly, type, context))
        {
            foreach (CilType argument in arguments ?? [])
                if (!IsItself(argument)) Receive(argument, isOfTest);
            if (IsKnown(assembly, above) && assembly.Resolve(above) is var (home, found)) ReceiveWhatIsIn(home, found, new CilContext(arguments ?? [], []), isOfTest);
        }

        bool IsItself(CilType argument) => (argument.Kind == CilTypeKind.Generic ? argument.Element! : argument) is { Kind: CilTypeKind.Named, Assembly: { } from, Handle: var handle }
            && IsKnown(from, handle) && from.Resolve(handle) == (assembly, type);
    }

    /// <summary>What a method of the project gives to the one that calls it, and what it can give to the delegates of the test.</summary>
    private void ReceiveFrom(CilMethod method)
    {
        // What `with` begins with is an object of the same type.
        if (method.Name == "<Clone>$") return;
        bool isOfTest = method.Assembly == _own;
        Receive(method.Assembly, NamesOf(method), () => [method.Signature.ReturnType, .. method.Signature.ParameterTypes.SelectMany(GivenThrough)], isOfTest);
        if (!method.IsConstructor) return;
        ReceiveWhatIsIn(method.Assembly, method.DeclaringType, method.Context, isOfTest);
        if (!CodeTypes.IsDelegate(method.Assembly, method.DeclaringType)) return;
        // The project calls the method of the test that is in it.
        foreach (MethodDefinitionHandle handle in method.Assembly.Metadata.GetTypeDefinition(method.DeclaringType).GetMethods())
            if (new CilMethod(method.Assembly, handle, method.Context) is { Name: "Invoke" } invoke) Receive(method.Assembly, NamesOf(invoke), () => invoke.Signature.ParameterTypes, isOfTest);
    }

    private static ImmutableArray<ImmutableArray<EntityHandle>> NamesOf(CilMethod method) => Whole(method.Assembly.Metadata.GetMethodDefinition(method.Handle).DecodeSignature(NamedTypes.Provider, null));

    /// <summary>
    /// What a method can give by way of a parameter. It can put an object into a list, an array or a variable of the one that calls it, and hand one to a delegate. An object that it gets as such stays what it is.
    /// </summary>
    private static IEnumerable<CilType> GivenThrough(CilType parameter) => parameter.Kind switch
    {
        CilTypeKind.Named => [],
        CilTypeKind.Generic => parameter.Arguments.SelectMany((a, i) => VarianceOf(parameter.Element!, i) == GenericParameterAttributes.Covariant ? GivenThrough(a) : [a]),
        _ => parameter.Element is null && parameter.Text.StartsWith('!') ? [] : [parameter],
    };

    /// <summary>Whether a type only gives the objects that stand for a type parameter, as <c>IEnumerable&lt;out T&gt;</c> does, only takes them, as <c>Action&lt;in T&gt;</c> does, or both.</summary>
    private static GenericParameterAttributes VarianceOf(CilType generic, int parameter)
    {
        try
        {
            (CodeAssembly assembly, TypeDefinitionHandle type) = generic.Assembly!.Resolve(generic.Handle);
            return assembly.Metadata.GetGenericParameter(assembly.Metadata.GetTypeDefinition(type).GetGenericParameters()[parameter]).Attributes & GenericParameterAttributes.VarianceMask;
        }
        catch (NotModeledException)
        {
            return GenericParameterAttributes.None;
        }
    }

    /// <summary>
    /// What a method of .NET or a package makes of a type that only the call chooses, as <c>Deserialize&lt;IItem&gt;(text)</c> does, or finds in what it was given as something else, as <c>Cast&lt;IItem&gt;()</c> does. Every
    /// other one gives what it was given.
    /// </summary>
    private void ReceiveChosen(MemberReference reference, MethodSpecificationHandle call)
    {
        MethodSpecification chosen = Metadata.GetMethodSpecification(call);
        Receive(_own, chosen.DecodeSignature(NamedTypes.Provider, null), () =>
        {
            ImmutableArray<CilType> parameters = reference.DecodeMethodSignature(_own.Types, CilContext.None).ParameterTypes;
            return chosen.DecodeSignature(_own.Types, CilContext.None).Where((_, i) => !parameters.Any(p => Gives(p, $"!!{i}")));
        }, true);

        static bool Gives(CilType type, string parameter) => type.Text == parameter || (type.Kind != CilTypeKind.Generic && type.Element is not null && Gives(type.Element, parameter))
            || type.Arguments.Where((a, i) => VarianceOf(type.Element!, i) != GenericParameterAttributes.Contravariant && Gives(a, parameter)).Any();
    }

    /// <summary>Notes a type of which the code of the test finds an object: with a cast, with <c>is</c>, or where it catches an exception.</summary>
    private void ReceiveAt(EntityHandle type) => Receive(_own, [type.Kind == HandleKind.TypeSpecification ? Metadata.GetTypeSpecification((TypeSpecificationHandle)type).DecodeSignature(NamedTypes.Provider, null) : [type]],
        () => [CilMethod.TypeAt(_own, type, CilContext.None)], true);

    /// <summary>Notes a field of the test.</summary>
    /// <param name="field">Which one.</param>
    /// <param name="token">How the code names it, with the type arguments of the type around it.</param>
    private void UseField(FieldDefinitionHandle field, EntityHandle token)
    {
        FieldDefinition declared = Metadata.GetFieldDefinition(field);
        ImmutableArray<ImmutableArray<EntityHandle>> names = [declared.DecodeSignature(NamedTypes.Provider, null)];
        Mention(names, () => [TypeOf()]);
        try
        {
            CilType type = TypeOf();
            _fields.TryAdd((field, type.Text), type);
        }
        catch (NotModeledException)
        {
            ReceiveByName(_own, names, true);
        }

        CilType TypeOf() => declared.DecodeSignature(_own.Types, new CilContext(CodeTypes.ArgumentsAround(_own, token), []));
    }

    /// <summary>Notes what other code can have put into a field of the test. Where no code writes to it, .NET can have done so for the test framework.</summary>
    private void ReceiveFrom(FieldDefinitionHandle field, CilType type)
    {
        (MethodDefinitionHandle Method, bool Writes)[] uses = [.. _own.UsesOfOwnFields[field]];
        bool isFilledHere = CodeTypes.IsHidden(_own, field) && uses.Any(static u => u.Writes) && !uses.Any(u => u.Writes && !_methods.Contains(u.Method));
        // Whoever only reads the field can still put an object into the list that is there.
        IEnumerable<CilType> given = !isFilledHere ? [type] : uses.All(u => _methods.Contains(u.Method)) ? [] : GivenThrough(type);
        foreach (CilType one in given) Receive(one, true);
    }

    /// <summary>The assemblies of the project that the test refers to, and those that they refer to.</summary>
    private List<CodeAssembly> FindProject()
    {
        var found = new List<CodeAssembly>();
        var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase) { _own.Name };
        for (int i = -1; i < found.Count; i++)
        {
            foreach (string name in (i < 0 ? _own : found[i]).References)
            {
                if (!_isProject(name) || !seen.Add(name)) continue;
                try
                {
                    found.Add(_own.Library.Load(name));
                }
                catch (NotModeledException)
                {
                    // There are no objects of a library that is not there.
                }
            }
        }
        return found;
    }

    /// <summary>Notes the types below one of which an object comes from outside.</summary>
    private void FindBelow(NamedType above, bool isOfTest)
    {
        if (above.IsSealed) return;
        CodeAssembly[] homes = above.Assembly == _own ? [_own] : isOfTest ? [.. _project ??= FindProject(), _own] : [.. _project ??= FindProject()];
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle)>();
        var open = new Stack<(CodeAssembly Assembly, TypeDefinitionHandle Type)>([(above.Assembly, above.Type)]);
        while (open.TryPop(out (CodeAssembly Assembly, TypeDefinitionHandle Type) at))
        {
            foreach (CodeAssembly home in homes)
            {
                foreach (TypeDefinitionHandle type in home.DirectlyBelow[at])
                {
                    if (!seen.Add((home, type))) continue;
                    open.Push((home, type));
                    if (!MayBeBelow(home, type, above, out IReadOnlyList<CilType>? arguments)) continue;
                    // What the test itself has in such a type is followed like the rest of it.
                    Note(home, type, arguments, isNamed: home == _own);
                    if (home == _own) MentionByName(type);
                }
            }
        }
    }

    /// <summary>Whether an object of a type can be one of another type that is above it, and what stands for its type parameters then. Null when nobody can tell.</summary>
    private bool MayBeBelow(CodeAssembly assembly, TypeDefinitionHandle type, NamedType above, out IReadOnlyList<CilType>? arguments)
    {
        int count = CountOf(assembly, type);
        arguments = count == 0 ? [] : null;
        if (above.Arguments is not { Count: > 0 } wanted || above.IsVariant) return true;
        IReadOnlyList<CilType>?[] all = [.. ArgumentsOf(assembly, type, above, CilContext.None).Where(given => given is null || !given.Where((t, i) => Differs(t, wanted[i])).Any())];
        if (count > 0 && all is [{ } only])
        {
            int[] places = [.. Enumerable.Range(0, count).Select(p => only.Select(static t => t.Text).ToList().IndexOf($"!{p}"))];
            if (!places.Contains(-1)) arguments = [.. places.Select(p => wanted[p])];
        }
        return all.Length > 0;

        static bool Differs(CilType given, CilType wanted)
        {
            try
            {
                return !given.Text.Contains('!') && !given.SameAs(wanted);
            }
            catch (NotModeledException)
            {
                return false;
            }
        }
    }

    /// <summary>With which type arguments a type has another one above it. It can have it several times.</summary>
    private IEnumerable<IReadOnlyList<CilType>?> ArgumentsOf(CodeAssembly assembly, TypeDefinitionHandle type, NamedType above, CilContext context)
    {
        foreach ((EntityHandle name, IReadOnlyList<CilType>? arguments) in Above(assembly, type, context))
        {
            if (!IsKnown(assembly, name)) continue;
            (CodeAssembly home, TypeDefinitionHandle found) = assembly.Resolve(name);
            if (home == above.Assembly && found == above.Type) yield return arguments?.Count == above.Arguments!.Count ? arguments : null;
            foreach (IReadOnlyList<CilType>? further in ArgumentsOf(home, found, above, new CilContext(arguments ?? [], []))) yield return arguments is null ? null : further;
        }
    }

    // ---- what the objects have in place of a method ---------------------------------------------

    /// <summary>A call in the code of the test that runs the method of the object.</summary>
    private void ReachByCall(MethodDefinitionHandle handle)
    {
        Reach(handle);
        MethodDefinition method = Metadata.GetMethodDefinition(handle);
        if ((method.Attributes & MethodAttributes.Virtual) != 0) NoteName(Metadata.GetString(method.Name), method.DecodeSignature(NamedTypes.Provider, null).ParameterTypes.Length, hasCode: true);
    }

    /// <param name="name">The name of the method that is called.</param>
    /// <param name="parameters">How many parameters it has.</param>
    /// <param name="hasCode">Whether the call can run the method of an object that nobody knows, and no abstract method of the project is called, which would stay in the list for it.</param>
    private void NoteName(string name, int parameters, bool hasCode)
    {
        _calledByName.Add((name, parameters));
        if (hasCode) _calledWithCode.Add((name, parameters));
    }

    /// <summary>
    /// Whether a call of a method of .NET or a package can run one that a type of the project has in its place. A static one, or one of a sealed type, cannot. It can still call one with the same name, as the
    /// <c>Equals</c> of a pair calls that of its two parts, and so the types that the test names count all the same.
    /// </summary>
    private bool MayRunAnother(EntityHandle type, bool isOfObject)
    {
        try
        {
            (CodeAssembly assembly, TypeDefinitionHandle found) = _own.Resolve(type);
            TypeAttributes attributes = assembly.Metadata.GetTypeDefinition(found).Attributes;
            return isOfObject ? (attributes & TypeAttributes.Sealed) == 0 : (attributes & TypeAttributes.Interface) != 0;
        }
        catch (NotModeledException)
        {
            return true;
        }
    }

    /// <summary>A call that names a method of a base type or an interface runs the one of the object. All that the types of the objects have in its place count.</summary>
    /// <returns>Whether anything was found that can lead to more.</returns>
    private bool FindOverriding()
    {
        int before = Count();
        foreach (((FieldDefinitionHandle field, _), CilType type) in _fields.ToArray()) ReceiveFrom(field, type);
        foreach (NamedType type in _named.Values.ToArray())
        {
            // It stands for one of the types that the test names somewhere.
            if (_receivesAny && type.IsNamed) Receive(type, true);
            CodeAssembly assembly = type.Assembly;
            MetadataReader metadata = assembly.Metadata;
            IEnumerable<(EntityHandle, string)> written = metadata.GetTypeDefinition(type.Type).GetMethods().Select(m => (Method: m, Definition: metadata.GetMethodDefinition(m)))
                .Where(static m => (m.Definition.Attributes & MethodAttributes.Virtual) != 0).Select(m => ((EntityHandle)m.Method, metadata.GetString(m.Definition.Name)));
            foreach ((EntityHandle body, string name) in written.Concat(FillersOf(assembly, type.Type).Where(f => IsOfProject(assembly, f.Body))))
            {
                if (!(type.IsNamed ? _calledByName : _calledWithCode).Contains((LastPart(name), CountAt(body)))) continue;
                // What the test itself has is followed already.
                if (assembly != _own && _ran.Add((type, body)))
                {
                    var context = new CilContext(type.Arguments ?? [], []);
                    Use(body.Kind == HandleKind.MethodDefinition ? new CilMethod(assembly, (MethodDefinitionHandle)body, context) : CilMethod.Resolve(assembly, body, context));
                }
                _filled.Add((LastPart(name), CountAt(body), type));
            }

            // How many parameters a method has. One without a body fills no place.
            int CountAt(EntityHandle body)
            {
                if (body.Kind != HandleKind.MethodDefinition) return metadata.GetMemberReference((MemberReferenceHandle)body).DecodeMethodSignature(NamedTypes.Provider, null).ParameterTypes.Length;
                MethodDefinition method = metadata.GetMethodDefinition((MethodDefinitionHandle)body);
                return method.RelativeVirtualAddress == 0 ? -1 : method.DecodeSignature(NamedTypes.Provider, null).ParameterTypes.Length;
            }
        }
        return Count() != before || _open.Count > 0;

        // Nothing is ever taken away.
        int Count() => _named.Count + _named.Values.Count(static n => n.IsNamed) + _calledByName.Count + _calledWithCode.Count + _ran.Count + _received.Count + (_receivesAny ? 1 : 0);
    }

    /// <summary>
    /// A method without a body stands for those that the objects have in its place. It can go when the test names the type of every object that there can be, and each has one. A type that only fits, as an
    /// <c>ISource&lt;string&gt;</c> for an <c>ISource&lt;object&gt;</c>, is not enough: then the test names none that was made for the place, and an object of such a one may have come in by a way that is not seen.
    /// </summary>
    private void TakeAwayWhatIsFilled()
    {
        foreach ((string text, (string name, int parameters, NamedType of)) in _abstract)
        {
            NamedType[] objects = [.. _named.Values.Where(n => n.HasObjects && n.MayBe(of))];
            if (objects.Any(o => o.IsWithTheSame(of)) && objects.All(o => o.IsNamed && o.Whole.Exists(w => _filled.Contains((name, parameters, w))))) _uses.Remove(text);
        }
    }
}
