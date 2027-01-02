// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>What comes into a method is what its callers hand over. That is asked only for the origins.</remarks>
internal sealed partial class ClassesGiven
{
    /// <summary>The calls in the code of one assembly.</summary>
    /// <param name="Named">For a method, the methods that call it by its name.</param>
    /// <param name="Virtual">For the name of a virtual method and the number of its parameters, the methods that call one.</param>
    /// <param name="Taken">The methods of which the address is taken. A delegate can call them.</param>
    /// <param name="TakenByName">The name of each virtual one among them, and the number of its parameters. What a delegate calls then is the method of a class, or of the type for which a type parameter stands.</param>
    /// <param name="Unread">The names of called methods that are not found.</param>
    private sealed record CallsOf(ILookup<(CodeAssembly, MethodDefinitionHandle), MethodDefinitionHandle> Named, ILookup<(string Name, int Parameters), MethodDefinitionHandle> Virtual,
        HashSet<(CodeAssembly, MethodDefinitionHandle)> Taken, HashSet<(string Name, int Parameters)> TakenByName, HashSet<string> Unread);

    private readonly Dictionary<CodeAssembly, CallsOf?> _calls = [];
    private readonly Dictionary<(CodeAssembly, EntityHandle), CilMethod?> _named = [];

    /// <summary>The method that an instruction names, without what stands for type parameters. Null when it is not found.</summary>
    private CilMethod? NamedBy(CodeAssembly assembly, EntityHandle token)
    {
        if (_named.TryGetValue((assembly, token), out CilMethod? known)) return known;
        try
        {
            EntityHandle of = token.Kind == HandleKind.MethodSpecification ? assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method : token;
            known = CilMethod.Resolve(assembly, of, CilContext.None);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // Nobody knows which one it is.
        }
        _named.Add((assembly, token), known);
        return known;
    }

    /// <summary>The name of a method without that of the interface before it.</summary>
    private static string ShortNameOf(string name) => name[(name.LastIndexOf('.') is > 0 and var at ? at + 1 : 0)..];

    /// <summary>The calls in an assembly. Null when the code of a method cannot be read.</summary>
    private CallsOf? CallsIn(CodeAssembly assembly)
    {
        if (_calls.TryGetValue(assembly, out CallsOf? known)) return known;
        var named = new HashSet<((CodeAssembly, MethodDefinitionHandle) Called, MethodDefinitionHandle By)>();
        var byObject = new HashSet<((string, int) Called, MethodDefinitionHandle By)>();
        var taken = new HashSet<(CodeAssembly, MethodDefinitionHandle)>();
        var takenByName = new HashSet<(string, int)>();
        var unread = new HashSet<string>();
        try
        {
            foreach (MethodDefinitionHandle handle in assembly.Metadata.MethodDefinitions)
            {
                if (assembly.Metadata.GetMethodDefinition(handle).RelativeVirtualAddress is not (not 0 and var address)) continue;
                foreach (CilInstruction instruction in CilCode.Read(assembly.BodyAt(address).GetILReader(), ""))
                {
                    bool isCall = instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj;
                    if (!isCall && instruction.Operation is not (ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Jmp or ILOpCode.Ldtoken)) continue;
                    EntityHandle token = CilStack.TokenOf(instruction);
                    if (token.Kind is not (HandleKind.MethodDefinition or HandleKind.MethodSpecification or HandleKind.MemberReference) || IsOfField(assembly, token) || IsOfArray(assembly, token)) continue;
                    if (NamedBy(assembly, token) is not { } called) unread.Add(ShortNameOf(NameOf(assembly, token)));
                    else if (!isCall)
                    {
                        taken.Add((called.Assembly, called.Handle));
                        if (called.IsVirtual) takenByName.Add((called.Name, called.Signature.ParameterTypes.Length));
                    }
                    else
                    {
                        named.Add(((called.Assembly, called.Handle), handle));
                        if (called.IsVirtual) byObject.Add(((called.Name, called.Signature.ParameterTypes.Length), handle));
                    }
                }
            }
            known = new CallsOf(named.ToLookup(static c => c.Called, static c => c.By), byObject.ToLookup(static c => c.Called, static c => c.By), taken, takenByName, unread);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // The one that cannot be read may call any of them.
        }
        _calls.Add(assembly, known);
        return known;
    }

    private static bool IsOfField(CodeAssembly assembly, EntityHandle token) => token.Kind == HandleKind.MemberReference && assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).GetKind() == MemberReferenceKind.Field;

    /// <summary>Whether it is a method that .NET makes for arrays, as the one that reads an element of <c>T[,]</c>.</summary>
    private static bool IsOfArray(CodeAssembly assembly, EntityHandle token)
        => token.Kind == HandleKind.MemberReference && assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).Parent is { Kind: HandleKind.TypeSpecification } parent
            && (SignatureTypeCode)assembly.Metadata.GetBlobReader(assembly.Metadata.GetTypeSpecification((TypeSpecificationHandle)parent).Signature).ReadCompressedInteger() is SignatureTypeCode.Array or SignatureTypeCode.SZArray;

    private static string NameOf(CodeAssembly assembly, EntityHandle token)
    {
        if (token.Kind == HandleKind.MethodSpecification) token = assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method;
        return assembly.Metadata.GetString(token.Kind == HandleKind.MethodDefinition ? assembly.Metadata.GetMethodDefinition((MethodDefinitionHandle)token).Name : assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).Name);
    }

    /// <summary>What the callers of a method hand over.</summary>
    /// <param name="asked">The method and the argument.</param>
    /// <param name="ask">Asks for the answer of another method or field, as far as it is known by now.</param>
    /// <param name="again">Which calls are looked at in this round. All of them when it is null.</param>
    private Answer OfArgument(Question asked, Func<Question, Answer> ask, CallsAgain? again = null)
    {
        CilMethod method = asked.Method!;
        int argument = asked.Argument!.Value;
        bool isNet = method.Assembly.IsPartOfDotnet, isVisible = IsForOthers(method), isForOthers = isVisible && !asked.IsHeld && !asked.IsReached;
        // How the code of .NET itself uses it says nothing about a program.
        bool isOnlyOfProgram = asked.IsHeld || (isVisible && isNet && !asked.IsForAll);
        CallersOf callers = CallersOfOne(method, isOnlyOfProgram);
        Answer found = isForOthers ? Both(Answer.Choice, callers.Missing) : callers.Missing;
        foreach (int number in again?.Of(callers.Found.Count) ?? Enumerable.Range(0, callers.Found.Count))
        {
            (CilMethod caller, Site site, bool isThis) = callers.Found[number];
            Func<Question, Answer> askFor = again is null ? ask : one => ask(again.For(number, one));
            int at = argument - (site.Operation == ILOpCode.Newobj ? 1 : 0);
            // When the program has called a method of .NET, and this has led to another one, then what calls this one in .NET was called by the program as well.
            bool isOfCall = asked is { IsHeld: true, IsReached: true } && method.IsStatic && caller.Assembly.IsPartOfDotnet;
            // What a method does to its own struct, whoever has the struct has asked for. Another one can be anybody's.
            bool isHeld = isOfCall ? caller.IsStatic : asked.IsHeld && isThis && !method.IsStatic;
            // Each call is a question of its own. Then one that gets another answer does not ask the others again.
            found = Both(found, at < 0 ? Answer.Of(MemoryCode.TypeOf(method)) : Crossed(caller, method, WithArguments(askFor(new Question(caller, null, default, "") { Call = site.Offset, Given = at, IsHeld = isHeld, IsReached = isOfCall }), caller, askFor, isHeld, isReached: isOfCall)));
        }
        // Somebody calls it in a way that nobody sees, or else it does not matter.
        if (callers.Found.Count == 0 && callers.Missing.Lost is null && !isForOthers && (asked.IsReached || !asked.IsHeld)) found = Both(found, Answer.NotFollowed($"an argument of {method.Display}, which nobody calls"));
        if (asked.IsReached && isNet && isOnlyOfProgram) found = found with { HangsOnCalls = true };
        return Closed(found, argument < MemoryCode.ParametersOf(method).Count() ? MemoryCode.ParametersOf(method).ElementAt(argument).Type : null);
    }

    /// <summary>The calls of a method.</summary>
    /// <param name="Found">Who calls it, the call, and whether the caller calls it on its own object.</param>
    /// <param name="Missing">What is said of the calls that are not among them. Nothing when there are none.</param>
    private sealed record CallersOf(List<(CilMethod Caller, Site Site, bool IsThis)> Found, Answer Missing);

    private readonly Dictionary<(CilMethod, bool), CallersOf> _callers = [];

    private CallersOf CallersOfOne(CilMethod method, bool isOnlyOfProgram)
    {
        if (!_callers.TryGetValue((method, isOnlyOfProgram), out CallersOf? known)) _callers.Add((method, isOnlyOfProgram), known = CallersIn(method, isOnlyOfProgram));
        return known;
    }

    private CallersOf CallersIn(CilMethod method, bool isOnlyOfProgram)
    {
        Answer missing = Answer.None;
        var found = new List<(CilMethod, Site, bool)>();
        CilType[] ofType = OrOpen([.. method.Context.OfType], method.Assembly.Metadata.GetTypeDefinition(method.DeclaringType).GetGenericParameters().Count, static (types, i) => types.GetGenericTypeParameter(CilContext.None, i));
        CilType[] ofMethod = OrOpen([.. method.TypeArguments], method.Assembly.Metadata.GetMethodDefinition(method.Handle).GetGenericParameters().Count, static (types, i) => types.GetGenericMethodParameter(CilContext.None, i));
        foreach (CodeAssembly assembly in method.Assembly.Library.Program.Append(method.Assembly).Distinct())
        {
            // That others can call it as well does not say who it is that hands over something in a call that nobody can follow.
            if (WhyNotFollowed(assembly, method) is { } why)
            {
                missing = Both(missing, Answer.NotFollowed($"an argument of {method.Display}{why}"));
                break;
            }
            CallsOf calls = CallsIn(assembly)!;
            IEnumerable<MethodDefinitionHandle> by = calls.Named[(method.Assembly, method.Handle)];
            if (HasPlace(method)) by = by.Union(calls.Virtual[(ShortNameOf(method.Name), method.Signature.ParameterTypes.Length)]);
            foreach (MethodDefinitionHandle handle in by)
            {
                var open = new CilMethod(assembly, handle);
                // The code of .NET has objects of its own, which are not the one that is asked about.
                if (isOnlyOfProgram && assembly.IsPartOfDotnet && !IsOneFamily(open, method)) continue;
                if (ShapeIn(open) is not { } shape)
                {
                    missing = Both(missing, Answer.NotFollowed($"an argument of {method.Display}, as {open.Display} cannot be followed"));
                    continue;
                }
                foreach (Site site in shape.Calls)
                {
                    if (NamedBy(assembly, site.Method) is not { } named) continue;
                    bool isOne = named.Assembly == method.Assembly && named.Handle == method.Handle;
                    if (!isOne && !(HasPlace(method) && named.IsVirtual && named.IsStatic == method.IsStatic && ShortNameOf(named.Name) == ShortNameOf(method.Name) && named.Signature.ParameterTypes.Length == method.Signature.ParameterTypes.Length && MayRun(named, method))) continue;
                    try
                    {
                        // For other types than these it is another call.
                        foreach (CilContext context in isOne ? For([.. ofType, .. ofMethod]) : WaysTo(named, method) is { } ways ? ways.SelectMany(w => For([.. w, .. ofMethod])) : [CilContext.None])
                        {
                            var caller = new CilMethod(assembly, handle, context);
                            found.Add((caller, site, site.Operation != ILOpCode.Newobj && site.Given.Length > 0 && IsThis(caller, shape, site.Given[0])));
                        }
                    }
                    catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
                    {
                        missing = Both(missing, Answer.NotFollowed($"an argument of {method.Display} in {open.Display}"));
                    }

                    IEnumerable<CilContext> For(CilType[] types)
                        => Solved(open, c => CilMethod.Resolve(assembly, site.Method, c) is var called ? [.. called.Context.OfType, .. called.TypeArguments] : [], types) is { } context ? [context] : [];
                }
            }
        }
        return new CallersOf(found, missing);

        // Where nobody knows the types, each type parameter stands for itself.
        CilType[] OrOpen(CilType[] known, int count, Func<CilTypeReader, int, CilType> open) => known.Length == count ? known : [.. Enumerable.Range(0, count).Select(i => open(method.Assembly.Types, i))];
    }

    /// <summary>With which types the class of a method has the one that a virtual call names, or an interface that it names. Null when a class below it adds the interface, or when a type there can stand for another one.</summary>
    private static List<ImmutableArray<CilType>>? WaysTo(CilMethod named, CilMethod method)
    {
        if (CodeTypes.IsInterface(named.Assembly, named.DeclaringType) && method.Assembly.Library.Program.Append(method.Assembly).Distinct().Any(a => a.Classes.AddsBelow((method.Assembly, method.DeclaringType), (named.Assembly, named.DeclaringType)))) return null;
        var found = new List<ImmutableArray<CilType>>();
        foreach (TypeAbove above in MemoryTranslator.AllAbove(MemoryCode.TypeOf(method), method.Assembly))
        {
            if (above.Home != (named.Assembly, named.DeclaringType)) continue;
            if (above.Variance.Any(static v => v != GenericParameterAttributes.None)) return null;
            found.Add(above.Type.Arguments);
        }
        return found.Count == 0 ? null : found;
    }

    /// <summary>Why the calls of a method in an assembly are not all found. Null when they are.</summary>
    private string? WhyNotFollowed(CodeAssembly assembly, CilMethod method)
        => CallsIn(assembly) is not { } calls ? $", as there is code in {assembly.Name} that cannot be read"
            : calls.Unread.Contains(ShortNameOf(method.Name)) ? $", as {assembly.Name} calls one of this name that is not found"
            : calls.Taken.Contains((method.Assembly, method.Handle)) || (HasPlace(method) && calls.TakenByName.Contains((ShortNameOf(method.Name), method.Signature.ParameterTypes.Length))) ? ", which a delegate calls"
            : HasPlace(method) && IsFromAnother(method) ? ", which others call through its base class or an interface" : null;

    /// <summary>Whether a method can be the one that runs when the code names another one: a virtual one, or a static one, which can be that of a type for an interface. Nothing marks such a static one.</summary>
    private static bool HasPlace(CilMethod method) => method.IsVirtual || method.IsStatic;

    /// <summary>Whether a method is another one of a class or an interface of another assembly, so that code there can call it. Of a type whose file is not there nobody knows which methods it has.</summary>
    private static bool IsFromAnother(CilMethod method)
    {
        string name = ShortNameOf(method.Name);
        foreach ((CodeAssembly assembly, TypeDefinitionHandle type) in MemoryTranslator.AllAbove(MemoryCode.TypeOf(method), method.Assembly).Select(static a => a.Home))
            if (assembly.IsMissing || (assembly != method.Assembly && CilMethod.OfType(assembly, type).Any(m => m.IsVirtual && m.IsStatic == method.IsStatic && m.Name == name && m.Signature.ParameterTypes.Length == method.Signature.ParameterTypes.Length))) return true;
        return false;
    }

    /// <summary>Whether a call that names one virtual method can run another one. A class below can take a method of its base class for one of an interface, so it is not asked who has the interface.</summary>
    private static bool MayRun(CilMethod named, CilMethod method)
        => CodeTypes.IsInterface(named.Assembly, named.DeclaringType) || MemoryTranslator.AllAbove(MemoryCode.TypeOf(method), method.Assembly).Any(a => a.Home == (named.Assembly, named.DeclaringType));

    /// <summary>Whether two methods stand in one type, or in types that stand in one.</summary>
    private static bool IsOneFamily(CilMethod a, CilMethod b) => a.Assembly == b.Assembly && OutermostOf(a) == OutermostOf(b);

    private static TypeDefinitionHandle OutermostOf(CilMethod method)
    {
        TypeDefinitionHandle type = method.DeclaringType;
        while (method.Assembly.Metadata.GetTypeDefinition(type).GetDeclaringType() is { IsNil: false } around) type = around;
        return type;
    }

    /// <summary>Whether it is the object of the method itself on all ways.</summary>
    private static bool IsThis(CilMethod method, Shape shape, Origin[] origins) => !method.IsStatic && origins.Length > 0 && Array.TrueForAll(origins, o => o is { Kind: From.Argument, Number: 0 } || (o is { Kind: From.Variable, Number: 0 } && shape.Variables[0] is [{ Kind: From.Argument, Number: 0 }]));

    /// <summary>Whether code of another assembly can call a method by its name.</summary>
    private static bool IsForOthers(CilMethod method)
    {
        MetadataReader metadata = method.Assembly.Metadata;
        // The friends of an assembly of .NET belong to .NET as well.
        bool forFriends = !method.Assembly.IsPartOfDotnet && CodeTypes.HasFriends(method.Assembly);
        MethodAttributes access = metadata.GetMethodDefinition(method.Handle).Attributes & MethodAttributes.MemberAccessMask;
        if (!(access is MethodAttributes.Public or MethodAttributes.Family or MethodAttributes.FamORAssem || (forFriends && access is MethodAttributes.Assembly or MethodAttributes.FamANDAssem))) return false;
        for (TypeDefinition type = metadata.GetTypeDefinition(method.DeclaringType); ; type = metadata.GetTypeDefinition(type.GetDeclaringType()))
        {
            TypeAttributes visible = type.Attributes & TypeAttributes.VisibilityMask;
            if (!(visible is TypeAttributes.Public or TypeAttributes.NestedPublic or TypeAttributes.NestedFamily or TypeAttributes.NestedFamORAssem || (forFriends && visible is not TypeAttributes.NestedPrivate))) return false;
            if (type.GetDeclaringType().IsNil) return true;
        }
    }

    // ---- type parameters --------------------------------------------------------------------

    /// <summary>What stands for the type parameters of a method when some types that it names are these.</summary>
    /// <param name="open">The method.</param>
    /// <param name="named">The types, with what stands for the type parameters.</param>
    /// <param name="wanted">What they are.</param>
    /// <returns>A type parameter of which this says nothing stands for itself. Null when it cannot be.</returns>
    private static CilContext? Solved(CilMethod open, Func<CilContext, IReadOnlyList<CilType>> named, CilType[] wanted)
    {
        CodeAssembly assembly = open.Assembly;
        int ofType = assembly.Metadata.GetTypeDefinition(open.DeclaringType).GetGenericParameters().Count, ofMethod = assembly.Metadata.GetMethodDefinition(open.Handle).GetGenericParameters().Count;
        CilType[] typeParameters = [.. Enumerable.Range(0, ofType).Select(i => assembly.Types.GetGenericTypeParameter(CilContext.None, i))];
        CilType[] methodParameters = [.. Enumerable.Range(0, ofMethod).Select(i => assembly.Types.GetGenericMethodParameter(CilContext.None, i))];
        IReadOnlyList<CilType> names = named(new CilContext(typeParameters, methodParameters));
        if (names.Count != wanted.Length) throw new NotModeledException("another number of types");
        var found = new Dictionary<string, CilType>();
        for (int i = 0; i < wanted.Length; i++) if (!Fits(names[i], wanted[i], found)) return null;
        return new CilContext([.. typeParameters.Select(Put)], [.. methodParameters.Select(Put)]);

        CilType Put(CilType parameter) => found.GetValueOrDefault(parameter.Text, parameter);
    }

    /// <summary>Whether a type with type parameters can be another one, and with what in their places. Where one of the two is open, the answer is yes.</summary>
    private static bool Fits(CilType type, CilType wanted, Dictionary<string, CilType> found)
    {
        if (IsParameter(type))
        {
            if (IsOpen(wanted)) return true;
            return !found.TryGetValue(type.Text, out CilType? before) ? found.TryAdd(type.Text, wanted) : AnyClass.MayBeOne(before, wanted);
        }
        if (!IsOpen(type) && !IsOpen(wanted)) return AnyClass.MayBeOne(type, wanted);
        // A struct is no class, whatever stands for its type parameters.
        if ((wanted.Kind == CilTypeKind.AnyClass && CodeTypes.IsStruct(type)) || (type.Kind == CilTypeKind.AnyClass && CodeTypes.IsStruct(wanted))) return false;
        if (IsParameter(wanted) || wanted.Kind == CilTypeKind.AnyClass || type.Kind == CilTypeKind.AnyClass) return true;
        if (type.Kind == CilTypeKind.Generic && wanted.Kind == CilTypeKind.Generic)
            return CodeLibrary.IsOne(type.Element!, wanted.Element!) && type.Arguments.Length == wanted.Arguments.Length && Enumerable.Range(0, type.Arguments.Length).All(i => Fits(type.Arguments[i], wanted.Arguments[i], found));
        if (type.Kind == CilTypeKind.Array && wanted.Kind == CilTypeKind.Array) return Fits(type.Element!, wanted.Element!, found);
        return type.Kind == wanted.Kind;
    }

    /// <summary>Whether a type is a type parameter for which nothing stands.</summary>
    private static bool IsParameter(CilType type) => type is { Kind: CilTypeKind.Other, Element: null } && type.Text.StartsWith('!');
}
