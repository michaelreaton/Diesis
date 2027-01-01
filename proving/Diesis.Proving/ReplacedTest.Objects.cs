// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Runtime.CompilerServices;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

namespace Diesis.Proving;

/// <summary>Which methods run where a test calls something, or hands something over.</summary>
/// <remarks>
/// A call that names a method of an interface or of a base class runs the one of the object. Where the code makes the object, its class is known, and so is the method. Of every other object only a type is known that it has. Then all
/// counts that the types below that one have in its place. A method without a body stays in the list, as it stands for one that nobody knows.
/// </remarks>
internal sealed partial class ReplacedTest
{
    /// <summary>When more methods of the project than these can run for one object, the list has one line for all.</summary>
    private const int MostListed = 30;

    private MethodsOfObjects Runs => field ??= _own.MethodsWith(FindProject());

    /// <summary>The assemblies of the project: those that the test refers to, those that they refer to, and the others that lie beside the test. A program can find one of these at run time.</summary>
    private List<CodeAssembly> FindProject()
    {
        var found = new List<CodeAssembly>();
        var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase) { _own.Name };
        for (int i = -1; i < found.Count; i++)
        {
            foreach (string name in i < 0 ? _own.References.Concat(_own.Beside) : found[i].References)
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

    /// <summary>Notes a method that runs: one of the test is followed, and one of the project is listed.</summary>
    private void Run(CilMethod method, bool isPerhaps)
    {
        if (method.Assembly == _own) Reach(method, false);
        else if (_isProject(method.Assembly.Name)) Use(method, isPerhaps);
    }

    /// <summary>Notes everything that a method calls or hands over.</summary>
    private void CallAll(TestWalk walk, CilMethod caller, bool isPerhaps)
    {
        for (int i = 0; i < walk.Instructions.Count; i++)
        {
            CilInstruction instruction = walk.Instructions[i];
            if (walk.Handed.TryGetValue(instruction.Offset, out Births? handed)) Give(handed);
            if (walk.Shown.TryGetValue(instruction.Offset, out Births? shown)) Show(shown);
            bool isNamed = instruction.Operation == ILOpCode.Ldtoken && CilStack.TokenOf(instruction).Kind is HandleKind.MethodDefinition or HandleKind.MemberReference or HandleKind.MethodSpecification;
            if (!walk.Calls.TryGetValue(instruction.Offset, out Births[]? given) && !isNamed) continue;
            EntityHandle token = CilStack.TokenOf(instruction);
            CilType? constrained = CilStack.TypeBefore(walk.Instructions, i) is { } before ? walk.TypeAt(CilStack.TokenOf(before)) : null;
            if (walk.CalledAt(token) is not { } called) CallByName(caller.Assembly, token, given ?? []);
            else if (isNamed) Name(called);
            else if (instruction.Operation == ILOpCode.Newobj && CodeTypes.IsDelegate(called.Assembly, called.DeclaringType)) CallLater(walk, walk.Instructions[i - 1], given![1]);
            else Call(called, instruction.Operation, constrained, given!, isPerhaps, () => caller.Assembly != _own || caller.Context == CilContext.None ? called : CilMethod.Resolve(_own, token, CilContext.None));
        }
    }

    /// <summary>Notes what a delegate has beside its method, where the code makes one. The method gets it with each call, and another delegate runs then.</summary>
    private void CallLater(TestWalk walk, CilInstruction address, Births target)
    {
        // For a virtual method it has been looked at where the address was taken.
        if (address.Operation == ILOpCode.Ldvirtftn) return;
        CilMethod? runs = walk.CalledAt(CilStack.TokenOf(address));
        if (runs is null || !Runs.IsHome(runs.Assembly) || CodeTypes.IsDelegate(runs.Assembly, runs.DeclaringType)) Give(target);
        else if (runs.Assembly != _own) Show(target);
    }

    /// <summary>Notes a method that an expression tree names. What is done with it is up to the code that gets the tree.</summary>
    private void Name(CilMethod called)
    {
        if (called.IsOverridable) CallOn(called, called, Birth.Unknown, false, out _);
        else if (Runs.IsHome(called.Assembly)) Run(called, false);
    }

    /// <summary>Notes what a call runs.</summary>
    /// <param name="called">The method that it names.</param>
    /// <param name="operation">The instruction. It can also take the address of the method, for a delegate that somebody calls with anything.</param>
    /// <param name="constrained">The type that the code says beside the method, for a static one or for an object behind an address.</param>
    /// <param name="given">What is handed over, <c>this</c> first.</param>
    /// <param name="isPerhaps">Whether it only may be that the call runs.</param>
    /// <param name="inCode">The method as the code names it. A theorem is about the type arguments that stand there.</param>
    private void Call(CilMethod called, ILOpCode operation, CilType? constrained, Births[] given, bool isPerhaps, Func<CilMethod> inCode)
    {
        bool isAddress = operation is ILOpCode.Ldftn or ILOpCode.Ldvirtftn, isHome = Runs.IsHome(called.Assembly);
        ImmutableArray<CilType> parameters = called.Signature.ParameterTypes;
        if (CodeTypes.IsDelegate(called.Assembly, called.DeclaringType))
        {
            // What its method runs has been noted where the delegate was made, and there it was asked with what anybody can call it.
            if (called.Name == "Invoke") Give(given is [var runs, ..] ? runs : []);
            else AddUnread(called);
            return;
        }
        foreach (CilType made in NewIn(called)) CallNew(made);
        if (isAddress)
        {
            // Whoever has the delegate can give anything to the method, and gets what the method gives.
            foreach (CilType type in isHome ? parameters.Where(static p => p.IsPlace).Append(called.Signature.ReturnType) : parameters)
                if (!type.Is(PrimitiveTypeCode.Void) && called.Assembly != _own && (isHome || Runs.Outside(called) != OutsideCall.RunsNothing)) Give(Runs.From(type, false), type);
        }
        else if (isHome)
        {
            for (int i = 0; i < parameters.Length; i++)
            {
                // What goes into the project is a matter of the method there. But it can write something of its own to a place of the test.
                Births one = given[i + (called.IsStatic ? 0 : 1)];
                if (called.Assembly != _own) Show(one);
                if (called.Assembly != _own ? parameters[i].IsPlace && !Runs.IsOfProgram(parameters[i].Element!) : !Runs.IsOfProgram(parameters[i])) Give(called.Assembly == _own ? one : [Birth.Elsewhere(parameters[i])]);
            }
        }
        bool runsOutside = !isHome;
        if (called is { IsStatic: true, IsVirtual: true } && constrained is not null) runsOutside = CallStatic(called, constrained, isPerhaps);
        else if (called.IsOverridable && (constrained is not null || operation is ILOpCode.Callvirt or ILOpCode.Ldvirtftn)) CallOn(called, called.Assembly == _own ? called : inCode(), given[0], isPerhaps, out runsOutside);
        else if (isHome) CallExactly();
        else if (!called.IsStatic && operation != ILOpCode.Newobj && !isAddress && !IsOfObject(called)) Give(given[0]);
        if (!runsOutside) return;
        OutsideCall kind = Runs.Outside(called);
        if (kind == OutsideCall.Unknown) AddUnread(called);
        if (kind == OutsideCall.RunsNothing) return;
        foreach (Births one in given.Skip(called.IsStatic ? 0 : 1)) Give(one);
        foreach ((Reachable found, CilType type) in Runs.ByTypes(called)) Give(found, type);

        void CallExactly()
        {
            // What the compiler writes for arrays in structs gives a reference to one of them, or a span of all.
            if (called.Assembly == _own && _own.IsForInlineArrays(called.DeclaringType) && called.TypeArguments.Count > 0) return;
            if (called.Assembly == _own) Reach(called, !isAddress);
            else Use(inCode(), isPerhaps);
            if (operation == ILOpCode.Newobj) foreach (CilMethod last in CilMethod.OfType(called.Assembly, called.DeclaringType, "Finalize").Where(static m => m.IsVirtual)) Run(last, true);
        }
    }

    private static bool IsOfObject(CilMethod called) => called.Assembly.NameOf(called.DeclaringType) == "System.Object" && called.Assembly.IsPartOfDotnet;

    /// <summary>Notes what runs when a virtual method is called of some objects.</summary>
    /// <param name="called">The method that the call names.</param>
    /// <param name="named">The same as it is to stand in the list.</param>
    /// <param name="objects">The objects.</param>
    /// <param name="isPerhaps">Whether it only may be that the call runs.</param>
    /// <param name="runsOutside">Whether a method can run that is not of the program.</param>
    private void CallOn(CilMethod called, CilMethod named, Births objects, bool isPerhaps, out bool runsOutside)
    {
        runsOutside = false;
        // Where the code shows nothing but null, the type of the method still says what there could be.
        foreach (Birth one in objects.IsEmpty ? [Birth.Elsewhere(TestWalk.TypeOfThis(called))] : objects)
        {
            if (one.Kind is BirthKind.Known)
            {
                runsOutside = true;
                continue;
            }
            bool isOfProgram = one.Type is { } type && Runs.IsOfProgram(type), isWhole;
            if (one.Kind == BirthKind.Made)
            {
                IReadOnlyList<CilMethod> runs = Runs.On(one.Type!, called);
                foreach (CilMethod method in runs) Run(method.Equals(called) ? named : method, isPerhaps);
                isWhole = runs.Count > 0;
            }
            else
            {
                MethodsOfObjects.Answer answer = Runs.Below(one.Type, called);
                int count = answer.Below.Count(m => m.Assembly != _own);
                bool isOpen = count > MostListed && !Runs.IsHome(called.Assembly);
                // Nobody reads a list of every `ToString` of a project, or proves something about each.
                if (isOpen) Add(UseOf(called) with { Text = $"{called.Display} of an object that the test does not make, and {count} methods of the project can run there", IsUnread = true });
                foreach (CilMethod method in answer.Named) Run(method.Equals(called) ? named : method, isPerhaps || !answer.IsCertain);
                foreach (TypeDefinitionHandle below in answer.OwnTypes) Mention(below, [], false);
                foreach (CilMethod method in answer.Below)
                    if (!isOpen || method.Assembly == _own) Run(method, true);
                isWhole = isOfProgram && answer.IsWhole;
            }
            if (isWhole) continue;
            // A class that has no method of its own for it has that of .NET. What `object` does itself asks nobody, but a struct compares its fields.
            if (isOfProgram && IsOfObject(called) && !(one.Type!.Kind is CilTypeKind.Named or CilTypeKind.Generic && MethodsOfObjects.IsValue(one.Type))) continue;
            runsOutside = true;
            Give([one]);
        }
    }

    /// <summary>Notes what runs when a static method of an interface is called for a type.</summary>
    /// <returns>Whether that can be a method which is not of the program.</returns>
    private bool CallStatic(CilMethod called, CilType type, bool isPerhaps)
    {
        IReadOnlyList<CilMethod> runs = type.Kind == CilTypeKind.Other ? [] : Runs.On(type, called);
        foreach (CilMethod method in runs) Run(method, isPerhaps);
        if (runs.Count == 0 && !Runs.HoldsNothing(type)) AddUnread(called);
        return false;
    }

    /// <summary>A call of a method that nobody can tell from others, or that an array has.</summary>
    private void CallByName(CodeAssembly from, EntityHandle token, Births[] given)
    {
        foreach (Births one in given) Give(one);
        EntityHandle declared = token.Kind == HandleKind.MethodSpecification ? from.Metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method : token;
        EntityHandle around = declared.Kind == HandleKind.MemberReference ? from.Metadata.GetMemberReference((MemberReferenceHandle)declared).Parent : from.Metadata.GetMethodDefinition((MethodDefinitionHandle)declared).GetDeclaringType();
        EntityHandle type = around.Kind == HandleKind.MethodDefinition ? default : GenericOf(from, around);
        // What an array has for its elements is in .NET.
        if (type.IsNil && around.Kind == HandleKind.TypeSpecification && CilMethod.TypeAt(from, around, CilContext.None).Dimensions > 0) return;
        string name = from.NameOfMethod(declared), owner = type.IsNil ? "" : from.NameOf(type);
        bool isOfProject = !type.IsNil && _isProject(AssemblyOf(from, type));
        Add(new CodeUse($"{owner}.{(name == ".ctor" ? "new" : name)}", null, type.IsNil ? "" : $"{AssemblyOf(from, type)}, {owner}") { Refusal = "a method that nobody can tell from others", IsUnread = !isOfProject });
    }

    // ---- what goes to others ----------------------------------------------------------------------

    /// <summary>Notes what .NET or a package can run of the objects that it gets.</summary>
    private void Give(Births objects)
    {
        foreach (Birth one in objects) Give(Runs.From(one), one.Type);
    }

    /// <summary>Notes what the project can put into something that the test hands to it. A delegate that is not made here runs code that no theorem about the method there names.</summary>
    private void Show(Births objects)
    {
        foreach (Birth one in objects)
        {
            if (one is { Kind: BirthKind.Elsewhere, Type: { } type } && Runs.IsOfDelegates(type)) Give([one]);
            else Give(Runs.PutInto(one), one.Type);
        }
    }

    private void Give(Reachable reached, CilType? type)
    {
        int count = reached.Methods.Count(m => m.Assembly != _own);
        if (count > MostListed) Add(new CodeUse($"{type?.Text ?? "an object"} for .NET or a package, and {count} methods of the project can run there", null, OwnerOf(type)) { IsUnread = true });
        foreach (CilMethod method in reached.Methods)
            if (count <= MostListed || method.Assembly == _own) Run(method, true);
        foreach (CilType? unknown in reached.Unknown)
        {
            string kind = unknown is not null && CodeTypes.IsDelegate(unknown) ? "a delegate" : "an object";
            Add(new CodeUse($"{kind} that the test does not make{(unknown is null ? "" : $", of the type {unknown.Text}")}", null, OwnerOf(unknown)) { IsUnread = true });
        }
    }

    private static string OwnerOf(CilType? type)
        => (type?.Element ?? type) is { Kind: CilTypeKind.Named, Assembly: { } home } named && home.Resolve(named.Handle) is var (assembly, found) ? OwnerOf(assembly, found) : type?.Is(PrimitiveTypeCode.Object) == true ? "System.Private.CoreLib, System.Object" : "";

    /// <summary>Notes a method of which nobody has looked at what it runs.</summary>
    private void AddUnread(CilMethod called, string why = "which can run any method of the project")
        => Add(new CodeUse($"{called.Display}, {why}", null, OwnerOf(called.Assembly, called.DeclaringType)) { IsUnread = true });

    /// <summary>The types of which a generic method makes objects: those for a type parameter with <c>new()</c>.</summary>
    private static IEnumerable<CilType> NewIn(CilMethod called)
    {
        if (called.Context == CilContext.None) return [];
        MetadataReader metadata = called.Assembly.Metadata;
        bool isActivator = called.Name == "CreateInstance" && called.Assembly.IsPartOfDotnet && called.Assembly.NameOf(called.DeclaringType) == "System.Activator";
        return In(metadata.GetTypeDefinition(called.DeclaringType).GetGenericParameters(), called.Context.OfType).Concat(In(metadata.GetMethodDefinition(called.Handle).GetGenericParameters(), called.TypeArguments));

        IEnumerable<CilType> In(GenericParameterHandleCollection parameters, IReadOnlyList<CilType> arguments) => parameters.Zip(arguments)
            .Where(p => isActivator || (metadata.GetGenericParameter(p.First).Attributes & GenericParameterAttributes.DefaultConstructorConstraint) != 0).Select(static p => CodeTypes.AsInSignature(TestWalk.Plain(p.Second)));
    }

    /// <summary>Notes the constructor that <c>new T()</c> calls.</summary>
    private void CallNew(CilType type)
    {
        if (Runs.HoldsNothing(type) || type.Is(PrimitiveTypeCode.Object)) return;
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) Add(new CodeUse($"new {type.Text}(), which can run any method of the project", null, "") { IsUnread = true });
        else if (Runs.IsOfProgram(type) && CilMethod.DefinitionOf(type, _own) is var (home, found))
            foreach (CilMethod method in CilMethod.OfType(home, found, ".ctor").Where(static m => m.Signature.ParameterTypes.IsEmpty)) Run(new CilMethod(home, method.Handle, ContextOf(type.Arguments)), false);
        else if (!Runs.CanBeKnown(type)) Add(new CodeUse($"new {type.Text}(), which can run any method of the project", null, OwnerOf(type)) { IsUnread = true });
    }

    /// <summary>Notes what a method with <c>[UnsafeAccessor]</c> calls. It has no code, and its first parameter has the type with the method that it names, which can be private.</summary>
    private void CallBehind(CilMethod accessor, UnsafeAccessorKind? kind, string? name)
    {
        ImmutableArray<CilType> parameters = accessor.Signature.ParameterTypes;
        bool isNew = kind == UnsafeAccessorKind.Constructor;
        CilType? type = isNew ? accessor.Signature.ReturnType : parameters.FirstOrDefault();
        if (type is { IsPlace: true, Element: { } element }) type = element;
        if (kind is null || name is null || type is not { Kind: CilTypeKind.Named or CilTypeKind.Generic }) throw new NotModeledException("a method with `UnsafeAccessor` that does not say what it calls", accessor.Display);
        (CodeAssembly home, TypeDefinitionHandle owner) = CilMethod.DefinitionOf(type, (type.Element ?? type).Assembly!);
        // What it gives, or writes to, is looked at nowhere else.
        if (home == _own || !_isProject(home.Name)) AddUnread(accessor);
        Give(Runs.From(accessor.Signature.ReturnType, false), accessor.Signature.ReturnType);
        if (!_isProject(home.Name)) return;
        TypeDefinition declared = home.Metadata.GetTypeDefinition(owner);
        if (kind is UnsafeAccessorKind.Field or UnsafeAccessorKind.StaticField)
        {
            AddField(home, owner, name, type.Arguments, declared.GetFields().FirstOrDefault(f => home.Metadata.StringComparer.Equals(home.Metadata.GetFieldDefinition(f).Name, name)));
            return;
        }
        string called = isNew ? ".ctor" : name;
        int count = parameters.Length - (isNew ? 0 : 1);
        foreach (MethodDefinitionHandle handle in declared.GetMethods().Where(m => home.Metadata.StringComparer.Equals(home.Metadata.GetMethodDefinition(m).Name, called)))
        {
            var method = new CilMethod(home, handle, ContextOf(type.Arguments));
            if (method.Signature.ParameterTypes.Length != count) continue;
            if (method.IsOverridable) CallOn(method, method, [Birth.Elsewhere(type)], false, out _);
            else Run(method, false);
        }
    }
}
