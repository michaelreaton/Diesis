// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A call of a virtual method or through an interface runs the method that the class of the object has. The code asks here for one class after the other whether the object is exactly of it, and calls the method of that class. The
/// classes are those that the code of the caller knows: of its assembly, and of those that stand for type parameters, and some usual ones of .NET. For an object of any other class the model is lost, so it says nothing.
/// </remarks>
internal sealed partial class MemoryCode
{
    /// <summary>Of a method that more classes have, as <c>ToString</c>, a model would be a list of classes.</summary>
    private const int MostClasses = 40;

    /// <summary>The question whether the object on the stack is exactly of the type that is noted for the instruction.</summary>
    public const long AskForClass = -9;

    /// <summary>Nothing is known of how it goes on here.</summary>
    public const long IsLost = -10;

    /// <summary>The calls that run only for an object of one class. When such a method has no model, the model of the caller is lost there.</summary>
    private readonly HashSet<int> _forOneClass = [];

    public bool IsForOneClass(CilInstruction call) => _forOneClass.Contains(call.Offset);

    /// <summary>The first call for which no class is known. When the method always comes there, a model of it would say nothing.</summary>
    public NotModeledException? WithoutClasses { get; private set; }

    /// <summary>A class that an object can have, and what it runs then.</summary>
    private sealed record KnownClass(CilType Class, CilMethod Runs);

    /// <summary>Writes a virtual call as questions for the class of the object.</summary>
    /// <param name="called">The method that the call names.</param>
    /// <param name="constrained">The class that stands for a type parameter, when the call is on a variable of that.</param>
    /// <param name="loaded">The class of the variable that the object comes from, when the code says no more than that.</param>
    /// <param name="origin">Where the call is.</param>
    /// <param name="around">The methods that this one was put into.</param>
    private void CallVirtual(CilMethod called, CilType? constrained, CilType? loaded, CodeOrigin origin, List<CilMethod> around)
    {
        // Of a type parameter that any class can stand for it is only known that the object has the method.
        CilType on = constrained is null or { Kind: CilTypeKind.AnyClass } ? loaded ?? TypeOf(called) : constrained;
        KnownClass[] classes = [.. ClassesFor(called, on, origin, out NotModeledException? tooMany)];
        bool isOnlyOne = MemoryTranslator.IsSealed(on);
        int self = _variables.Count, first = self + 1, count = called.Signature.ParameterTypes.Length;
        _variables.Add(new MemoryVariable(null, on, false));
        _variables.AddRange(called.Signature.ParameterTypes.Select(static p => new MemoryVariable(null, p, false)));
        for (int i = count - 1; i >= 0; i--) Write(origin, ILOpCode.Stloc, first + i);
        if (constrained is not null)
        {
            _typesAt.Add(_next, constrained);
            Write(origin, ILOpCode.Ldobj, 0);
        }
        Write(origin, ILOpCode.Stloc, self);
        Write(origin, ILOpCode.Ldloc, self);
        Write(origin, ILOpCode.Ckfinite, AskForObject);
        var ends = new List<int>();
        var ways = new List<int>();
        if (!isOnlyOne)
        {
            foreach (KnownClass one in classes)
            {
                Write(origin, ILOpCode.Ldloc, self);
                _typesAt.Add(_next, one.Class);
                Write(origin, ILOpCode.Ckfinite, AskForClass);
                ways.Add(_code.Count);
                Write(origin, ILOpCode.Brtrue, 0);
            }
            if (tooMany is not null)
            {
                _refusals.Add(_next, tooMany);
                _forOneClass.Add(_next);
            }
            Write(origin, ILOpCode.Ckfinite, tooMany is null ? IsLost : IsRefused);
        }
        for (int k = 0; k < classes.Length; k++)
        {
            KnownClass one = classes[k];
            if (!isOnlyOne) _code[ways[k]] = _code[ways[k]] with { Operand = _next };
            Write(origin, ILOpCode.Ldloc, self);
            if (CodeTypes.IsStruct(one.Class))
            {
                _typesAt.Add(_next, one.Class);
                Write(origin, ILOpCode.Unbox, 0);
            }
            for (int i = 0; i < count; i++) Write(origin, ILOpCode.Ldloc, first + i);
            // Those of .NET that stand here do little, as the usual comparer. Any other method stays a call, so that it is only this class of which nothing is said when it has no model.
            if (IsRent(one.Runs)) WriteRent(one.Runs, origin, around);
            else if (!_hasMeaning(one.Runs) && (isOnlyOne || one.Runs.Assembly.IsPartOfDotnet) && IsSmall(one.Runs, around))
            {
                int before = _code.Count;
                PutIn(one.Runs, ILOpCode.Call, origin, around);
                if (!isOnlyOne)
                {
                    foreach (CilInstruction instruction in _code.Skip(before))
                        if (instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj || instruction is { Operation: ILOpCode.Ckfinite, Operand: IsRefused }) _forOneClass.Add(instruction.Offset);
                }
            }
            else
            {
                if (!isOnlyOne) _forOneClass.Add(_next);
                _methodsAt.Add(_next, one.Runs);
                Write(origin, ILOpCode.Call, 0);
            }
            ends.Add(_code.Count);
            Write(origin, ILOpCode.Br, 0);
        }
        foreach (int jump in ends) _code[jump] = _code[jump] with { Operand = _next };
        Write(origin, ILOpCode.Nop, 0);
    }

    /// <summary>The classes that an object behind a type can have, as far as the code knows them, with the method of each.</summary>
    private List<KnownClass> ClassesFor(CilMethod called, CilType on, CodeOrigin origin, out NotModeledException? tooMany)
    {
        tooMany = null;
        var found = new List<KnownClass>();
        var seen = new HashSet<string>();
        if (MemoryTranslator.IsSealed(on))
        {
            Try(on);
            return found.Count == 1 ? found : throw Refused("a virtual call");
        }
        foreach (CilType one in UsualClassesOfNet(on, origin.Method)) Try(one);
        var assemblies = new HashSet<CodeAssembly> { origin.Method.Assembly, called.Assembly };
        AddAssemblies(on, assemblies);
        foreach (CilType argument in origin.Method.Context.OfType.Concat(origin.Method.Context.OfMethod)) AddAssemblies(argument, assemblies);
        foreach (CodeAssembly assembly in assemblies.Where(static a => !a.IsPartOfDotnet).OrderBy(static a => a.Name, StringComparer.Ordinal))
        {
            foreach (CilType one in ClassesOf(assembly))
                if (MemoryTranslator.IsBelow(one, on) || (AnyClass.IsIn(on) && MemoryTranslator.MayBeBelow(one, on))) Try(one);
            if (AnyClass.IsIn(on))
                foreach (CilType one in ClassesFor(assembly, on)) Try(one);
        }
        if (found.Count > MostClasses)
        {
            // Of none of them anything is said then, and the model names the call.
            tooMany = Refused("a virtual call of a method that many classes have");
            WithoutClasses ??= tooMany;
            return [];
        }
        if (found.Count == 0) WithoutClasses ??= Refused(CodeTypes.IsInterface(called.Assembly, called.DeclaringType) ? "a call through an interface" : "a virtual call");
        return found;

        NotModeledException Refused(string what) => new(what, origin.Method.Display, origin.Offset);

        void Try(CilType one)
        {
            if (!seen.Add(one.Text) || AsSeenBy(one) is not { } method || RunBy(method, one) is not { } runs) return;
            if (found.Count > MostClasses) return;
            found.Add(new KnownClass(one, runs));
        }

        // The method with the types that the class itself writes. A class with `IComparer<string>` can stand behind `IComparer<T>`, and then runs its method for that. One that has the interface in two ways is left out.
        CilMethod? AsSeenBy(CilType one)
        {
            if (!AnyClass.IsIn(called) && !AnyClass.IsIn(one)) return called;
            CilType declared = TypeOf(called);
            if (one.Kind == CilTypeKind.Array) return called;
            CilType[] ways = [.. MemoryTranslator.ThatFit(one, declared).DistinctBy(static t => t.Text)];
            return ways is [var only] ? new CilMethod(called.Assembly, called.Handle, called.Context with { OfType = only.Arguments }) : null;
        }
    }

    /// <summary>The generic classes and structs of an assembly that are below a type with type parameters in it, for that type.</summary>
    private static IEnumerable<CilType> ClassesFor(CodeAssembly assembly, CilType on)
    {
        foreach (TypeDefinitionHandle handle in assembly.Metadata.TypeDefinitions)
        {
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
            int count = definition.GetGenericParameters().Count;
            if (count == 0 || (definition.Attributes & (TypeAttributes.Interface | TypeAttributes.Abstract)) != 0 || definition.BaseType.IsNil || IsOnlyOnStack(assembly, definition)) continue;
            CilType declared = CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, (byte)(CodeTypes.IsStruct(assembly, handle) ? SignatureTypeKind.ValueType : SignatureTypeKind.Class)));
            CilType[] open = [.. Enumerable.Range(0, count).Select(i => assembly.Types.GetGenericTypeParameter(CilContext.None, i))];
            foreach (CilType above in MemoryTranslator.OfDeclaration(assembly.Types.GetGenericInstantiation(declared, [.. open]), on))
            {
                var found = new Dictionary<string, CilType>();
                if (above.Arguments.Zip(on.Arguments).All(p => AnyClass.Matches(p.First, p.Second, found)) && open.All(o => found.ContainsKey(o.Text)))
                    yield return assembly.Types.GetGenericInstantiation(declared, [.. open.Select(o => found[o.Text])]);
            }
        }
    }

    /// <summary>The classes and structs of an assembly of which there can be objects: the generic ones as its code uses them.</summary>
    private static CilType[] ClassesOf(CodeAssembly assembly)
    {
        if (assembly.Library.AllClassesOf.TryGetValue(assembly, out CilType[]? known)) return known;
        var all = new List<CilType>();
        foreach (TypeDefinitionHandle handle in assembly.Metadata.TypeDefinitions)
        {
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
            if ((definition.Attributes & (TypeAttributes.Interface | TypeAttributes.Abstract)) != 0 || definition.GetGenericParameters().Count > 0 || definition.BaseType.IsNil || IsOnlyOnStack(assembly, definition)) continue;
            all.Add(CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, (byte)(CodeTypes.IsStruct(assembly, handle) ? SignatureTypeKind.ValueType : SignatureTypeKind.Class))));
        }
        foreach (CilType one in assembly.Uses.Made)
        {
            (CodeAssembly home, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(one, assembly);
            if (!IsOnlyOnStack(home, home.Metadata.GetTypeDefinition(handle))) all.Add(one);
        }
        return assembly.Library.AllClassesOf[assembly] = [.. all.OrderBy(static t => t.Text, StringComparer.Ordinal)];
    }

    /// <summary>A <c>ref struct</c> is never an object.</summary>
    private static bool IsOnlyOnStack(CodeAssembly assembly, TypeDefinition definition) => assembly.HasAttribute(definition.GetCustomAttributes(), "System.Runtime.CompilerServices.IsByRefLikeAttribute");

    private static void AddAssemblies(CilType type, HashSet<CodeAssembly> assemblies)
    {
        if (type.Kind == CilTypeKind.Named && type.Assembly is { } from) assemblies.Add(from.Resolve(type.Handle).Assembly);
        if (type.Element is { } element) AddAssemblies(element, assemblies);
        foreach (CilType argument in type.Arguments) AddAssemblies(argument, assemblies);
    }

    /// <summary>The method that an object of exactly this type runs. Null when that is not known.</summary>
    private static CilMethod? RunBy(CilMethod called, CilType type)
    {
        try
        {
            if (type.Kind == CilTypeKind.Array)
            {
                // What an array has for the interfaces of collections, .NET keeps in a class of its own.
                if (!called.Assembly.TryFindType("System.SZArrayHelper", out TypeDefinitionHandle helper) || !CodeTypes.IsInterface(called.Assembly, called.DeclaringType)) return null;
                CilMethod[] alike = [.. CilMethod.OfType(called.Assembly, helper).Where(m => m.Name == called.Name && m.Signature.ParameterTypes.Length == called.Signature.ParameterTypes.Length)];
                return alike is [var only] ? new CilMethod(only.Assembly, only.Handle, new CilContext([], [type.Element!])) : null;
            }
            if (CodeTypes.IsStruct(type)) return CilMethod.InsteadOf(called, type);
            (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, called.Assembly);
            CilMethod wanted = called.TypeArguments.Count == 0 ? called : new CilMethod(called.Assembly, called.Handle, called.Context with { OfMethod = [] });
            CilMethod? found = CodeTypes.IsInterface(called.Assembly, called.DeclaringType) ? CilMethod.InsteadOf(assembly, handle, type.Arguments, wanted) : VirtualMethods.On(assembly, handle, type.Arguments, wanted);
            if (found is null || found.IsAbstract) return null;
            return called.TypeArguments.Count == 0 ? found : new CilMethod(found.Assembly, found.Handle, found.Context with { OfMethod = called.TypeArguments });
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>The classes of .NET that most often stand behind some interfaces.</summary>
    private static IEnumerable<CilType> UsualClassesOfNet(CilType on, CilMethod from)
    {
        CodeAssembly core = from.Assembly.Library.Load("System.Private.CoreLib");
        if (on.Kind == CilTypeKind.Generic)
        {
            CilType of = on.Arguments[0];
            switch (on.Element!.Text)
            {
                case "System.Collections.Generic.EqualityComparer`1" or "System.Collections.Generic.IEqualityComparer`1":
                    foreach ((CilType one, _) in UsualComparersOf(of, core, isForOrder: false)) yield return one;
                    break;
                case "System.Collections.Generic.Comparer`1" or "System.Collections.Generic.IComparer`1":
                    foreach ((CilType one, _) in UsualComparersOf(of, core, isForOrder: true)) yield return one;
                    break;
                case "System.Buffers.ArrayPool`1":
                    yield return SharedPoolOf(of, core);
                    break;
                case "System.Collections.Generic.IEnumerable`1" or "System.Collections.Generic.ICollection`1" or "System.Collections.Generic.IList`1"
                    or "System.Collections.Generic.IReadOnlyCollection`1" or "System.Collections.Generic.IReadOnlyList`1":
                    yield return core.Types.GetSZArrayType(of);
                    yield return Made("System.Collections.Generic.List`1", of);
                    break;
                case "System.Collections.Generic.IEnumerator`1":
                    yield return Made("System.SZGenericArrayEnumerator`1", of);
                    yield return Made("System.Collections.Generic.List`1.Enumerator", of);
                    break;
                default:
                    if (IsOwnClass(on)) yield return on;
                    break;
            }
        }
        else if (on.Text == "System.Text.Encoding")
        {
            yield return NamedOfNet(core, "System.Text.UTF8Encoding.UTF8EncodingSealed");
            yield return NamedOfNet(core, "System.Text.UTF8Encoding");
        }
        else if (on.Text is "System.Collections.IEnumerator" or "System.IDisposable")
        {
            // The interface does not say of what. The variables of the method do.
            foreach (CilType variable in VariablesOf(from))
                if (variable is { Kind: CilTypeKind.Generic, Element.Text: "System.Collections.Generic.IEnumerator`1" })
                    foreach (CilType one in UsualClassesOfNet(variable, from)) yield return one;
        }

        // Of a class of .NET that is not abstract there are objects, whatever there is below it.
        static bool IsOwnClass(CilType type)
        {
            (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Element!.Assembly!.Resolve(type.Element.Handle);
            return assembly.IsPartOfDotnet && !CodeTypes.IsStruct(assembly, handle) && (assembly.Metadata.GetTypeDefinition(handle).Attributes & (TypeAttributes.Interface | TypeAttributes.Abstract)) == 0;
        }

        CilType Made(string name, params CilType[] arguments) => NamedOfNet(core, name, arguments);
    }

    private static CilType NamedOfNet(CodeAssembly core, string name, params CilType[] arguments)
    {
        if (!core.TryFindType(name, out TypeDefinitionHandle handle)) throw new NotModeledException($"the type {name}");
        CilType open = CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, handle, (byte)(CodeTypes.IsStruct(core, handle) ? SignatureTypeKind.ValueType : SignatureTypeKind.Class)));
        return arguments.Length == 0 ? open : core.Types.GetGenericInstantiation(open, [.. arguments]);
    }

    /// <summary>The class of <c>ArrayPool&lt;T&gt;.Shared</c>.</summary>
    public static CilType SharedPoolOf(CilType type, CodeAssembly core) => NamedOfNet(core, "System.Buffers.SharedArrayPool`1", type);

    // ---- pools ----------------------------------------------------------------------------

    /// <summary>Takes a length from the stack and puts an array of the shared pool there, whose elements have the type that is noted for the instruction.</summary>
    public const long RentArray = -14;

    private static bool IsRent(CilMethod called) => called.Name == "Rent" && called.Assembly.Name == "System.Private.CoreLib" && called.Assembly.NameOf(called.DeclaringType) == "System.Buffers.SharedArrayPool`1";

    /// <summary>For no elements the pool gives the empty array that everybody has.</summary>
    private void WriteRent(CilMethod rent, CodeOrigin origin, List<CilMethod> around)
    {
        CodeAssembly core = rent.Assembly;
        CilType element = rent.Context.OfType[0];
        if (!core.TryFindType("System.Array", out TypeDefinitionHandle array)) throw new NotModeledException("the type System.Array", origin.Method.Display, origin.Offset);
        CilMethod empty = CilMethod.OfType(core, array).Single(static m => m.Name == "Empty" && m.Signature.ParameterTypes.Length == 0);
        int length = TakeArguments(rent, 0, origin) + 1;
        Write(origin, ILOpCode.Ldloc, length);
        int some = _code.Count;
        Write(origin, ILOpCode.Brtrue, 0);
        PutIn(new CilMethod(core, empty.Handle, new CilContext([], [element])), ILOpCode.Call, origin, around);
        int end = _code.Count;
        Write(origin, ILOpCode.Br, 0);
        _code[some] = _code[some] with { Operand = _next };
        Write(origin, ILOpCode.Ldloc, length);
        _typesAt.Add(_next, element);
        Write(origin, ILOpCode.Ckfinite, RentArray);
        _code[end] = _code[end] with { Operand = _next };
        Write(origin, ILOpCode.Nop, 0);
    }

    // ---- delegates ------------------------------------------------------------------------

    /// <summary>The question whether the delegate on the stack calls exactly the method that is noted for the instruction.</summary>
    public const long AskForCode = -12;

    /// <summary>Takes a delegate from the stack and puts there the object that it calls its method on.</summary>
    public const long TargetOf = -13;

    /// <summary>Writes the call of a delegate as questions for its method. Those that are asked for are all that the assembly gives to delegates of this type.</summary>
    private void CallDelegate(CilMethod invoke, CodeOrigin origin)
    {
        CilType on = TypeOf(invoke);
        int count = invoke.Signature.ParameterTypes.Length, self = _variables.Count, first = self + 1;
        CilMethod[] known = [.. MethodsGivenTo(on, origin).Where(m => m.Signature.ParameterTypes.Length == count && !m.IsOpen && (m.IsStatic || !CodeTypes.IsStruct(m.Assembly, m.DeclaringType)))];
        if (known.Length > MostClasses) throw new NotModeledException("a call of a delegate for which there are many methods", origin.Method.Display, origin.Offset);
        if (known.Length == 0) WithoutClasses ??= new NotModeledException("a call of a delegate", origin.Method.Display, origin.Offset);
        _variables.Add(new MemoryVariable(null, on, false));
        _variables.AddRange(invoke.Signature.ParameterTypes.Select(static p => new MemoryVariable(null, p, false)));
        for (int i = count - 1; i >= 0; i--) Write(origin, ILOpCode.Stloc, first + i);
        Write(origin, ILOpCode.Stloc, self);
        Write(origin, ILOpCode.Ldloc, self);
        Write(origin, ILOpCode.Ckfinite, AskForObject);
        var ways = new List<int>();
        var ends = new List<int>();
        foreach (CilMethod one in known)
        {
            Write(origin, ILOpCode.Ldloc, self);
            _methodsAt.Add(_next, one);
            Write(origin, ILOpCode.Ckfinite, AskForCode);
            ways.Add(_code.Count);
            Write(origin, ILOpCode.Brtrue, 0);
        }
        Write(origin, ILOpCode.Ckfinite, IsLost);
        for (int k = 0; k < known.Length; k++)
        {
            _code[ways[k]] = _code[ways[k]] with { Operand = _next };
            if (!known[k].IsStatic)
            {
                Write(origin, ILOpCode.Ldloc, self);
                _typesAt.Add(_next, TypeOf(known[k]));
                Write(origin, ILOpCode.Ckfinite, TargetOf);
            }
            for (int i = 0; i < count; i++) Write(origin, ILOpCode.Ldloc, first + i);
            _forOneClass.Add(_next);
            _methodsAt.Add(_next, known[k]);
            Write(origin, ILOpCode.Call, 0);
            ends.Add(_code.Count);
            Write(origin, ILOpCode.Br, 0);
        }
        foreach (int jump in ends) _code[jump] = _code[jump] with { Operand = _next };
        Write(origin, ILOpCode.Nop, 0);
    }

    private static List<CilMethod> MethodsGivenTo(CilType type, CodeOrigin origin)
    {
        var assemblies = new HashSet<CodeAssembly> { origin.Method.Assembly };
        AddAssemblies(type, assemblies);
        foreach (CilType argument in origin.Method.Context.OfType.Concat(origin.Method.Context.OfMethod)) AddAssemblies(argument, assemblies);
        var found = new List<CilMethod>();
        foreach (CodeAssembly assembly in assemblies.Where(static a => !a.IsPartOfDotnet).OrderBy(static a => a.Name, StringComparer.Ordinal)) found.AddRange(assembly.Uses.GivenTo(type).Except(found));
        return found;
    }

    /// <summary>The types of the locals of a method.</summary>
    private static CilType[] VariablesOf(CilMethod method)
    {
        StandaloneSignatureHandle signature = method.Assembly.BodyAt(method.Address).LocalSignature;
        return signature.IsNil ? [] : [.. method.Assembly.Metadata.GetStandaloneSignature(signature).DecodeLocalSignature(method.Assembly.Types, method.Context)];
    }

    /// <summary>
    /// The classes that <c>EqualityComparer&lt;T&gt;.Default</c> or <c>Comparer&lt;T&gt;.Default</c> can have, in the order in which <c>ComparerHelpers</c> of .NET asks for them. Of a type that is known this is one. Where something stands
    /// for a type parameter, it can be a different one each time.
    /// </summary>
    /// <returns>Each class, and what the type has to be or to be below for it. The last one has no such condition: it is for all types that no other one is for.</returns>
    public static IReadOnlyList<(CilType Class, CilType? Above)> UsualComparersOf(CilType type, CodeAssembly core, bool isForOrder)
    {
        string kind = isForOrder ? "Comparer`1" : "EqualityComparer`1", space = "System.Collections.Generic.";
        CilType text = core.Types.GetPrimitiveType(PrimitiveTypeCode.String), own = NamedOfNet(core, isForOrder ? "System.IComparable`1" : "System.IEquatable`1", type);
        var all = new List<(CilType, CilType?)>();
        if (!isForOrder && AnyClass.WhenOne(type, text) is { } needed)
        {
            CilType ofTexts = NamedOfNet(core, "System.Collections.Generic.StringEqualityComparer");
            if (needed.Count == 0) return [(ofTexts, null)];
            all.Add((ofTexts, text));
        }
        // An array has none of the two.
        if (type.Kind != CilTypeKind.Array && MemoryTranslator.MayBeBelow(type, own))
        {
            CilType byItself = NamedOfNet(core, space + "Generic" + kind, type);
            if (MemoryTranslator.IsBelow(type, own)) return [.. all, (byItself, null)];
            // `D : B` and `B : IComparable<B>`: by the `in` of the interface, `D` has `IComparable<D>` as well.
            all.Add((byItself, own));
        }
        all.Add((type.Element?.Text == "System.Nullable`1" ? NamedOfNet(core, space + "Nullable" + kind, type.Arguments[0])
            : NamedOfNet(core, space + (type.Kind != CilTypeKind.Primitive && CodeTypes.Underlying(type).Kind == CilTypeKind.Primitive ? "Enum" : "Object") + kind, type), null));
        return all;
    }
}
