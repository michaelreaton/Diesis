// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Frozen;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A call of a virtual method or through an interface runs the method that the class of the object has. The code asks here for one class after the other whether the object is exactly of it, and calls the method of that class. The
/// classes are those that the code of the caller knows: of its assembly, and of those that stand for type parameters, and some usual ones of .NET. For an object of any other class nobody knows what the call does. When the code says where
/// the object comes from, there is no other class: then it is asked only for those that it can have.
/// </remarks>
internal sealed partial class MemoryCode
{
    /// <summary>Of a method that more classes have, as <c>ToString</c>, a model would be a list of classes.</summary>
    private const int MostClasses = 40;

    /// <summary>With more classes than this, a list that is not whole is left out. Nobody knows what runs for the others, however long it is, and each class in it brings all that its method calls.</summary>
    private const int MostOfSome = 8;

    /// <summary>The question whether the object on the stack is exactly of the type that is noted for the instruction.</summary>
    public const long AskForClass = -9;

    /// <summary>The object on the stack is exactly of the type that is noted for the instruction. It was asked before.</summary>
    public const long IsOfThatClass = -18;

    /// <summary>The calls that run only for an object of one class. When such a method has no model, nobody knows what the call does for that class.</summary>
    private readonly HashSet<int> _forOneClass = [];

    public bool IsForOneClass(CilInstruction call) => _forOneClass.Contains(call.Offset);

    private readonly Dictionary<int, CilType> _classes = [];

    /// <summary>The class whose objects run a method, when the call is for no others.</summary>
    public CilType? ClassFor(CilInstruction call) => _classes.GetValueOrDefault(call.Offset);

    private readonly Dictionary<int, CilMethod> _codes = [];

    /// <summary>For a call that runs only when a delegate calls this method, the method.</summary>
    public CilMethod? CodeFor(CilInstruction call) => _codes.GetValueOrDefault(call.Offset);

    private readonly Dictionary<int, AskedFor> _asked = [];

    /// <summary>What the code has asked for before it comes to a call of which the object decides what runs.</summary>
    public AskedFor? AskedBefore(CilInstruction call) => _asked.GetValueOrDefault(call.Offset);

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
        KnownClass[] classes = [.. ClassesFor(called, on, origin)];
        bool isSealed = MemoryTranslator.IsSealed(on) && classes.Length == 1, isAll = isSealed;
        if (!isSealed && (constrained is null ? AllClassesFor(called, origin) : null) is { } all) (classes, isAll) = (all, true);
        else if (!isSealed && ClassesBelow.AllBehind(on) is { Count: > 0 and <= MostClasses } family && WithRuns(called, family) is { } each) (classes, isAll) = (each, true);
        bool isOnlyOne = isAll && classes.Length == 1;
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
            foreach (KnownClass one in isAll ? classes[..^1] : classes)
            {
                Write(origin, ILOpCode.Ldloc, self);
                _typesAt.Add(_next, one.Class);
                Write(origin, ILOpCode.Ckfinite, AskForClass);
                ways.Add(_code.Count);
                Write(origin, ILOpCode.Brtrue, 0);
            }
            if (!isAll)
            {
                Write(origin, ILOpCode.Ldloc, self);
                for (int i = 0; i < count; i++) Write(origin, ILOpCode.Ldloc, first + i);
                _asked.Add(_next, new AskedFor(on, [.. classes.Select(static c => c.Class)], []));
                WriteUnknown(called, ILOpCode.Call, isOfAnyClass: true, origin);
            }
            (isAll ? ways : ends).Add(_code.Count);
            Write(origin, ILOpCode.Br, 0);
        }
        for (int k = 0; k < classes.Length; k++)
        {
            KnownClass one = classes[k];
            if (!isOnlyOne)
            {
                _code[ways[k]] = _code[ways[k]] with { Operand = _next };
                // Any array comes here, and not only one of this class.
                if (!CodeTypes.IsStruct(one.Class) && !one.Class.IsAnyArray)
                {
                    Write(origin, ILOpCode.Ldloc, self);
                    _typesAt.Add(_next, one.Class);
                    Write(origin, ILOpCode.Ckfinite, IsOfThatClass);
                }
            }
            Write(origin, ILOpCode.Ldloc, self);
            if (CodeTypes.IsStruct(one.Class))
            {
                _typesAt.Add(_next, one.Class);
                Write(origin, ILOpCode.Unbox, 0);
            }
            for (int i = 0; i < count; i++) Write(origin, ILOpCode.Ldloc, first + i);
            // Those of .NET that stand here do little, as the usual comparer. Any other method stays a call, so that it is only this class of which nothing is said when it has no model.
            if (IsRent(one.Runs)) WriteRent(one.Runs, origin, around);
            else if (IsUnknown(one.Runs)) WriteUnknown(one.Runs, ILOpCode.Call, isOfAnyClass: false, origin);
            else if (!_hasMeaning(one.Runs) && (isOnlyOne || one.Runs.Assembly.IsPartOfDotnet) && IsSmall(one.Runs, around))
            {
                int before = _code.Count;
                PutIn(one.Runs, ILOpCode.Call, origin, around);
                if (!isSealed)
                {
                    foreach (CilInstruction instruction in _code.Skip(before))
                        if (instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj || instruction is { Operation: ILOpCode.Ckfinite, Operand: IsRefused }) _forOneClass.Add(instruction.Offset);
                }
            }
            else
            {
                if (!isSealed) _forOneClass.Add(_next);
                _classes.Add(_next, one.Class);
                _methodsAt.Add(_next, one.Runs);
                Write(origin, ILOpCode.Call, 0);
            }
            ends.Add(_code.Count);
            Write(origin, ILOpCode.Br, 0);
        }
        foreach (int jump in ends) _code[jump] = _code[jump] with { Operand = _next };
        Write(origin, ILOpCode.Nop, 0);
    }

    /// <summary>All classes that the object of a call can have, when the code says where it comes from and a model can be had of what each of them runs.</summary>
    private static KnownClass[]? AllClassesFor(CilMethod called, CodeOrigin origin)
    {
        ClassesGiven.Answer answer = origin.Method.Assembly.Library.ClassesGiven.On(origin.Method, origin.Offset);
        return !answer.IsKnown || answer.Arguments.Length > 0 || answer.Classes.Length == 0 ? null : WithRuns(called, answer.Classes);
    }

    /// <summary>Each of some classes with the method that it runs. Null when that is not known of one of them.</summary>
    private static KnownClass[]? WithRuns(CilMethod called, IReadOnlyList<CilType> classes)
    {
        var all = new List<KnownClass>();
        foreach (CilType one in classes)
        {
            if (AsSeenBy(called, one) is not { } method || RunBy(method, one) is not { } runs) return null;
            all.Add(new KnownClass(one, runs));
        }
        return [.. WithOneArray(all)];
    }

    /// <summary>
    /// The same with one array for all, and that one behind the other classes. What runs does not depend on which array it is, see <see cref="FindRunByArray"/>, so a call asks whether the object is an array at all. Then a <c>uint[]</c> that stands
    /// behind <c>int[]</c> is none of which nobody knows what it does. Who knows that an object is of one of the other classes does not have to know that this one is no array.
    /// </summary>
    private static IEnumerable<KnownClass> WithOneArray(List<KnownClass> classes)
        => classes.Where(static c => !c.Class.IsAnyArray).Concat(classes.Where(static c => c.Class.IsAnyArray).Take(1));

    /// <summary>The classes that an object behind a type can have, as far as the code knows them, with the method of each.</summary>
    private List<KnownClass> ClassesFor(CilMethod called, CilType on, CodeOrigin origin)
    {
        var found = new List<KnownClass>();
        var seen = new HashSet<CilType>(CodeLibrary.ByHome);
        // Those that come there from the one who uses the method, however many they are.
        int least = int.MaxValue;
        foreach (CilType one in Arrivals?.At(Method, origin)?.Classes ?? []) Try(one, isShown: true);
        least = found.Count;
        if (MemoryTranslator.IsSealed(on))
        {
            Try(on);
            return found;
        }
        foreach (CilType one in UsualClassesOfNet(on, origin.Method)) Try(one);
        // It is for objects of any class, and an interface that only takes objects of a class can stand for one that takes any.
        if (on is { Kind: CilTypeKind.Generic, Element.Text: "System.Collections.Generic.IEqualityComparer`1", Arguments: [{ } of] } 
            && !CodeTypes.IsStruct(of) && (of.Kind is CilTypeKind.Named or CilTypeKind.Generic or CilTypeKind.Array || of.Is(PrimitiveTypeCode.Object) || of.Is(PrimitiveTypeCode.String)))
        {
            CodeAssembly core = origin.Method.Assembly.Library.Load("System.Private.CoreLib");
            CilType byReference = NamedOfNet(core, "System.Collections.Generic.ReferenceEqualityComparer");
            if (RunBy(new CilMethod(called.Assembly, called.Handle, called.Context with { OfType = [core.Types.GetPrimitiveType(PrimitiveTypeCode.Object)] }), byReference) is { } runs && !IsUnknown(runs) && seen.Add(byReference)) found.Add(new KnownClass(byReference, runs));
        }
        var assemblies = new HashSet<CodeAssembly> { origin.Method.Assembly, called.Assembly };
        AddAssemblies(on, assemblies);
        foreach (CilType argument in origin.Method.Context.OfType.Concat(origin.Method.Context.OfMethod)) AddAssemblies(argument, assemblies);
        foreach (CodeAssembly assembly in assemblies.Where(static a => !a.IsPartOfDotnet).OrderBy(static a => a.Name, StringComparer.Ordinal))
            foreach (CilType one in assembly.Classes.Behind(on)) if (!IsHiddenFrom(origin.Method, one) && assembly.Library.Origins.CanBeAt(origin.Method, origin.Offset, one)) Try(one);
        // And those of which the code shows that they come there, wherever they are declared.
        ClassesGiven.Answer shown = ShownAt(origin);
        if (found.Count + shown.Classes.Length <= MostClasses && (shown.IsKnown || shown.Classes.Length <= MostOfSome)) foreach (CilType one in shown.Classes) Try(one, isShown: true);
        return [.. WithOneArray(found.Count > MostClasses ? found[..least] : found)];

        void Try(CilType one, bool isShown = false)
        {
            // Of a class whose method nobody knows, there is no more to say than of any other, unless it is known that it comes here.
            if (found.Exists(c => CodeLibrary.IsOne(c.Class, one)) || (!seen.Add(one) && !isShown) || AsSeenBy(called, one) is not { } method || RunBy(method, one) is not { } runs || (!isShown && !IsRent(runs) && IsUnknown(runs))) return;
            if (found.Count > MostClasses && found.Count >= least) return;
            found.Add(new KnownClass(one, runs));
        }
    }

    /// <summary>
    /// Whether a method cannot name a class: the compiler has written it, as that for an iterator or a lambda, or it is private in another one. Only the code around it makes objects of it. Where one of these comes to a call, a model for this use
    /// asks for it. There can be very many of them in an assembly, and to ask for all where an object comes from outside would say no more than that it is unknown.
    /// </summary>
    private static bool IsHiddenFrom(CilMethod method, CilType type)
    {
        (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, type.Assembly ?? type.Element!.Assembly!);
        for (TypeDefinition one = assembly.Metadata.GetTypeDefinition(handle); ; one = assembly.Metadata.GetTypeDefinition(one.GetDeclaringType()))
        {
            if (assembly.Metadata.GetString(one.Name).StartsWith('<')) return true;
            if (one.GetDeclaringType().IsNil) return false;
            if ((one.Attributes & TypeAttributes.VisibilityMask) == TypeAttributes.NestedPrivate && !(method.Assembly == assembly && IsIn(one.GetDeclaringType()))) return true;
        }

        bool IsIn(TypeDefinitionHandle around)
        {
            for (TypeDefinitionHandle one = method.DeclaringType; !one.IsNil; one = assembly.Metadata.GetTypeDefinition(one).GetDeclaringType()) if (one == around) return true;
            return false;
        }
    }

    /// <summary>What the code says of the object of a call, also when it can be one of which it says nothing.</summary>
    private static ClassesGiven.Answer ShownAt(CodeOrigin origin) => origin.Method.Assembly.Library.Origins.On(origin.Method, origin.Offset);

    /// <summary>The method with the types that the class itself writes. A class with <c>IComparer&lt;string&gt;</c> can stand behind <c>IComparer&lt;T&gt;</c>, and then runs its method for that. One that has the interface in two ways is left out.</summary>
    public static CilMethod? AsSeenBy(CilMethod called, CilType one)
    {
        if (called.Context.OfType.Count == 0 || one.IsAnyArray || (!AnyClass.IsIn(called) && !AnyClass.IsIn(one))) return called;
        CilType[] ways = [.. MemoryTranslator.ThatFit(one, TypeOf(called)).Distinct(CodeLibrary.ByHome)];
        return ways is [var only] ? new CilMethod(called.Assembly, called.Handle, called.Context with { OfType = only.Arguments }) : null;
    }

    /// <summary>What a virtual call runs that was written as one of any class, when the class of the object has become known on the way to it.</summary>
    /// <param name="call">The call.</param>
    /// <param name="called">The method that it names.</param>
    /// <param name="exact">The class of the object.</param>
    public CilMethod? RunsFor(CilInstruction call, CilMethod called, CilType exact)
        => _unknown[call.Offset].IsOfAnyClass && !called.IsStatic && (exact.Kind is CilTypeKind.Named or CilTypeKind.Generic or CilTypeKind.Primitive || exact.IsAnyArray) && !CodeTypes.IsDelegate(called.Assembly, called.DeclaringType)
            && AsSeenBy(called, exact) is { } method && RunBy(method, exact) is { } runs && !IsRent(runs) ? runs : null;

    /// <summary>The method that runs when a virtual one is called on an object of exactly this class. Null when nobody knows what it does.</summary>
    public CilMethod? MethodFor(CilMethod called, CilType exact) => AsSeenBy(called, exact) is { } method && RunBy(method, exact) is { } runs && !IsRent(runs) && !IsUnknown(runs) ? runs : null;

    private static void AddAssemblies(CilType type, HashSet<CodeAssembly> assemblies)
    {
        if (type.Kind == CilTypeKind.Named && type.Assembly is { } from) assemblies.Add(from.Resolve(type.Handle).Assembly);
        if (type.Element is { } element) AddAssemblies(element, assemblies);
        foreach (CilType argument in type.Arguments) AddAssemblies(argument, assemblies);
    }

    /// <summary>The method that an object of exactly this type runs. Null when that is not known.</summary>
    public static CilMethod? RunBy(CilMethod called, CilType type)
    {
        CodeLibrary library = called.Assembly.Library;
        if (!library.RunBy.TryGetValue(called, out Dictionary<CilType, CilMethod?>? all)) library.RunBy.Add(called, all = new(CodeLibrary.ByHome));
        if (!all.TryGetValue(type, out CilMethod? known)) all.Add(type, known = FindRunBy(called, type));
        return known;
    }

    /// <summary>
    /// The method that runs for each delegate when this one of <c>System.Delegate</c> is called. Before .NET 11 some of them are virtual, and <c>System.MulticastDelegate</c> has the last word on them. .NET loads no other class directly below
    /// <c>Delegate</c>. Null for any other method.
    /// </summary>
    public static CilMethod? OfEachDelegate(CilMethod called)
        => called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Delegate", IsOverridable: true } && RunBy(called, NamedOfNet(called.Assembly, "System.MulticastDelegate")) is { IsFinal: true } last ? last : null;

    private static CilMethod? FindRunBy(CilMethod called, CilType type)
    {
        try
        {
            if (type.IsAnyArray) return FindRunByArray(called);
            if (CodeTypes.IsStruct(type)) return CilMethod.InsteadOf(called, type);
            (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, called.Assembly);
            CilMethod wanted = called.TypeArguments.Count == 0 ? called : new CilMethod(called.Assembly, called.Handle, called.Context with { OfMethod = [] });
            CilMethod? found = CodeTypes.IsInterface(called.Assembly, called.DeclaringType) ? CilMethod.InsteadOf(assembly, handle, type.Arguments, wanted) ?? CilMethod.OfInterfaceFor(wanted, type) : VirtualMethods.On(assembly, handle, type.Arguments, wanted);
            if (found is null || found.IsAbstract) return null;
            return called.TypeArguments.Count == 0 ? found : new CilMethod(found.Assembly, found.Handle, found.Context with { OfMethod = called.TypeArguments });
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>
    /// The method that an array runs for one of an interface. For <c>IList&lt;T&gt;</c> and what is above it, .NET keeps the code in a class of its own, and runs it for the <c>T</c> of the interface: behind <c>IList&lt;object&gt;</c> a <c>string[]</c> is
    /// asked for any object, and refuses to store one that is no text. What an array has for the interfaces without a type argument is in <see cref="Array"/>, as for an array with more than one dimension.
    /// </summary>
    private static CilMethod? FindRunByArray(CilMethod called)
    {
        CodeAssembly core = called.Assembly;
        if (core.Name != "System.Private.CoreLib" || !CodeTypes.IsInterface(core, called.DeclaringType)) return null;
        if (called.Context.OfType is [var of])
        {
            if (!s_ofArrays.Contains(core.NameOf(called.DeclaringType)) || !core.TryFindType("System.SZArrayHelper", out TypeDefinitionHandle helper)) return null;
            CilMethod[] alike = [.. CilMethod.OfType(core, helper).Where(m => m.Name == called.Name && m.Signature.ParameterTypes.Length == called.Signature.ParameterTypes.Length)];
            return alike is [var only] ? new CilMethod(only.Assembly, only.Handle, new CilContext([], [of])) : null;
        }
        return called.Context.OfType.Count == 0 && called.TypeArguments.Count == 0 && core.TryFindType("System.Array", out TypeDefinitionHandle array) && CilMethod.InsteadOf(core, array, [], called) is { IsAbstract: false } found ? found : null;
    }

    /// <summary>The interfaces with a type argument that an array has.</summary>
    private static readonly FrozenSet<string> s_ofArrays = ["System.Collections.Generic.IEnumerable`1", "System.Collections.Generic.ICollection`1", "System.Collections.Generic.IList`1", "System.Collections.Generic.IReadOnlyCollection`1", "System.Collections.Generic.IReadOnlyList`1"];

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
        else if (on.Text is "System.Type" or "System.Reflection.TypeInfo" or "System.Reflection.MemberInfo")
        {
            yield return NamedOfNet(core, "System.RuntimeType");
        }
        else if (on.Is(PrimitiveTypeCode.Object))
        {
            // To print or to compare something of which nobody says the type is most often to do so with a text.
            yield return core.Types.GetPrimitiveType(PrimitiveTypeCode.String);
        }
        else if (on.Text is "System.Globalization.CultureInfo" or "System.IFormatProvider")
        {
            yield return NamedOfNet(core, "System.Globalization.CultureInfo");
            if (on.Text != "System.IFormatProvider") yield break;
            yield return NamedOfNet(core, "System.Globalization.NumberFormatInfo");
            yield return NamedOfNet(core, "System.Globalization.DateTimeFormatInfo");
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
        CilType open = CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, handle, 0));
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

    /// <summary>
    /// Writes a new delegate of a virtual method as questions for the class of its object. For one that is asked for it has the method of this class, so that its calls can ask for that. For any other nobody knows which method it has.
    /// </summary>
    /// <param name="method">The method with the code.</param>
    /// <param name="load">The <c>ldvirtftn</c>, which takes the object from the stack. It stands there twice.</param>
    /// <param name="making">The <c>newobj</c> behind it.</param>
    /// <returns>Whether it is written. It is not when there is no class to ask for.</returns>
    private bool WriteVirtualDelegate(CilMethod method, CilInstruction load, CilInstruction making)
    {
        CilMethod called = CilMethod.Resolve(method.Assembly, CilStack.TokenOf(load), method.Context), constructor = CilMethod.Resolve(method.Assembly, CilStack.TokenOf(making), method.Context);
        if (!called.IsOverridable || !CodeTypes.IsDelegate(constructor.Assembly, constructor.DeclaringType)) return false;
        CodeOrigin origin = new(method, load.Offset), made = new(method, making.Offset);
        CilType on = TypeOf(called);
        List<KnownClass> classes = ClassesFor(called, on, origin);
        if (classes.Count == 0) return false;
        int self = _variables.Count;
        _variables.Add(new MemoryVariable(null, on, false));
        Write(origin, ILOpCode.Stloc, self);
        Write(origin, ILOpCode.Ldloc, self);
        Write(origin, ILOpCode.Ckfinite, AskForObject);
        var ways = new List<int>();
        var ends = new List<int>();
        foreach (KnownClass one in classes)
        {
            Write(origin, ILOpCode.Ldloc, self);
            _typesAt.Add(_next, one.Class);
            Write(origin, ILOpCode.Ckfinite, AskForClass);
            ways.Add(_code.Count);
            Write(origin, ILOpCode.Brtrue, 0);
        }
        Write(origin, ILOpCode.Ldloc, self);
        _asked.Add(_next, new AskedFor(on, [.. classes.Select(static c => c.Class)], []));
        Write(origin, ILOpCode.Ldvirtftn, load.Operand);
        New();
        for (int k = 0; k < classes.Count; k++)
        {
            _code[ways[k]] = _code[ways[k]] with { Operand = _next };
            if (!CodeTypes.IsStruct(classes[k].Class) && !classes[k].Class.IsAnyArray)
            {
                Write(origin, ILOpCode.Ldloc, self);
                _typesAt.Add(_next, classes[k].Class);
                Write(origin, ILOpCode.Ckfinite, IsOfThatClass);
            }
            _methodsAt.Add(_next, classes[k].Runs);
            Write(origin, ILOpCode.Ldftn, 0);
            New();
        }
        foreach (int jump in ends) _code[jump] = _code[jump] with { Operand = _next };
        Write(origin, ILOpCode.Nop, 0);
        return true;

        void New()
        {
            _methodsAt.Add(_next, constructor);
            Write(made, ILOpCode.Newobj, making.Operand);
            ends.Add(_code.Count);
            Write(origin, ILOpCode.Br, 0);
        }
    }

    /// <summary>The question whether the delegate on the stack calls exactly the method that is noted for the instruction.</summary>
    public const long AskForCode = -12;

    /// <summary>Takes a delegate from the stack and puts there the object that it calls its method on.</summary>
    public const long TargetOf = -13;

    /// <summary>Writes the call of a delegate as questions for its method. Those that are asked for are all that the assembly gives to delegates of this type.</summary>
    private void CallDelegate(CilMethod invoke, CodeOrigin origin)
    {
        CilType on = TypeOf(invoke);
        int count = invoke.Signature.ParameterTypes.Length, self = _variables.Count, first = self + 1;
        ClassesGiven.Answer answer = origin.Method.Assembly.Library.ClassesGiven.On(origin.Method, origin.Offset);
        // All that it can call, when the code says where it comes from.
        CilMethod[] codes = [.. answer.Codes.Where(Fits)];
        bool isAll = answer is { IsKnown: true, Arguments.Length: 0 } && codes.Length is > 0 and <= MostClasses && codes.All(IsReadable);
        CilMethod[] known = isAll ? codes : [.. MethodsGivenTo(on, origin).Union(ShownAt(origin).Codes).Where(Fits).Where(IsReadable)];
        CilMethod[] comers = [.. (Arrivals?.At(Method, origin)?.Codes ?? []).Where(Fits).Where(IsReadable)];
        if (!isAll) known = [.. comers.Union(known)];
        if (known.Length > MostClasses) known = comers.Length > MostClasses ? [] : comers;
        _variables.Add(new MemoryVariable(null, on, false));
        _variables.AddRange(invoke.Signature.ParameterTypes.Select(static p => new MemoryVariable(null, p, false)));
        for (int i = count - 1; i >= 0; i--) Write(origin, ILOpCode.Stloc, first + i);
        Write(origin, ILOpCode.Stloc, self);
        Write(origin, ILOpCode.Ldloc, self);
        Write(origin, ILOpCode.Ckfinite, AskForObject);
        var ways = new List<int>();
        var ends = new List<int>();
        foreach (CilMethod one in isAll ? known[..^1] : known)
        {
            Write(origin, ILOpCode.Ldloc, self);
            _methodsAt.Add(_next, one);
            Write(origin, ILOpCode.Ckfinite, AskForCode);
            ways.Add(_code.Count);
            Write(origin, ILOpCode.Brtrue, 0);
        }
        if (!isAll)
        {
            Write(origin, ILOpCode.Ldloc, self);
            for (int i = 0; i < count; i++) Write(origin, ILOpCode.Ldloc, first + i);
            _asked.Add(_next, new AskedFor(on, [], known));
            WriteUnknown(invoke, ILOpCode.Call, isOfAnyClass: true, origin);
        }
        (isAll ? ways : ends).Add(_code.Count);
        Write(origin, ILOpCode.Br, 0);
        for (int k = 0; k < known.Length; k++)
        {
            _code[ways[k]] = _code[ways[k]] with { Operand = _next };
            if (!known[k].IsStatic || HasFirstArgument(known[k], count))
            {
                CilType target = known[k].IsStatic ? known[k].Signature.ParameterTypes[0] : TypeOf(known[k]);
                bool isStruct = CodeTypes.IsStruct(target);
                Write(origin, ILOpCode.Ldloc, self);
                _typesAt.Add(_next, isStruct ? origin.Method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object) : target);
                Write(origin, ILOpCode.Ckfinite, TargetOf);
                if (isStruct)
                {
                    // A delegate has a struct in an object, and the method works on what is in there.
                    _typesAt.Add(_next, target);
                    Write(origin, ILOpCode.Unbox, 0);
                }
            }
            for (int i = 0; i < count; i++) Write(origin, ILOpCode.Ldloc, first + i);
            _forOneClass.Add(_next);
            _codes.Add(_next, known[k]);
            _methodsAt.Add(_next, known[k]);
            Write(origin, ILOpCode.Call, 0);
            ends.Add(_code.Count);
            Write(origin, ILOpCode.Br, 0);
        }
        foreach (int jump in ends) _code[jump] = _code[jump] with { Operand = _next };
        Write(origin, ILOpCode.Nop, 0);

        // What is written into a field is known for a generic type with all its type arguments together. A delegate for objects never has a method for structs, nor the other way round.
        bool Fits(CilMethod method) => method.Signature.ParameterTypes.Length != count
            || method.Signature.ParameterTypes.Append(method.Signature.ReturnType).Zip(invoke.Signature.ParameterTypes.Append(invoke.Signature.ReturnType)).All(static p => !IsOneAnObject(p.First, p.Second));

        bool IsReadable(CilMethod method) => (method.Signature.ParameterTypes.Length == count || HasFirstArgument(method, count)) && !method.IsOpen && !GrowingTypes.Grows(Method, method);
    }

    /// <summary>Whether one of two types is for objects, and the other for numbers or structs.</summary>
    private static bool IsOneAnObject(CilType a, CilType b) => (CodeTypes.IsStruct(a) && IsForObjects(b)) || (CodeTypes.IsStruct(b) && IsForObjects(a));

    private static bool IsForObjects(CilType type) => !CodeTypes.IsStruct(type) && !type.IsPlace && !type.Is(PrimitiveTypeCode.Void) && type.Text != CilTypeReader.FunctionPointer && !type.Text.EndsWith('*');

    /// <summary>How many parameters the calls of a delegate have.</summary>
    /// <param name="constructor">The constructor of its type.</param>
    /// <returns>Null when the file with the type is not there, and nobody calls one.</returns>
    public static int? ParametersOfDelegate(CilMethod constructor) => CilMethod.OfType(constructor.Assembly, constructor.DeclaringType).SingleOrDefault(static m => m.Name == "Invoke")?.Signature.ParameterTypes.Length;

    /// <summary>Whether a delegate that is called with so many arguments has the first one of a static method itself, as C# makes it of an extension method. This has to be an object.</summary>
    public static bool HasFirstArgument(CilMethod method, int count)
        => method.IsStatic && method.Signature.ParameterTypes is [var first, ..] all && all.Length == count + 1 && !first.IsPlace && !first.Text.EndsWith('*') && !CodeTypes.IsStruct(first);

    private static List<CilMethod> MethodsGivenTo(CilType type, CodeOrigin origin)
    {
        var assemblies = new HashSet<CodeAssembly> { origin.Method.Assembly };
        AddAssemblies(type, assemblies);
        foreach (CilType argument in origin.Method.Context.OfType.Concat(origin.Method.Context.OfMethod)) AddAssemblies(argument, assemblies);
        var found = new List<CilMethod>();
        foreach (CodeAssembly assembly in assemblies.Where(static a => !a.IsPartOfDotnet).OrderBy(static a => a.Name, StringComparer.Ordinal)) found.AddRange(assembly.Uses.GivenTo(type).Where(static m => m.Name[0] != '<').Except(found));
        return found;
    }

    /// <summary>The types of the locals of a method.</summary>
    public static CilType[] VariablesOf(CilMethod method)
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
        // Nobody knows whether it is an enum.
        if (MissingLibrary.Has(type) && CodeTypes.IsStruct(type)) all.Add((NamedOfNet(core, space + "Enum" + kind, type), NamedOfNet(core, "System.Enum")));
        all.Add((type.Element?.Text == "System.Nullable`1" ? NamedOfNet(core, space + "Nullable" + kind, type.Arguments[0])
            : NamedOfNet(core, space + (type.Kind != CilTypeKind.Primitive && CodeTypes.Underlying(type).Kind == CilTypeKind.Primitive ? "Enum" : "Object") + kind, type), null));
        return all;
    }
}
