// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Threading;
using System.Threading.Tasks;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

namespace Diesis.Proving;

internal enum BirthKind
{
    /// <summary>The object comes from somewhere else: a call gives it, or the caller, or a list, or a field that others write to. Its class can be each one below the type by which the code knows it.</summary>
    Elsewhere,

    /// <summary>The code that is read makes it. So its class is known.</summary>
    Made,

    /// <summary>.NET makes it, of one of its own classes. See <see cref="ObjectsOfDotnet"/>.</summary>
    OfDotnet,

    /// <summary>It is in a field. What can be there is asked when the code that writes to the field is read.</summary>
    Kept,
}

/// <summary>Where an object can come from that the code has at some place. Two of them are one when they say the same.</summary>
internal readonly struct Birth : IEquatable<Birth>
{
    private readonly string _key;

    private Birth(BirthKind kind, CilType? type, FieldDefinitionHandle field, int? at, CilMethod? method = null)
    {
        (Kind, Type, Field, At, Method) = (kind, type, field, at, method);
        try
        {
            _key = type?.Key ?? "";
            if (method is not null) _key += $" runs {MetadataTokens.GetRowNumber(method.Handle)} of {method.Assembly.Name} for {CilContext.KeyOf(method.Context.OfType)} and {CilContext.KeyOf(method.TypeArguments)}";
        }
        catch (NotModeledException)
        {
            // Nobody can tell this type from another one, so nothing is known.
            (Kind, Type, Field, At, Method, _key) = (BirthKind.Elsewhere, null, default, null, null, "");
        }
    }

    public BirthKind Kind { get; }

    /// <summary>The class of an object that the code makes. Otherwise the type by which the code knows the object, or null when it says none.</summary>
    public CilType? Type { get; }

    public FieldDefinitionHandle Field { get; }

    /// <summary>For an array that only the variables of one method have: the instruction that makes it.</summary>
    public int? At { get; }

    /// <summary>For a delegate that the code makes: the method that it runs, where that is certain.</summary>
    public CilMethod? Method { get; }

    /// <summary>An object of which nothing is known.</summary>
    public static readonly Births Unknown = [new Birth(BirthKind.Elsewhere, null, default, null)];

    /// <summary>An object of some class of .NET.</summary>
    public static readonly Birth OfDotnet = new(BirthKind.OfDotnet, null, default, null);

    public static Birth Elsewhere(CilType? type) => new(BirthKind.Elsewhere, type, default, null);

    public static Birth Made(CilType type, int? at = null) => new(BirthKind.Made, type, default, at);

    /// <summary>The address of a method, of which a delegate can be made.</summary>
    public static Birth AddressOf(CilMethod method) => new(BirthKind.Elsewhere, null, default, null, method);

    public static Birth Delegate(CilType type, CilMethod? runs) => new(BirthKind.Made, type, default, null, runs);

    public static Birth Kept(FieldDefinitionHandle field, CilType type) => new(BirthKind.Kept, type, field, null);

    /// <summary>A text that no birth has that says something else.</summary>
    public string Key => $"{Kind} {MetadataTokens.GetRowNumber(Field)} {At} {_key}";

    public bool Equals(Birth other) => Kind == other.Kind && Field == other.Field && At == other.At && _key == other._key;

    public override bool Equals(object? obj) => obj is Birth other && Equals(other);

    public override int GetHashCode() => HashCode.Combine(Kind, Field, At, _key);
}

/// <summary>What a method does with objects.</summary>
/// <param name="calls">By the offset of an instruction that calls something: what it hands over, <c>this</c> first. An instruction that control never comes to is not there.</param>
/// <param name="result">What the method gives.</param>
/// <param name="kept">What it puts into the fields of its own assembly.</param>
/// <param name="made">The objects that it makes.</param>
internal sealed class MethodObjects(Dictionary<int, Births[]> calls, Births result, Dictionary<FieldDefinitionHandle, Births> kept, Births made)
{
    public IReadOnlyDictionary<int, Births[]> Calls => calls;

    public Births Result => result;

    public IReadOnlyDictionary<FieldDefinitionHandle, Births> Kept => kept;

    public Births Made => made;
}

/// <summary>
/// Of which classes the objects can be that the code of an assembly calls something of. A class is known only where the code that is read shows that the object was made with it. Everything else is unknown, whatever it is
/// that nobody thought of.
/// </summary>
/// <remarks>
/// An object goes its way through variables, through the calls of methods of the same assembly that no other one can stand for, and through the fields that only this assembly writes to. An array that only one method has
/// keeps what the method puts there. What goes into anything else, such as a list, comes out of it as unknown.
/// </remarks>
internal sealed partial class ObjectsInCode(CodeAssembly assembly, MethodsOfObjects program)
{
    private readonly Dictionary<string, (MethodObjects? Objects, NotModeledException? Problem)> _read = [];
    private readonly Dictionary<FieldDefinitionHandle, Births?> _kept = [];
    private readonly Dictionary<MethodDefinitionHandle, int> _circles = [];

    /// <summary>What the tokens of the assembly say where no type parameter stands for another type. Most of the code is such.</summary>
    private readonly Dictionary<EntityHandle, (CilType? Owner, CilType Gives, MethodSignature<CilType> Signature)> _signatures = [];
    private readonly Dictionary<EntityHandle, CilType> _types = [];
    private readonly Dictionary<EntityHandle, CilMethod> _called = [];

    private readonly Dictionary<CilType, (Births Elsewhere, bool IsFollowed)> _births = new(ReferenceEqualityComparer.Instance);

    /// <summary>An object of a type that comes from elsewhere, and whether anybody asks for it. Both are asked for the same type many times.</summary>
    private (Births Elsewhere, bool IsFollowed) OfType(CilType type)
    {
        if (!_births.TryGetValue(type, out (Births, bool) known)) _births.Add(type, known = ([Birth.Elsewhere(type)], IsFollowed(type)));
        return known;
    }

    /// <summary>What a method does with objects.</summary>
    /// <param name="method">A method of the assembly that has code.</param>
    /// <param name="given">What it is called with, <c>this</c> first. Null when nobody knows the caller.</param>
    /// <exception cref="NotModeledException">Its code cannot be followed.</exception>
    public MethodObjects In(CilMethod method, IReadOnlyList<Births>? given)
    {
        Births[] begins = BeginOf(method, given);
        string key = KeyOf(method, begins);
        if (!_read.TryGetValue(key, out (MethodObjects? Objects, NotModeledException? Problem) known))
        {
            if (!IsReadWith(method, begins, key)) return method.Context == CilContext.None ? In(method, null) : throw new NotModeledException("a method that is called for very many types", method.Display);
            try
            {
                known.Objects = Read(method, begins);
            }
            catch (NotModeledException problem)
            {
                known.Problem = problem;
            }
            catch (BadImageFormatException problem)
            {
                known.Problem = new NotModeledException($"a damaged method: {problem.Message}", method.Display);
            }
            _read.Add(key, known);
        }
        return known.Objects ?? throw new NotModeledException(known.Problem!.Construct, known.Problem.Method, known.Problem.Offset);
    }

    /// <summary>
    /// Whether a method is read once more for what it is called with. A helper that calls the next one with every pair of its own arguments, and that one again, would be read as often as there are ways to put them together. No
    /// code that a person writes comes near to the limit.
    /// </summary>
    /// <param name="method">A method of the assembly.</param>
    /// <param name="given">What it is called with, <c>this</c> first. Null when nobody knows the caller.</param>
    public bool IsReadWith(CilMethod method, IReadOnlyList<Births>? given)
    {
        Births[] begins = BeginOf(method, given);
        return IsReadWith(method, begins, KeyOf(method, begins));
    }

    private bool IsReadWith(CilMethod method, Births[] begins, string key)
    {
        if (_combined.Contains(key)) return true;
        // One argument with one object is none of these ways: there are only as many as the code has objects.
        Births[] unknown = BeginOf(method, null);
        Births[] told = [.. begins.Where((b, i) => !b.SetEquals(unknown[i]))];
        if (method.Context == CilContext.None && (told is [] || told is [{ Count: 1 }])) return true;
        int count = _combinations.GetValueOrDefault(method.Handle);
        if (count == MostCombinations) return false;
        _combinations[method.Handle] = count + 1;
        return _combined.Add(key);
    }

    private const int MostCombinations = 1000;

    private readonly HashSet<string> _combined = [];
    private readonly Dictionary<MethodDefinitionHandle, int> _combinations = [];

    /// <summary>Goes through a method, and for that through what it calls. Code can go through thousands of methods in this way. When the thread has no more room, another one goes on.</summary>
    private MethodObjects Read(CilMethod method, Births[] begins) => RuntimeHelpers.TryEnsureSufficientExecutionStack() ? new Walk(this, method, begins).Run()
        : Task.Factory.StartNew(() => new Walk(this, method, begins).Run(), CancellationToken.None, TaskCreationOptions.LongRunning, TaskScheduler.Default).GetAwaiter().GetResult();

    /// <summary>A text for a call of a method with some objects. What does not tell one call from another is not in it.</summary>
    public static string KeyOf(CilMethod method, IReadOnlyList<Births>? given) => KeyOf(method, BeginOf(method, given));

    private static string KeyOf(CilMethod method, Births[] begins)
    {
        string types;
        try
        {
            types = method.Context == CilContext.None ? "" : $"{CilContext.KeyOf(method.Context.OfType)} and {CilContext.KeyOf(method.TypeArguments)}";
        }
        catch (NotModeledException)
        {
            // Nobody can tell which types these are. So it is like no other call.
            types = Guid.NewGuid().ToString();
        }
        return $"{MetadataTokens.GetRowNumber(method.Handle)} {types} {string.Join(", ", begins.Select(static b => string.Join(" or ", b.Select(static o => o.Key).Order(StringComparer.Ordinal))))}";
    }

    /// <summary>What the arguments of a method have when it begins. Where the type says all that there is to know, nothing else is asked.</summary>
    private static Births[] BeginOf(CilMethod method, IReadOnlyList<Births>? given)
    {
        int ofObject = method.IsStatic ? 0 : 1;
        var begins = new Births[method.Signature.ParameterTypes.Length + ofObject];
        for (int i = 0; i < begins.Length; i++)
        {
            CilType type = i < ofObject ? TypeOfThis(method) : Plain(method.Signature.ParameterTypes[i - ofObject]);
            begins[i] = given is null || !IsFollowed(type) ? [Birth.Elsewhere(type)] : As(given[i], type);
        }
        return begins;
    }

    /// <summary>What a method is given is of the type that the method names for it, also when the caller knows it by another one.</summary>
    private static Births As(Births given, CilType type)
        => given.All(o => o.Kind != BirthKind.Elsewhere || IsKnownAs(o, type)) ? given : [.. given.Select(o => o.Kind != BirthKind.Elsewhere || IsKnownAs(o, type) ? o : Birth.Elsewhere(type))];

    private static bool IsKnownAs(Birth one, CilType type) => one.Type is { } known && TypesAbove.IsAtOrBelow(known, type);

    private static CilType TypeOfThis(CilMethod method)
    {
        CodeAssembly home = method.Assembly;
        CilType named = home.Types.GetTypeFromDefinition(home.Metadata, method.DeclaringType, 0);
        int count = home.Metadata.GetTypeDefinition(method.DeclaringType).GetGenericParameters().Count;
        if (count > 0) named = home.Types.GetGenericInstantiation(named, [.. Enumerable.Range(0, count).Select(i => home.Types.GetGenericTypeParameter(method.Context, i))]);
        return CodeTypes.IsStruct(home, method.DeclaringType) ? home.Types.GetByReferenceType(named) : named;
    }

    /// <summary>A type without the marks that a signature has for the compiler, such as that of <c>volatile</c>.</summary>
    private static CilType Plain(CilType type)
    {
        while (type is { Modifier: not null, Element: { } marked, IsPlace: false }) type = marked;
        return type;
    }

    /// <summary>Whether a variable of some type has a reference to an object, and not a struct, a number or an address.</summary>
    private static bool IsObject(CilType type) => type.Kind switch
    {
        CilTypeKind.Primitive => type.Primitive is PrimitiveTypeCode.Object or PrimitiveTypeCode.String,
        CilTypeKind.Named or CilTypeKind.Generic => !(type.Element ?? type).IsValueType,
        CilTypeKind.Array => true,
        // A type parameter can be any type.
        _ => !type.IsPlace,
    };

    /// <summary>Whether it makes a difference which object there is for a type: it has classes below it. An array knows the type of what is in it.</summary>
    public static bool IsTold(CilType type)
    {
        if (!IsObject(type) || type.Kind == CilTypeKind.Array || type.Dimensions > 0) return false;
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return !type.Is(PrimitiveTypeCode.String);
        try
        {
            (CodeAssembly home, TypeDefinitionHandle found) = CilMethod.DefinitionOf(type, (type.Element ?? type).Assembly!);
            return (home.Metadata.GetTypeDefinition(found).Attributes & TypeAttributes.Sealed) == 0 && !CodeTypes.IsStruct(home, found);
        }
        catch (NotModeledException)
        {
            return true;
        }
    }

    /// <summary>Whether it makes a difference where an object of a type comes from: there are classes below the type, or it is a delegate and can run this method or that one.</summary>
    private static bool IsFollowed(CilType type) => IsTold(type) || IsDelegate(type);

    public static bool IsDelegate(CilType type)
    {
        try
        {
            return CodeTypes.IsDelegate(type);
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>Whether a type is a struct, a number or an enum. Null when nobody can tell: for a type parameter, or when a library is missing.</summary>
    public static bool? IsValue(CilType type)
    {
        if (type.Kind == CilTypeKind.Primitive) return !(type.Is(PrimitiveTypeCode.Object) || type.Is(PrimitiveTypeCode.String));
        if (type.Kind == CilTypeKind.Array || type.Dimensions > 0) return false;
        if (type.Kind == CilTypeKind.Other) return null;
        try
        {
            CilType named = CodeTypes.AsInSignature(type.Element ?? type);
            return named.Kind == CilTypeKind.Primitive ? IsValue(named) : named.IsValueType;
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    // ---- fields -----------------------------------------------------------------------------------

    private readonly Dictionary<EntityHandle, bool> _overlaps = [];

    /// <summary>Whether two fields of a type can be in one place. Then an object of one class can be in a field for another, and no type says what it is.</summary>
    private bool CanOverlap(EntityHandle field)
    {
        if (_overlaps.TryGetValue(field, out bool known)) return known;
        try
        {
            (CodeAssembly home, FieldDefinitionHandle found) = CodeTypes.FieldOf(assembly, field);
            known = (home.Metadata.GetTypeDefinition(home.Metadata.GetFieldDefinition(found).GetDeclaringType()).Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
        }
        catch (NotModeledException)
        {
            // Without its library there is no object with the field.
        }
        _overlaps.Add(field, known);
        return known;
    }

    /// <summary>The same objects without a word about fields. An empty set is null, or something that the code does not say.</summary>
    public Births WithoutFields(Births objects)
    {
        if (!objects.Any(static o => o.Kind == BirthKind.Kept)) return objects;
        var all = ImmutableHashSet.CreateBuilder<Birth>();
        var seen = new HashSet<Birth>();
        var open = new Stack<Birth>(objects);
        while (open.TryPop(out Birth next))
        {
            if (next.Kind != BirthKind.Kept)
            {
                all.Add(next);
                continue;
            }
            if (!seen.Add(next)) continue;
            if (KeptIn(next.Field) is not { } kept)
            {
                all.Add(Birth.Elsewhere(next.Type));
                continue;
            }
            // In the code of a generic type its type parameters stand for themselves.
            foreach (Birth one in kept) open.Push(IsToldAnywhere(one) ? one : Birth.Elsewhere(next.Type));
        }
        return all.ToImmutable();
    }

    /// <summary>
    /// Whether what is said of an object also says something where other code has it. A type parameter stands for another type there. And another test can have made a delegate: without its method nobody knows what that runs.
    /// </summary>
    private static bool IsToldAnywhere(Birth one) => one.Kind == BirthKind.OfDotnet || one.Method is not null || (one.Type?.Text.Contains('!') == false && !(one.Kind == BirthKind.Made && IsDelegate(one.Type)));

    /// <summary>What all code together puts into a field. Null when nobody can tell.</summary>
    private Births? KeptIn(FieldDefinitionHandle field)
    {
        if (_kept.TryGetValue(field, out Births? known)) return known;
        known = IsOnlyWrittenHere(field) ? FindKept(field) : null;
        _kept.Add(field, known);
        return known;
    }

    /// <summary>Whether all that is ever in a field is what an instruction of this assembly names it for. .NET and the libraries find a field by reflection when an attribute tells them to, and a serializer does not even ask.</summary>
    private bool IsOnlyWrittenHere(FieldDefinitionHandle field)
    {
        FieldDefinition declared = assembly.Metadata.GetFieldDefinition(field);
        TypeDefinition around = assembly.Metadata.GetTypeDefinition(declared.GetDeclaringType());
        // A public field that is `readonly` gets what it has from the constructors here.
        bool isOfHere = CodeTypes.IsHidden(assembly, field) || ((declared.Attributes & FieldAttributes.InitOnly) != 0 && !assembly.Library.IsNothingHidden && !assembly.Library.ReachesField(assembly, field));
        return isOfHere && !assembly.ReferredFields.Contains(field) && !OwnFields.TellsOthers(assembly, declared.GetCustomAttributes()) && !OwnFields.TellsOthers(assembly, around.GetCustomAttributes(), ForTestFrameworks)
            && (around.Attributes & OwnFields.Serializable) == 0 && (around.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.ExplicitLayout;
    }

    /// <summary>The attributes by which a test framework finds its tests and says when they run. It calls the constructor and the methods of the class, and leaves its private fields alone.</summary>
    private static readonly HashSet<string> ForTestFrameworks =
    [
        "Xunit.CollectionAttribute", "Xunit.CollectionAttribute`1", "Xunit.TraitAttribute",
        "NUnit.Framework.CategoryAttribute", "NUnit.Framework.NonParallelizableAttribute", "NUnit.Framework.ParallelizableAttribute", "NUnit.Framework.TestFixtureAttribute",
        "Microsoft.VisualStudio.TestTools.UnitTesting.DoNotParallelizeAttribute", "Microsoft.VisualStudio.TestTools.UnitTesting.TestCategoryAttribute", "Microsoft.VisualStudio.TestTools.UnitTesting.TestClassAttribute",
    ];

    private Births? FindKept(FieldDefinitionHandle field)
    {
        Births all = [];
        try
        {
            foreach ((MethodDefinitionHandle method, bool writes) in assembly.UsesOfOwnFields[field])
            {
                if (!writes || Callers.IsNeverCalled(method)) continue;
                // Another test can have called it. Where not all calls are seen, that can have been with anything.
                if (!In(new CilMethod(assembly, method), GivenByAll(method)).Kept.TryGetValue(field, out Births? kept)) return null;
                all = all.Union(kept);
            }
        }
        catch (NotModeledException)
        {
            return null;
        }
        // Where no code writes to it, .NET can have done so.
        return all.IsEmpty ? null : all;
    }

    // ---- calls within the assembly ----------------------------------------------------------------

    /// <summary>What a call gives.</summary>
    /// <param name="call">The instruction.</param>
    /// <param name="caller">The method with the call.</param>
    /// <param name="given">What it is called with, <c>this</c> first.</param>
    /// <param name="gives">The type of the result.</param>
    private Births GivenBy(CilInstruction call, CilMethod caller, Births[] given, CilType gives)
    {
        Births unknown = [Birth.Elsewhere(gives)];
        try
        {
            CilMethod called = Called(CilStack.TokenOf(call), caller.Context);
            if (called.IsVirtual && called.IsStatic) return unknown;
            if (call.Operation != ILOpCode.Callvirt || !called.IsOverridable)
            {
                // Of a method that gives nothing but null the type is all that there is to say.
                return (GivenBy(called, caller, given) ?? ObjectsOfDotnet.GivenBy(called, given, gives)) is { IsEmpty: false } known ? known : unknown;
            }
            Births all = [];
            foreach (Birth one in given[0]) all = all.Union(GivenOn(one, called, caller, given) ?? unknown);
            return all.IsEmpty ? unknown : all;
        }
        catch (NotModeledException)
        {
            return unknown;
        }
    }

    /// <summary>The method that a token of the assembly names. Most of them are asked for many times.</summary>
    /// <exception cref="NotModeledException">It cannot be told.</exception>
    public CilMethod Called(EntityHandle token, CilContext context)
    {
        if (context != CilContext.None) return CilMethod.Resolve(assembly, token, context);
        if (!_called.TryGetValue(token, out CilMethod? known)) _called.Add(token, known = CilMethod.Resolve(assembly, token, context));
        return known;
    }

    /// <summary>What a method of the program gives. Null when it is another one, or has no code, or calls the one that calls it.</summary>
    private Births? GivenBy(CilMethod called, CilMethod caller, IReadOnlyList<Births> given)
    {
        if (called.Address == 0) return null;
        if (called.Assembly == assembly) return IsInACircle(caller.Handle, called.Handle) ? null : In(called, given).Result;
        if (!program.IsBefore(called.Assembly, assembly)) return null;
        // What a field here has can be asked only when all code here is read. And what one there has is known only there.
        ObjectsInCode there = program.ObjectsIn(called.Assembly);
        Births result = there.WithoutFields(there.In(called, [.. given.Select(static g => g.Any(static o => !IsTheSameThere(o)) ? g.Select(static o => IsTheSameThere(o) ? o : Birth.Elsewhere(o.Type)).ToImmutableHashSet() : g)]).Result);
        return result.Any(IsDelegateOfOthers) ? [.. result.Select(static o => IsDelegateOfOthers(o) ? Birth.Elsewhere(o.Type) : o)] : result;

        static bool IsTheSameThere(Birth one) => one.Kind != BirthKind.Kept && one.Method is null;
        static bool IsDelegateOfOthers(Birth one) => one is { Kind: BirthKind.Made, Method: null } && IsDelegate(one.Type!);
    }

    /// <summary>What a virtual method gives for one of the objects that there can be. Null when nobody can tell.</summary>
    private Births? GivenOn(Birth one, CilMethod called, CilMethod caller, Births[] given)
    {
        if (ObjectsOfDotnet.GivenBy(called, one) is { } known) return known;
        if (one.Kind != BirthKind.Made || MethodsOfObjects.Certain(one.Type!, called) is not { Count: > 0 } runs) return null;
        Births all = [];
        foreach (CilMethod method in runs)
        {
            if (GivenBy(method, caller, [[one], .. given.Skip(1)]) is not { } gives) return null;
            all = all.Union(gives);
        }
        return all;
    }

    /// <summary>Whether a token names a method whose type is defined here.</summary>
    private bool IsOwn(EntityHandle method) => method.Kind switch
    {
        HandleKind.MethodDefinition => true,
        HandleKind.MethodSpecification => IsOwn(assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)method).Method),
        HandleKind.MemberReference => assembly.Metadata.GetMemberReference((MemberReferenceHandle)method).Parent is { Kind: HandleKind.TypeDefinition or HandleKind.TypeSpecification } parent
            && ReplacedTest.GenericOf(assembly, parent).Kind == HandleKind.TypeDefinition,
        _ => false,
    };

    /// <summary>
    /// Whether a method that calls another one is called by it in turn. Then nobody asks with what. Which methods these are is a matter of the code alone, so the answer does not depend on what was asked before.
    /// </summary>
    public bool IsInACircle(MethodDefinitionHandle caller, MethodDefinitionHandle called) => CircleOf(caller) == CircleOf(called);

    /// <summary>The number of the circle in which a method is, by the way of Tarjan. A method in no circle has one for itself.</summary>
    private int CircleOf(MethodDefinitionHandle method)
    {
        if (_circles.TryGetValue(method, out int known)) return known;
        var numbers = new Dictionary<MethodDefinitionHandle, int>();
        var lowest = new Dictionary<MethodDefinitionHandle, int>();
        var open = new Stack<MethodDefinitionHandle>();
        var way = new Stack<(MethodDefinitionHandle Method, Queue<MethodDefinitionHandle> Next)>();
        Begin(method);
        while (way.TryPeek(out (MethodDefinitionHandle Method, Queue<MethodDefinitionHandle> Next) last))
        {
            if (last.Next.TryDequeue(out MethodDefinitionHandle next))
            {
                if (_circles.ContainsKey(next)) continue;
                if (numbers.TryGetValue(next, out int before)) lowest[last.Method] = Math.Min(lowest[last.Method], before);
                else Begin(next);
                continue;
            }
            way.Pop();
            if (way.TryPeek(out (MethodDefinitionHandle Method, Queue<MethodDefinitionHandle> Next) caller)) lowest[caller.Method] = Math.Min(lowest[caller.Method], lowest[last.Method]);
            if (lowest[last.Method] != numbers[last.Method]) continue;
            int circle = MetadataTokens.GetRowNumber(last.Method);
            MethodDefinitionHandle one;
            do _circles.Add(one = open.Pop(), circle);
            while (one != last.Method);
        }
        return _circles[method];

        void Begin(MethodDefinitionHandle first)
        {
            numbers.Add(first, numbers.Count);
            lowest.Add(first, numbers[first]);
            open.Push(first);
            way.Push((first, new Queue<MethodDefinitionHandle>(CalledBy(first))));
        }
    }

    private HashSet<MethodDefinitionHandle> CalledBy(MethodDefinitionHandle method)
    {
        int address = assembly.Metadata.GetMethodDefinition(method).RelativeVirtualAddress;
        var called = new HashSet<MethodDefinitionHandle>();
        if (address == 0) return called;
        foreach (CilInstruction instruction in CilCode.Read(assembly.BodyAt(address).GetILReader(), ""))
        {
            if (instruction.Operation is not (ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Jmp)) continue;
            EntityHandle token = CilStack.TokenOf(instruction);
            if (IsOwn(token)) called.UnionWith(DeclaredAt(token));
            if (instruction.Operation == ILOpCode.Callvirt) called.UnionWith(OverridableMethods[MethodsOfObjects.LastPart(NameOf(token))]);
        }
        return called;
    }

    /// <summary>The own methods that can run where a call names one of an interface or of a base class, by the name of that one.</summary>
    private ILookup<string, MethodDefinitionHandle> OverridableMethods => field ??= assembly.Metadata.TypeDefinitions
        .SelectMany(t => assembly.Metadata.GetTypeDefinition(t).GetMethods().Where(m => (assembly.Metadata.GetMethodDefinition(m).Attributes & MethodAttributes.Virtual) != 0).Select(m => (Name: assembly.NameOfMethod(m), Method: m))
            .Concat(MethodsOfObjects.FillersOf(assembly, t).SelectMany(f => IsOwn(f.Body) ? DeclaredAt(f.Body).Select(m => (f.Name, Method: m)) : [])))
        .ToLookup(static m => MethodsOfObjects.LastPart(m.Name), static m => m.Method);

    private string NameOf(EntityHandle token) => assembly.NameOfMethod(token.Kind == HandleKind.MethodSpecification ? assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method : token);

    /// <summary>The own methods that a token can name, by their name.</summary>
    private IEnumerable<MethodDefinitionHandle> DeclaredAt(EntityHandle token)
    {
        if (token.Kind == HandleKind.MethodDefinition) return [(MethodDefinitionHandle)token];
        if (token.Kind == HandleKind.MethodSpecification) return DeclaredAt(assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)token).Method);
        MemberReference reference = assembly.Metadata.GetMemberReference((MemberReferenceHandle)token);
        string name = assembly.Metadata.GetString(reference.Name);
        return assembly.Metadata.GetTypeDefinition((TypeDefinitionHandle)ReplacedTest.GenericOf(assembly, reference.Parent)).GetMethods().Where(m => assembly.Metadata.StringComparer.Equals(assembly.Metadata.GetMethodDefinition(m).Name, name));
    }
}
