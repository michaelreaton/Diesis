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

internal enum BirthKind
{
    /// <summary>The object comes from somewhere else: a call gives it, or the caller, or a list, or a field that others write to. Its class can be each one below the type by which the code knows it.</summary>
    Elsewhere,

    /// <summary>The code that is read makes it. So its class is known.</summary>
    Made,

    /// <summary>It is in a field. What can be there is asked when the code that writes to the field is read.</summary>
    Kept,
}

/// <summary>Where an object can come from that the code has at some place. Two of them are one when they say the same.</summary>
internal readonly struct Birth : IEquatable<Birth>
{
    private readonly string _key;

    private Birth(BirthKind kind, CilType? type, FieldDefinitionHandle field, int? at)
    {
        (Kind, Type, Field, At) = (kind, type, field, at);
        try
        {
            _key = type?.Key ?? "";
        }
        catch (NotModeledException)
        {
            // Nobody can tell this type from another one, so nothing is known.
            (Kind, Type, Field, At, _key) = (BirthKind.Elsewhere, null, default, null, "");
        }
    }

    public BirthKind Kind { get; }

    /// <summary>The class of an object that the code makes. Otherwise the type by which the code knows the object, or null when it says none.</summary>
    public CilType? Type { get; }

    public FieldDefinitionHandle Field { get; }

    /// <summary>For an array that only the variables of one method have: the instruction that makes it.</summary>
    public int? At { get; }

    /// <summary>An object of which nothing is known.</summary>
    public static readonly Births Unknown = [new Birth(BirthKind.Elsewhere, null, default, null)];

    public static Birth Elsewhere(CilType? type) => new(BirthKind.Elsewhere, type, default, null);

    public static Birth Made(CilType type, int? at = null) => new(BirthKind.Made, type, default, at);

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
internal sealed partial class ObjectsInCode(CodeAssembly assembly)
{
    private readonly Dictionary<string, (MethodObjects? Objects, NotModeledException? Problem)> _read = [];
    private readonly Dictionary<FieldDefinitionHandle, Births?> _kept = [];
    private readonly Dictionary<MethodDefinitionHandle, int> _circles = [];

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
            try
            {
                known.Objects = new Walk(this, method, begins).Run();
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

    /// <summary>A text for a call of a method with some objects. What does not tell one call from another is not in it.</summary>
    public string KeyOf(CilMethod method, IReadOnlyList<Births>? given) => KeyOf(method, BeginOf(method, given));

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
            begins[i] = given is not null && IsTold(type) ? given[i] : [Birth.Elsewhere(type)];
        }
        return begins;
    }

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
    private static bool IsTold(CilType type)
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

    // ---- fields -----------------------------------------------------------------------------------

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
            foreach (Birth one in kept) open.Push(one.Type?.Text.Contains('!') != false ? Birth.Elsewhere(next.Type) : one);
        }
        return all.ToImmutable();
    }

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
        return CodeTypes.IsHidden(assembly, field) && !assembly.ReferredFields.Contains(field) && !OwnFields.TellsOthers(assembly, declared.GetCustomAttributes()) && !OwnFields.TellsOthers(assembly, around.GetCustomAttributes())
            && (around.Attributes & OwnFields.Serializable) == 0 && (around.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.ExplicitLayout;
    }

    private Births? FindKept(FieldDefinitionHandle field)
    {
        Births all = [];
        try
        {
            foreach ((MethodDefinitionHandle method, bool writes) in assembly.UsesOfOwnFields[field])
            {
                if (!writes) continue;
                // Another test can have called it with anything.
                if (!In(new CilMethod(assembly, method), null).Kept.TryGetValue(field, out Births? kept)) return null;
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

    /// <summary>What a call gives when it runs a method of this assembly, and no other one can stand for that. Null when it is another call.</summary>
    private Births? GivenBy(CilInstruction call, CilMethod caller, Births[] given)
    {
        if (!IsOwn(CilStack.TokenOf(call))) return null;
        try
        {
            CilMethod called = CilMethod.Resolve(assembly, CilStack.TokenOf(call), caller.Context);
            if (called.Assembly != assembly || called.Address == 0 || (called.IsVirtual && (called.IsStatic || (call.Operation == ILOpCode.Callvirt && called.IsOverridable)))) return null;
            return IsInACircle(caller.Handle, called.Handle) ? null : In(called, given).Result;
        }
        catch (NotModeledException)
        {
            return null;
        }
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
            if (instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Jmp && IsOwn(CilStack.TokenOf(instruction))) called.UnionWith(DeclaredAt(CilStack.TokenOf(instruction)));
        return called;
    }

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
