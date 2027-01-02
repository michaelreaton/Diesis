// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

namespace Diesis.Proving;

/// <summary>What code can run that somebody has who got an object.</summary>
/// <param name="Methods">The methods of the program that it can run, as far as they fill the place of one that it knows.</param>
/// <param name="Unknown">The types of objects behind it of which nobody can say what they run. Null stands for one of which not even a type is known.</param>
internal sealed record Reachable(IReadOnlyCollection<CilMethod> Methods, IReadOnlyCollection<CilType?> Unknown)
{
    public static readonly Reachable Nothing = new([], []);
}

internal sealed partial class MethodsOfObjects
{
    private readonly Dictionary<string, Reachable> _reachable = [];
    private readonly Dictionary<string, bool> _holdsNothing = [];
    private readonly Dictionary<string, bool> _canBeKnown = [], _isData = [];
    private readonly Dictionary<(CodeAssembly, TypeDefinitionHandle), bool> _inOnePlace = [], _exceptions = [];
    private readonly Dictionary<(CodeAssembly, MethodDefinitionHandle), OutsideCall> _outside = [];

    /// <summary>The assembly of the test.</summary>
    public CodeAssembly Own => homes[^1];

    public bool IsHome(CodeAssembly assembly) => homes.Contains(assembly);

    private CodeAssembly Core => field ??= Own.Library.Load("System.Private.CoreLib");

    /// <summary>The type of what <c>typeof</c> begins with.</summary>
    public CilType TypeHandle => field ??= Core.TryFindType("System.RuntimeTypeHandle", out TypeDefinitionHandle found)
        ? CodeTypes.AsInSignature(Core.Types.GetTypeFromDefinition(Core.Metadata, found, 0)) : throw new NotModeledException("a .NET without `RuntimeTypeHandle`");

    // ---- types ----------------------------------------------------------------------------------

    public bool IsOfProgram(CilType type) => DefinitionOf(type) is var (assembly, _) && IsHome(assembly);

    private (CodeAssembly Assembly, TypeDefinitionHandle Type)? DefinitionOf(CilType type)
        => type.Kind is CilTypeKind.Named or CilTypeKind.Generic || type.Is(PrimitiveTypeCode.Object) ? CilMethod.DefinitionOf(type, (type.Element ?? type).Assembly ?? Own) : null;

    /// <summary>Whether a value of a type has no method of the program and leads to no object: it is a number, or a struct of .NET with nothing but these.</summary>
    public bool HoldsNothing(CilType type)
    {
        if (type.Kind == CilTypeKind.Primitive) return !(type.Is(PrimitiveTypeCode.Object) || type.Is(PrimitiveTypeCode.String) || type.Is(PrimitiveTypeCode.TypedReference));
        if (type.Kind == CilTypeKind.Array || type.IsPlace || type.Dimensions > 0) return false;
        string key = type.Key;
        if (!_holdsNothing.TryGetValue(key, out bool known)) _holdsNothing.Add(key, known = Own.Library.LoadedTypes.HoldsNoObject(type) && !(IsOfProgram(type) && IsStruct(type)) && !HoldsStructs(type));
        return known;
    }

    /// <summary>Whether a value of a type leads to no object. It can still be a struct of the program with methods.</summary>
    public bool HoldsNoObject(CilType type) => Own.Library.LoadedTypes.HoldsNoObject(type);

    /// <summary>Whether a value of a type of .NET has nothing behind it but numbers and texts, as its fields say. So no code can have put an object into it.</summary>
    public bool IsData(CilType type)
    {
        string key = type.Key;
        if (_isData.TryGetValue(key, out bool known)) return known;
        try
        {
            known = HasOnlyData(type, []);
        }
        catch (NotModeledException)
        {
            // The type of a field cannot be read.
        }
        _isData.Add(key, known);
        return known;
    }

    private bool HasOnlyData(CilType type, HashSet<string> seen)
    {
        type = CodeTypes.AsInSignature(TestWalk.Plain(type));
        if (type.Kind == CilTypeKind.Primitive) return !type.Is(PrimitiveTypeCode.Object) && !type.Is(PrimitiveTypeCode.TypedReference);
        if (type.Kind == CilTypeKind.Array || type.Dimensions > 0) return HasOnlyData(type.Element!, seen);
        if (DefinitionOf(type) is not var (assembly, found) || !assembly.IsPartOfDotnet || (!IsValue(type) && (assembly.Metadata.GetTypeDefinition(found).Attributes & TypeAttributes.Sealed) == 0) || CodeTypes.IsDelegate(assembly, found)) return false;
        return !seen.Add(type.Key) || VirtualMethods.FromTheRoot(assembly, found, type.Arguments).All(c => c.Assembly.Metadata.GetTypeDefinition(c.Type).GetFields().Select(c.Assembly.Metadata.GetFieldDefinition)
            .All(f => (f.Attributes & FieldAttributes.Static) != 0 || HasOnlyData(f.DecodeSignature(c.Assembly.Types, new CilContext(c.Arguments, [])), seen)));
    }

    /// <summary>Whether a type is <c>int?</c> or another one of this kind, and not one of the program with the same name.</summary>
    public bool IsNullable(CilType type) => type.Kind == CilTypeKind.Generic && DefinitionOf(type) is var (assembly, found) && assembly.IsPartOfDotnet && assembly.NameOf(found) == "System.Nullable`1";

    /// <summary>Whether an object of a type is a delegate, also of no certain kind.</summary>
    public bool IsOfDelegates(CilType type) => CodeTypes.IsDelegate(type) || (DefinitionOf(type) is var (assembly, found) && assembly.IsPartOfDotnet && assembly.NameOf(found) is "System.Delegate" or "System.MulticastDelegate");

    private bool IsStruct(CilType type) => DefinitionOf(type) is var (assembly, found) && CodeTypes.IsStruct(assembly, found);

    /// <summary>Whether a new array or a struct of .NET has structs of the program in it that nobody has put there.</summary>
    public bool HoldsStructs(CilType type) => type.Kind == CilTypeKind.Array || type.Dimensions > 0 ? IsOne(type.Element!) : type.Kind == CilTypeKind.Generic && IsValue(type) && !IsOfProgram(type) && type.Arguments.Any(IsOne);

    private bool IsOne(CilType part) => TestWalk.Plain(part) is var plain && ((IsOfProgram(plain) && IsStruct(plain)) || HoldsStructs(plain));

    /// <summary>
    /// What a generic type or method of another library can run by the types alone for which it is used. It can make a value of a struct by itself, it can catch an exception and ask that for its text, and it can call what it asks of a
    /// type parameter.
    /// </summary>
    public IEnumerable<(Reachable Found, CilType Type)> ByTypes(CilMethod called)
    {
        MetadataReader metadata = called.Assembly.Metadata;
        IEnumerable<(GenericParameterHandle, CilType)> all = metadata.GetTypeDefinition(called.DeclaringType).GetGenericParameters().Zip(called.Context.OfType).Concat(metadata.GetMethodDefinition(called.Handle).GetGenericParameters().Zip(called.TypeArguments));
        foreach ((GenericParameterHandle parameter, CilType type) in all)
        {
            if (IsOne(type) || (DefinitionOf(type) is var (home, found) && IsException(home, found))) yield return (From(type, false), type);
            if (!IsOfProgram(type)) continue;
            EntityHandle[] asked = [.. metadata.GetGenericParameter(parameter).GetConstraints().Select(c => ReplacedTest.GenericOf(called.Assembly, metadata.GetGenericParameterConstraint(c).Type)).Where(static t => !t.IsNil)];
            if (asked.Length > 0) yield return (From(type, false, [.. asked.Select(called.Assembly.Resolve).SelectMany(static t => TypesAbove.Of(t.Assembly, t.Type, null).Select(static a => (a.Assembly, a.Type)).Prepend(t)).Where(static t => CodeTypes.IsInterface(t.Assembly, t.Type))]), type);
        }
    }

    /// <summary>Whether a variable of a type has the value itself, and no reference to an object. Of a type parameter that nothing stands for, nobody knows.</summary>
    public static bool IsValue(CilType type)
    {
        if (type.Kind is CilTypeKind.Named or CilTypeKind.Generic) type = CodeTypes.AsInSignature(type.Element ?? type);
        return type.IsValueType || (type.Kind == CilTypeKind.Primitive && !type.Is(PrimitiveTypeCode.Object) && !type.Is(PrimitiveTypeCode.String));
    }

    /// <summary>What comes out of a place.</summary>
    /// <param name="type">The type of the place.</param>
    /// <param name="isKnown">Whether everything of .NET has been looked at that can have gone in.</param>
    public Births Loaded(CilType type, bool isKnown)
    {
        type = TestWalk.Plain(type);
        if (type.IsPlace) return [Birth.Place(type.Element!, isKnown)];
        if (HoldsNothing(type)) return [];
        return [type.Is(PrimitiveTypeCode.String) || (isKnown && type.Kind != CilTypeKind.Other && !IsOfProgram(type) && !HoldsStructs(type)) ? Birth.Known(type) : Birth.Elsewhere(type)];
    }

    /// <summary>Whether an object that .NET or a package gives is one of its own, and made of nothing but what it has got.</summary>
    public bool CanBeKnown(CilType type)
    {
        if (type.Kind == CilTypeKind.Primitive || HoldsNothing(type) || IsData(type)) return true;
        string key = type.Key;
        if (!_canBeKnown.TryGetValue(key, out bool known)) _canBeKnown.Add(key, known = FindWhetherKnown(type));
        return known;
    }

    private bool FindWhetherKnown(CilType type)
    {
        if (type.Kind == CilTypeKind.Array || type.IsPlace || type.Dimensions > 0) return IsIn(type.Element!);
        if (DefinitionOf(type) is not var (assembly, found) || IsException(assembly, found)) return false;
        return (CodeTypes.IsDelegate(assembly, found) || KnownCode.IsKnown(assembly, found)) && type.Arguments.All(IsIn);

        bool IsIn(CilType part) => TestWalk.Plain(part) is var plain && (IsOfProgram(plain) || CanBeKnown(plain));
    }

    private bool IsException(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        if (_exceptions.TryGetValue((assembly, type), out bool known)) return known;
        try
        {
            known = !CodeTypes.IsInterface(assembly, type) && VirtualMethods.FromTheRoot(assembly, type, []).Any(static c => c.Assembly.IsPartOfDotnet && c.Assembly.NameOf(c.Type) == "System.Exception");
        }
        catch (NotModeledException)
        {
            // A library is not there. Then it is a type of which nothing is known.
        }
        _exceptions.Add((assembly, type), known);
        return known;
    }

    public OutsideCall Outside(CilMethod called)
    {
        if (!_outside.TryGetValue((called.Assembly, called.Handle), out OutsideCall known))
            _outside.Add((called.Assembly, called.Handle), known = KnownCode.AsksAssemblies(called.Assembly) && homes.Any(h => HasMarkOf(h, called.Assembly)) ? OutsideCall.Unknown : KnownCode.Of(called, IsException(called.Assembly, called.DeclaringType)));
        return known;
    }

    private static bool HasMarkOf(CodeAssembly home, CodeAssembly library)
        => home.Metadata.GetAssemblyDefinition().GetCustomAttributes().Select(a => home.Metadata.GetCustomAttribute(a).Constructor).Any(c => c.Kind == HandleKind.MemberReference
            && ReplacedTest.GenericOf(home, home.Metadata.GetMemberReference((MemberReferenceHandle)c).Parent) is { IsNil: false } mark && home.Resolve(mark).Assembly == library);

    /// <summary>Whether what a call gives is known, when everything has been looked at that it was given.</summary>
    /// <param name="called">The method that the call names.</param>
    /// <param name="given">What it is given, <c>this</c> first.</param>
    /// <param name="gives">The type of the result.</param>
    public bool IsKnownFrom(CilMethod called, Births[] given, CilType gives)
    {
        bool isDelegate = CodeTypes.IsDelegate(called.Assembly, called.DeclaringType);
        // What a method of the test gives has been looked at there.
        if (IsHome(called.Assembly) && !isDelegate) return called.Assembly == Own;
        OutsideCall kind = isDelegate ? OutsideCall.RunsWhatItGets : Outside(called);
        if (kind == OutsideCall.Unknown || !CanBeKnown(gives)) return false;
        if (kind == OutsideCall.RunsNothing) return given.All(static g => g.All(static o => o.Kind == BirthKind.Known || o.IsKnown));
        // A method of the project can stand in its place.
        return called.IsStatic || !called.IsOverridable || given[0].All(o => o.Kind is BirthKind.Known or BirthKind.Place || o.Type is not { } type || !IsOfProgram(type)
            || (o.Kind == BirthKind.Made ? On(type, called) : Below(type, called).All).All(m => m.Assembly == Own));
    }

    // ---- one type in place of another ------------------------------------------------------------

    /// <summary>Whether a value can be in a place of a type, as far as the code says what it is. C# writes nothing else.</summary>
    public bool Fits(Births value, CilType place)
    {
        place = TestWalk.Plain(place);
        if (place.IsPlace) return value.All(v => v.Kind == BirthKind.Place && IsSame(v.Type!, place.Element!));
        if (HoldsNothing(place)) return value.IsEmpty;
        if (place.Is(PrimitiveTypeCode.String)) return value.All(static v => v is { Kind: BirthKind.Known, Type: { } type } && type.Is(PrimitiveTypeCode.String));
        if (place.Kind == CilTypeKind.Other && place.Dimensions == 0) return value.All(v => v.Kind == BirthKind.Elsewhere && v.Type is { } type && IsSame(type, place));
        if (!IsOfProgram(place)) return value.All(static v => v.Kind is not (BirthKind.Place or BirthKind.Address));
        return value.All(v => (v.Kind is BirthKind.Made or BirthKind.Elsewhere || (v.Kind == BirthKind.Known && CodeTypes.IsDelegate(place))) && v.Type is { } type && IsAtOrBelow(type, place));
    }

    public bool IsSame(CilType a, CilType b, bool ofDeclaration = false)
    {
        (a, b) = (CodeTypes.AsInSignature(TestWalk.Plain(a)), CodeTypes.AsInSignature(TestWalk.Plain(b)));
        return a.SameAs(b) || (HoldsNothing(a) && HoldsNothing(b) && !ofDeclaration) || (ofDeclaration && DefinitionOf(a) is { } one && one == DefinitionOf(b));
    }

    /// <summary>Whether an object of one type can be one of the other, as far as the types above it say.</summary>
    public bool IsAtOrBelow(CilType type, CilType other, bool ofDeclaration = false)
    {
        if (IsSame(type, other, ofDeclaration)) return true;
        if (DefinitionOf(type) is not var (assembly, found) || DefinitionOf(other) is not var (home, above)) return false;
        return TypesAbove.Of(assembly, found, type.Arguments).Prepend((assembly, found, type.Arguments)).Any(a => a.Assembly == home && a.Type == above && (ofDeclaration || a.Arguments is null || !AreApart(home, above, a.Arguments, other.Arguments)));
    }

    /// <summary>Whether a type says where its fields are, and can have two objects in one place. Then none of them has to be of the type that the field says.</summary>
    public bool HasObjectsInOnePlace((CodeAssembly Assembly, TypeDefinitionHandle Type) type)
    {
        if (!_inOnePlace.TryGetValue(type, out bool known)) _inOnePlace.Add(type, known = Find());
        return known;

        bool Find()
        {
            MetadataReader metadata = type.Assembly.Metadata;
            TypeDefinition definition = metadata.GetTypeDefinition(type.Type);
            if (!IsHome(type.Assembly) || (definition.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.ExplicitLayout) return false;
            return definition.GetFields().Select(metadata.GetFieldDefinition).Count(f => (f.Attributes & FieldAttributes.Static) == 0 && !HoldsNothing(TestWalk.Plain(f.DecodeSignature(type.Assembly.Types, CilContext.None)))) > 1;
        }
    }

    // ---- what code runs that gets an object ------------------------------------------------------

    /// <summary>What can run when .NET or a package gets something.</summary>
    public Reachable From(Birth one) => one.Kind switch
    {
        BirthKind.Known => Reachable.Nothing,
        BirthKind.Place when one.IsKnown && !IsOfProgram(one.Type!) => Reachable.Nothing,
        BirthKind.Made => From(one.Type!, isExactly: true),
        BirthKind.Address => new Reachable([], [null]),
        _ => one.Type is null ? new Reachable([], [null]) : From(one.Type, isExactly: false),
    };

    /// <param name="type">What is known of the object.</param>
    /// <param name="isExactly">Whether the type is its class.</param>
    /// <param name="asked">The interfaces of which a method is called, if that is known. Otherwise it is every one that known code looks for in an object.</param>
    public Reachable From(CilType type, bool isExactly, IReadOnlyList<(CodeAssembly Assembly, TypeDefinitionHandle Type)>? asked = null)
    {
        if (HoldsNothing(type)) return Reachable.Nothing;
        string key = $"{isExactly} {type.Key} {(asked is null ? "" : string.Join(' ', asked.Select(static a => $"{a.Assembly.Name} {MetadataTokens.GetToken(a.Type):x8}")))}";
        if (!_reachable.TryGetValue(key, out Reachable? known))
        {
            var found = new Search(this, asked);
            if (isExactly && DefinitionOf(type) is var (assembly, of)) found.Exactly(assembly, of, type.Arguments);
            else found.Any(type);
            _reachable.Add(key, known = found.Result);
        }
        return known;
    }

    private sealed class Search(MethodsOfObjects program, IReadOnlyList<(CodeAssembly Assembly, TypeDefinitionHandle Type)>? asked)
    {
        private readonly HashSet<string> _seen = [];
        private readonly HashSet<CilMethod> _methods = [];
        private readonly List<CilType?> _unknown = [];

        public Reachable Result => new(_methods, _unknown);

        /// <summary>Looks at everything to which an object of a type can lead.</summary>
        public void Any(CilType type)
        {
            type = TestWalk.Plain(type);
            if (program.HoldsNothing(type) || program.IsData(type) || !_seen.Add(type.Key)) return;
            if (type.Kind == CilTypeKind.Array || type.IsPlace || type.Dimensions > 0)
            {
                Any(type.Element!);
                return;
            }
            if (program.DefinitionOf(type) is not var (assembly, found))
            {
                _unknown.Add(type);
                return;
            }
            if (program.IsHome(assembly))
            {
                if (CodeTypes.IsDelegate(assembly, found)) _unknown.Add(type);
                else foreach ((CodeAssembly home, TypeDefinitionHandle one) in program.AtOrBelow(assembly, found)) Exactly(home, one, (home, one) == (assembly, found) ? type.Arguments : null);
                return;
            }
            string name = assembly.NameOf(found);
            if (program.IsException(assembly, found))
            {
                // It can have any other one in it, and asks that for its text.
                Below("System.Exception");
            }
            else if (KnownCode.HoldsWhatItSays(assembly, found))
            {
                foreach (CilType argument in type.Arguments) Any(argument);
                foreach ((CodeAssembly home, TypeDefinitionHandle one) in program.AtOrBelow(assembly, found)) Exactly(home, one, null);
                foreach (string behind in KnownCode.Behind(name)) Below(behind);
            }
            else
            {
                _unknown.Add(type);
            }

            // What the classes of the program have that are below one of .NET.
            void Below(string other)
            {
                if (!program.Core.TryFindType(other, out TypeDefinitionHandle above)) _unknown.Add(type);
                else foreach ((CodeAssembly home, TypeDefinitionHandle one) in program.AtOrBelow(program.Core, above)) Exactly(home, one, null);
            }
        }

        /// <summary>Looks at the methods that an object of a class has for others.</summary>
        public void Exactly(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments)
        {
            if (!IsKnown(assembly, type, arguments)) arguments = null;
            var context = new CilContext(arguments ?? [], []);
            foreach (CilMethod method in program.ForOthers(assembly, type, arguments, asked))
            {
                if (!_methods.Add(method) || method.Assembly == program.Own) continue;
                // What a method of the project gives goes to others, and so does what it writes to a place of theirs. For the test both are looked at where its code is read.
                if (!method.Signature.ReturnType.Is(PrimitiveTypeCode.Void)) Any(method.Signature.ReturnType);
                foreach (CilType place in method.Signature.ParameterTypes.Where(static p => p.IsPlace)) Any(place);
            }
            // Without an `Equals` of its own, a struct is compared field by field.
            if (asked is not null || !CodeTypes.IsStruct(assembly, type) || IsPartOfAnother(assembly, type) || (HasOwn("Equals") && HasOwn("GetHashCode"))) return;
            foreach (FieldDefinition field in assembly.Metadata.GetTypeDefinition(type).GetFields().Select(assembly.Metadata.GetFieldDefinition))
                if ((field.Attributes & FieldAttributes.Static) == 0) Any(field.DecodeSignature(assembly.Types, context));

            bool HasOwn(string name) => CilMethod.OfType(assembly, type, name).Any(m => m is { IsVirtual: true, IsStatic: false } && m.Signature.ParameterTypes.All(static p => p.Is(PrimitiveTypeCode.Object)));
        }
    }

    /// <summary>The classes and structs of the program that are of a type. Those that the compiler has made for a lambda or for <c>yield</c> are none that anybody has by this type but the code that makes them.</summary>
    private IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type)> AtOrBelow(CodeAssembly assembly, TypeDefinitionHandle type)
        => homes.SelectMany(h => h.AnywhereBelow[(assembly, type)].Where(t => !IsPartOfAnother(h, t)).Select(t => (h, t))).Concat(IsHome(assembly) ? [(assembly, type)] : [])
            .Where(static t => (t.Item1.Metadata.GetTypeDefinition(t.Item2).Attributes & TypeAttributes.Abstract) == 0);

    /// <summary>What the project can have put into something of .NET that the test has handed to it, as far as the types let it. Afterwards it can be anywhere where the test has that.</summary>
    /// <param name="one">What has been handed over.</param>
    public Reachable PutInto(Birth one)
    {
        if (one.Kind != BirthKind.Known) return Reachable.Nothing;
        var found = new Search(this, null);
        Into(one.Type!);
        return found.Result;

        void Into(CilType type)
        {
            type = TestWalk.Plain(type);
            if (HoldsNothing(type) || IsData(type) || CodeTypes.IsDelegate(type)) return;
            CilType[] parts = type.Kind == CilTypeKind.Array || type.Dimensions > 0 ? [type.Element!] : [.. type.Arguments];
            if (parts.Length == 0 && !(DefinitionOf(type) is var (assembly, of) && (IsException(assembly, of) || KnownCode.TakesNothingIn(assembly, assembly.NameOf(of))))) found.Any(Own.Types.GetPrimitiveType(PrimitiveTypeCode.Object));
            foreach (CilType part in parts) found.Any(part);
        }
    }

    /// <summary>Whether a place can have another object at another time, or the same one with something else in it, so that the code of the test runs something else. Whatever has no reason against it can.</summary>
    /// <param name="type">The type of the place, or the class of the object.</param>
    /// <param name="isMadeThere">Whether the place always has one object, which is new there, is of this class itself, and was given nothing but data.</param>
    public bool CanRunOther(CilType type, bool isMadeThere)
    {
        var seen = new HashSet<string>();
        return Can(type, isMadeThere);

        bool Can(CilType of, bool isExactly)
        {
            of = TestWalk.Plain(of);
            if (HoldsNothing(of) || IsData(of) || (!isExactly && !seen.Add(of.Key))) return false;
            if (of.Kind == CilTypeKind.Array || of.Dimensions > 0) return Can(of.Element!, false);
            if (DefinitionOf(of) is not var (assembly, found)) return true;
            if (CodeTypes.IsDelegate(assembly, found) || (assembly.IsPartOfDotnet && assembly.NameOf(found) == "System.Object")) return !isExactly;
            if (!isExactly && ((assembly.Metadata.GetTypeDefinition(found).Attributes & TypeAttributes.Abstract) != 0 || homes.Any(h => h.AnywhereBelow[(assembly, found)].Any()))) return true;
            if (!IsHome(assembly)) return HasOthers(assembly, found, of.Arguments, isExactly);
            return VirtualMethods.FromTheRoot(assembly, found, of.Arguments).Any(c => IsHome(c.Assembly)
                ? c.Assembly.Metadata.GetTypeDefinition(c.Type).GetFields().Select(c.Assembly.Metadata.GetFieldDefinition)
                    .Any(f => (f.Attributes & FieldAttributes.Static) == 0 && Can(f.DecodeSignature(c.Assembly.Types, new CilContext(c.Arguments, [])), false))
                : c.Assembly.NameOf(c.Type) is not ("System.Object" or "System.ValueType") && HasOthers(c.Assembly, c.Type, c.Arguments, false));
        }

        bool HasOthers(CodeAssembly assembly, TypeDefinitionHandle of, IReadOnlyList<CilType> arguments, bool isExactly)
            => !(KnownCode.HoldsWhatItSays(assembly, of) ? isExactly || !KnownCode.Behind(assembly.NameOf(of)).Any(IsInProgram) : isExactly && KnownCode.HoldsWhatItGets(assembly, of)) || arguments.Any(a => Can(a, false));

        bool IsInProgram(string behind) => !Core.TryFindType(behind, out TypeDefinitionHandle above) || AtOrBelow(Core, above).Any();
    }

    /// <summary>The methods that an object of a class has in place of those that a type of another library says. Whoever gets the object can call these, and finds no others.</summary>
    private HashSet<CilMethod> ForOthers(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments, IReadOnlyList<(CodeAssembly Assembly, TypeDefinitionHandle Type)>? asked)
    {
        (CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments)[] all = [(assembly, type, arguments), .. TypesAbove.Of(assembly, type, arguments)];
        (CodeAssembly Assembly, TypeDefinitionHandle Type)[] others = [.. all.Where(a => !IsHome(a.Assembly)).Select(static a => (a.Assembly, a.Type))];
        // Code on the list of what is known does not know the types of a package. Only a method that the class has from there can lead to them.
        if (asked is not null) others = [.. asked.Where(others.Contains)];
        else if (!others.Any(static o => !KnownCode.IsOfDotnetOrTests(o.Assembly) && HasCode(o.Assembly, o.Type))) others = [.. others.Where(static o => KnownCode.IsOfDotnetOrTests(o.Assembly) && !KnownCode.IsAskedByTypesOnly(o.Assembly.NameOf(o.Type)))];
        HashSet<string> names = [.. others.SelectMany(a => a.Assembly.Metadata.GetTypeDefinition(a.Type).GetMethods().Select(a.Assembly.Metadata.GetMethodDefinition)
            .Where(m => (m.Attributes & MethodAttributes.Virtual) != 0 && (asked is not null || (m.Attributes & MethodAttributes.Static) == 0)).Select(m => LastPart(a.Assembly.Metadata.GetString(m.Name))))];
        var found = new HashSet<CilMethod>();
        foreach (CilMethod one in all.Where(a => IsHome(a.Assembly)).SelectMany(a => VirtualIn(a.Assembly, a.Type, a.Arguments, names.Contains)))
        {
            // A class further down can have another one in its place.
            CilMethod? last = null;
            try
            {
                if (arguments is not null && !CodeTypes.IsInterface(one.Assembly, one.DeclaringType)) last = VirtualMethods.On(assembly, type, arguments, one);
            }
            catch (NotModeledException)
            {
                // Then both count.
            }
            if ((last ?? one) is { Address: not 0 } method && IsHome(method.Assembly) && (asked is not null || !method.IsStatic)) found.Add(method);
        }
        return found;

        static bool HasCode(CodeAssembly home, TypeDefinitionHandle of) => home.Metadata.GetTypeDefinition(of).GetMethods().Select(home.Metadata.GetMethodDefinition).Any(static m => m.RelativeVirtualAddress != 0 && (m.Attributes & MethodAttributes.Virtual) != 0 && (m.Attributes & MethodAttributes.Static) == 0);
    }

    /// <summary>Whether only the code of the test can call a virtual method of its own: no type of another assembly has one with its name for an object that has it, and no delegate is made of it.</summary>
    public bool IsForTheTestOnly(CilMethod method)
    {
        if (!method.IsVirtual || method.Name.Contains('.') || Addressed.Contains(method.Name)) return false;
        if (!_forTheTestOnly.TryGetValue(method.Handle, out bool known)) _forTheTestOnly.Add(method.Handle, known = Find());
        return known;

        bool Find()
        {
            try
            {
                return !Own.AnywhereBelow[(Own, method.DeclaringType)].Append(method.DeclaringType).SelectMany(t => TypesAbove.Of(Own, t, null)).Where(a => a.Assembly != Own)
                    .Any(a => a.Assembly.Metadata.GetTypeDefinition(a.Type).GetMethods().Select(a.Assembly.Metadata.GetMethodDefinition).Any(m => (m.Attributes & MethodAttributes.Virtual) != 0 && LastPart(a.Assembly.Metadata.GetString(m.Name)) == method.Name));
            }
            catch (NotModeledException)
            {
                return false;
            }
        }
    }

    private readonly Dictionary<MethodDefinitionHandle, bool> _forTheTestOnly = [];

    /// <summary>The names of the methods whose address the code of the test takes, for a delegate or a pointer.</summary>
    private HashSet<string> Addressed => field ??= [.. Own.Metadata.MethodDefinitions.Select(Own.Metadata.GetMethodDefinition).Where(static m => m.RelativeVirtualAddress != 0)
        .SelectMany(m => CilCode.Read(Own.BodyAt(m.RelativeVirtualAddress).GetILReader(), "")).Where(static i => i.Operation is ILOpCode.Ldftn or ILOpCode.Ldvirtftn).Select(static i => CilStack.TokenOf(i))
        .Select(t => Own.NameOfMethod(t.Kind == HandleKind.MethodSpecification ? Own.Metadata.GetMethodSpecification((MethodSpecificationHandle)t).Method : t))];

    // ---- what no rule covers ----------------------------------------------------------------------

    /// <summary>The first type of the program of which a cast does not say what an object of it runs: it tells .NET at run time which interfaces it has. Null when there is none.</summary>
    public string? AnswersAtRunTime => (_answers ??= FindAnswersAtRunTime()).Length == 0 ? null : _answers;

    private string? _answers;

    private string FindAnswersAtRunTime()
    {
        const string Space = "System.Runtime.InteropServices.";
        IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type)> all = homes.SelectMany(static h => h.Metadata.TypeDefinitions.Where(t => h.HasAttributeOfDotnet(h.Metadata.GetTypeDefinition(t).GetCustomAttributes(), Space + "DynamicInterfaceCastableImplementationAttribute")).Select(t => (h, t)));
        if (Core.TryFindType(Space + "IDynamicInterfaceCastable", out TypeDefinitionHandle found)) all = all.Concat(AtOrBelow(Core, found));
        // So does one of a class with `[ComImport]`, whose code is in another program.
        all = all.Concat(homes.SelectMany(static h => h.Metadata.TypeDefinitions.Where(t => (h.Metadata.GetTypeDefinition(t).Attributes & TypeAttributes.Import) != 0 && !CodeTypes.IsInterface(h, t)).Select(t => (h, t))));
        return all.Select(static t => t.Assembly.NameOf(t.Type)).FirstOrDefault() ?? "";
    }
}
