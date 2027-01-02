// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

namespace Diesis.Proving;

internal enum BirthKind
{
    /// <summary>The object comes from somewhere else. Only a type is known that it has.</summary>
    Elsewhere,

    /// <summary>The code makes it. So its class is known, and it is one of the program.</summary>
    Made,

    /// <summary>It is no object of the program, and everything of the program to which it can lead has been looked at where it went in.</summary>
    Known,

    /// <summary>The address of a place, in which there is something of a type.</summary>
    Place,

    /// <summary>The address of a method, of which a delegate can be made.</summary>
    Address,

    /// <summary>The address of memory that the method has taken with <c>stackalloc</c>, or of a place in it. What is there leads to no object.</summary>
    Memory,
}

/// <summary>What a variable can have. No birth at all says that it has null or a number.</summary>
internal readonly struct Birth : IEquatable<Birth>
{
    private readonly string _key;

    private Birth(BirthKind kind, CilType? type, bool isKnown)
    {
        (Kind, Type, IsKnown) = (kind, type, isKnown);
        try
        {
            _key = type?.Key ?? "";
        }
        catch (NotModeledException)
        {
            // Nobody can tell this type from another one, so nothing is known.
            (Kind, Type, IsKnown, _key) = (BirthKind.Elsewhere, null, false, "");
        }
    }

    public BirthKind Kind { get; }

    /// <summary>The class of an object that the code makes. Otherwise the type by which the code knows it, or null when it says none.</summary>
    public CilType? Type { get; }

    /// <summary>For a place with something of .NET in it: whether that is <see cref="BirthKind.Known"/>.</summary>
    public bool IsKnown { get; }

    public static readonly Births Unknown = [Elsewhere(null)];

    public static readonly Births Address = [new Birth(BirthKind.Address, null, true)];

    public static readonly Births Memory = [new Birth(BirthKind.Memory, null, true)];

    public static Birth Elsewhere(CilType? type) => new(BirthKind.Elsewhere, type, false);

    public static Birth Made(CilType type) => new(BirthKind.Made, type, false);

    public static Birth Known(CilType? type) => new(BirthKind.Known, type, true);

    public static Birth Place(CilType of, bool isKnown) => new(BirthKind.Place, of, isKnown);

    public bool Equals(Birth other) => Kind == other.Kind && IsKnown == other.IsKnown && _key == other._key;

    public override bool Equals(object? obj) => obj is Birth other && Equals(other);

    public override int GetHashCode() => HashCode.Combine(Kind, IsKnown, _key);
}

/// <summary>
/// Goes through a method of the test, and says what it hands over where. Of a place that can be reached in other ways than by the code at hand, only the type is used afterwards, or that something of .NET has been looked at when it
/// went in. So nothing has to be known of the other methods, whatever they are.
/// </summary>
/// <param name="program">What is known of the types.</param>
/// <param name="method">The method. Its code is that of the test, or the compiler has written it for a declaration of the project.</param>
/// <param name="isGiven">Whether the code of the test calls it. Then all that it is given of .NET has been looked at.</param>
/// <remarks>It refuses what C# does not write where the types would say something wrong: an object in a place for another type, or an address as a number.</remarks>
internal sealed class TestWalk(MethodsOfObjects program, CilMethod method, bool isGiven) : CodeWalk<Birth>(method)
{
    private readonly CodeAssembly _from = method.Assembly;
    private readonly bool _isOfTest = method.Assembly == program.Own;
    private readonly Dictionary<EntityHandle, CilType> _types = [];
    private readonly Dictionary<EntityHandle, CilMethod?> _called = [];
    private CilType[] _ofVariables = [];

    /// <summary>By the offset of an instruction that calls something, or takes the address of a method: what it hands over, <c>this</c> first.</summary>
    public Dictionary<int, Births[]> Calls { get; } = [];

    /// <summary>By the offset of an instruction: what it puts into a place from which it can come out as something known, or gives to whoever has called.</summary>
    public Dictionary<int, Births> Handed { get; } = [];

    /// <summary>By the offset of an instruction: what the project can have afterwards, without a call that says so. It can put something of its own into it.</summary>
    public Dictionary<int, Births> Shown { get; } = [];

    public IReadOnlyList<CilInstruction> Instructions => Code;

    public TestWalk Run()
    {
        CilType[] parameters = [.. Method.Signature.ParameterTypes.Select(static t => Plain(t))];
        _ofVariables = [.. Method.IsStatic ? [] : new[] { TypeOfThis(Method) }, .. parameters, .. Locals.Select(static t => Plain(t))];
        // A local variable begins with null, and one for a struct with an empty one.
        Go([.. _ofVariables.Select((t, i) => i < Arguments ? program.Loaded(t, isGiven) : MethodsOfObjects.IsValue(t) || t.Kind == CilTypeKind.Other && !t.IsPlace && t.Dimensions == 0 ? program.Loaded(t, false) : [])]);
        return this;
    }

    public static CilType TypeOfThis(CilMethod method)
    {
        CodeAssembly home = method.Assembly;
        CilType named = home.Types.GetTypeFromDefinition(home.Metadata, method.DeclaringType, 0);
        int count = home.Metadata.GetTypeDefinition(method.DeclaringType).GetGenericParameters().Count;
        if (count > 0) named = home.Types.GetGenericInstantiation(named, [.. Enumerable.Range(0, count).Select(i => home.Types.GetGenericTypeParameter(method.Context, i))]);
        return CodeTypes.IsStruct(home, method.DeclaringType) ? home.Types.GetByReferenceType(named) : CodeTypes.AsInSignature(named);
    }

    /// <summary>A type without the marks that a signature has for the compiler, such as that of <c>volatile</c>.</summary>
    public static CilType Plain(CilType type)
    {
        while (type is { Modifier: not null, Element: { } marked, IsPlace: false }) type = marked;
        return type;
    }

    public CilType TypeAt(EntityHandle token)
    {
        if (!_types.TryGetValue(token, out CilType? type)) _types.Add(token, type = CodeTypes.AsInSignature(Plain(CilMethod.TypeAt(_from, token, Method.Context))));
        return type;
    }

    /// <summary>The method that an instruction names, or null when nobody can tell which one it is.</summary>
    public CilMethod? CalledAt(EntityHandle token)
    {
        if (_called.TryGetValue(token, out CilMethod? called)) return called;
        try
        {
            called = CilMethod.Resolve(_from, token, Method.Context);
        }
        catch (NotModeledException)
        {
            // What it is called with goes to an unknown method then.
        }
        _called.Add(token, called);
        return called;
    }

    protected override bool ChangesVariables(CilInstruction instruction) => CilStack.IsStore(instruction.Operation);

    protected override Births ExceptionIn(ExceptionRegion region) => region.Kind == ExceptionRegionKind.Catch ? [Birth.Elsewhere(TypeAt(region.CatchType))] : Birth.Unknown;

    protected override void Do(CilInstruction instruction, int number, CodeState<Birth> state)
    {
        ILOpCode operation = instruction.Operation;
        List<Births> stack = state.Stack;
        switch (operation)
        {
            case ILOpCode.Nop or ILOpCode.Break or ILOpCode.Br or ILOpCode.Br_s or ILOpCode.Leave or ILOpCode.Leave_s or ILOpCode.Endfinally or ILOpCode.Rethrow or ILOpCode.Constrained or ILOpCode.Readonly or ILOpCode.Tail
                or ILOpCode.Unaligned or ILOpCode.Volatile:
                return;
            // Whoever catches an exception knows it by a type, whether it comes from here or from the project.
            case ILOpCode.Throw or ILOpCode.Pop or ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s or ILOpCode.Switch or ILOpCode.Endfilter:
                state.Pop();
                return;
            case (>= ILOpCode.Beq_s and <= ILOpCode.Blt_un_s) or (>= ILOpCode.Beq and <= ILOpCode.Blt_un):
                state.Pop();
                state.Pop();
                return;
            case ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un:
                state.Pop();
                state.Pop();
                stack.Add([]);
                return;
            case ILOpCode.Add when stack.Count > 1 && stack[^2].SetEquals(Birth.Memory):
                Number(instruction, state);
                return;
            case (>= ILOpCode.Add and <= ILOpCode.Shr_un) or (>= ILOpCode.Add_ovf and <= ILOpCode.Sub_ovf_un):
                Number(instruction, state);
                Number(instruction, state);
                stack.Add([]);
                return;
            case ILOpCode.Neg or ILOpCode.Not or ILOpCode.Ckfinite or (>= ILOpCode.Conv_i1 and <= ILOpCode.Conv_u8) or ILOpCode.Conv_r_un or (>= ILOpCode.Conv_ovf_i1_un and <= ILOpCode.Conv_ovf_u_un)
                or (>= ILOpCode.Conv_ovf_i1 and <= ILOpCode.Conv_ovf_u8) or (>= ILOpCode.Conv_u2 and <= ILOpCode.Conv_ovf_u) or ILOpCode.Conv_u:
                Number(instruction, state);
                stack.Add([]);
                return;
            case ILOpCode.Localloc:
                Number(instruction, state);
                stack.Add(Birth.Memory);
                return;
            case ILOpCode.Dup:
                stack.Add(stack.Count > 0 ? stack[^1] : throw new BadImageFormatException("The evaluation stack is empty."));
                return;
            case ILOpCode.Ldnull or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8) or ILOpCode.Sizeof:
                stack.Add([]);
                return;
            case ILOpCode.Ldstr:
                stack.Add(program.Loaded(_from.Types.GetPrimitiveType(PrimitiveTypeCode.String), true));
                return;
            case ILOpCode.Ldtoken:
                // Nothing that is known looks at a type for the methods that it has.
                stack.Add(CilStack.TokenOf(instruction).Kind is HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification ? program.Loaded(program.TypeHandle, true) : Birth.Unknown);
                return;
            case ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                stack.Add([Birth.Place(_ofVariables[VariableOf(instruction)!.Value], IsKnownIn(VariableOf(instruction)!.Value))]);
                return;
            case (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldloc_3) or ILOpCode.Ldarg or ILOpCode.Ldarg_s or ILOpCode.Ldloc or ILOpCode.Ldloc_s:
                int read = VariableOf(instruction)!.Value;
                stack.Add(Referred.Contains(read) ? program.Loaded(_ofVariables[read], IsKnownIn(read)) : state.Variables[read]);
                return;
            case var store when CilStack.IsStore(store):
                int written = VariableOf(instruction)!.Value;
                if (Referred.Contains(written)) Put(instruction, state.Pop(), _ofVariables[written]);
                else state.Variables[written] = state.Pop();
                return;
            case ILOpCode.Newarr:
                Number(instruction, state);
                stack.Add(program.Loaded(_from.Types.GetSZArrayType(TypeAt(CilStack.TokenOf(instruction))), true));
                return;
            case ILOpCode.Ldlen:
                state.Pop();
                stack.Add([]);
                return;
            case (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_r8):
                Number(instruction, state);
                state.Pop();
                stack.Add([]);
                return;
            case ILOpCode.Ldelem_ref or ILOpCode.Ldelem or ILOpCode.Ldelema:
                Number(instruction, state);
                Births array = state.Pop();
                CilType? ofElements = operation == ILOpCode.Ldelem_ref ? null : TypeAt(CilStack.TokenOf(instruction));
                bool isKnown = array.All(static a => a.Kind == BirthKind.Known);
                if (operation == ILOpCode.Ldelema) stack.Add([Birth.Place(ofElements!, isKnown)]);
                else stack.Add([.. array.SelectMany(a => a.Type is { Kind: CilTypeKind.Array, Element: { } element } ? program.Loaded(ofElements ?? CodeTypes.AsInSignature(Plain(element)), isKnown) : Birth.Unknown)]);
                return;
            case (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref) or ILOpCode.Stelem:
                Hand(instruction, state.Pop());
                Number(instruction, state);
                state.Pop();
                return;
            case ILOpCode.Castclass or ILOpCode.Isinst:
                stack.Add(As(state.Pop(), TypeAt(CilStack.TokenOf(instruction))));
                return;
            case ILOpCode.Unbox_any:
                CilType unboxed = TypeAt(CilStack.TokenOf(instruction));
                Births box = state.Pop();
                stack.Add(MethodsOfObjects.IsValue(unboxed) ? program.Loaded(unboxed, IsAllKnown(box)) : As(box, unboxed));
                return;
            case ILOpCode.Unbox:
                stack.Add([Birth.Place(TypeAt(CilStack.TokenOf(instruction)), IsAllKnown(state.Pop()))]);
                return;
            case ILOpCode.Box:
                stack.Add(InABox(state.Pop(), TypeAt(CilStack.TokenOf(instruction))));
                return;
            case >= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_r8:
                PlacesOf(instruction, state.Pop(), null);
                stack.Add([]);
                return;
            case ILOpCode.Ldind_ref:
                stack.Add([.. PlacesOf(instruction, state.Pop(), null).SelectMany(p => program.Loaded(p.Type!, p.IsKnown))]);
                return;
            case ILOpCode.Ldobj:
                CilType there = TypeAt(CilStack.TokenOf(instruction));
                stack.Add(program.Loaded(there, IsAllKnown(PlacesOf(instruction, state.Pop(), there))));
                return;
            case >= ILOpCode.Stind_i1 and <= ILOpCode.Stind_r8 when stack.Count > 1 && stack[^2].SetEquals(Birth.Memory):
                Number(instruction, state);
                state.Pop();
                return;
            case ILOpCode.Stobj when stack.Count > 1 && stack[^2].SetEquals(Birth.Memory) && program.HoldsNoObject(TypeAt(CilStack.TokenOf(instruction))):
                state.Pop();
                state.Pop();
                return;
            case ILOpCode.Stind_ref or (>= ILOpCode.Stind_i1 and <= ILOpCode.Stind_r8) or ILOpCode.Stind_i or ILOpCode.Stobj:
                Births value = state.Pop();
                foreach (Birth place in PlacesOf(instruction, state.Pop(), operation == ILOpCode.Stobj ? TypeAt(CilStack.TokenOf(instruction)) : null)) Require(instruction, value, place.Type!);
                Hand(instruction, value);
                return;
            case ILOpCode.Initobj:
                PlacesOf(instruction, state.Pop(), TypeAt(CilStack.TokenOf(instruction)));
                return;
            case ILOpCode.Ldfld or ILOpCode.Ldflda:
                Births whole = state.Pop();
                CilType field = FieldAt(instruction, whole, out CodeAssembly home);
                // See the static field of such a delegate.
                stack.Add(operation == ILOpCode.Ldfld && CodeTypes.OwnFieldOf(_from, CilStack.TokenOf(instruction)) is { } ofObject && _from.DelegatesKeptByObjects.Contains(ofObject) ? []
                    : FieldOf(operation == ILOpCode.Ldflda, field, !program.IsHome(home) && IsAllKnown(whole)));
                return;
            case ILOpCode.Ldsfld or ILOpCode.Ldsflda:
                CilType shared = FieldAt(instruction, null, out CodeAssembly holds);
                // The compiler looks for a delegate there first, and makes it right after when there is none. So what follows says all that it can be.
                stack.Add(operation == ILOpCode.Ldsfld && CodeTypes.OwnFieldOf(_from, CilStack.TokenOf(instruction)) is { } own && _from.KeptDelegates.Contains(own) ? []
                    : FieldOf(operation == ILOpCode.Ldsflda, shared, holds.IsPartOfDotnet && program.CanBeKnown(shared)));
                return;
            case ILOpCode.Stfld or ILOpCode.Stsfld:
                Births put = state.Pop();
                CilType into = FieldAt(instruction, operation == ILOpCode.Stfld ? state.Pop() : null, out CodeAssembly holder);
                Require(instruction, put, into);
                // What comes out of a field of the program counts by its type, whoever has written it.
                if (!program.IsHome(holder)) Hand(instruction, put);
                else if (holder != program.Own) Show(instruction, put);
                return;
            case ILOpCode.Ldftn:
                NoteCall(instruction, []);
                stack.Add(Birth.Address);
                return;
            case ILOpCode.Ldvirtftn:
                NoteCall(instruction, [state.Pop()]);
                stack.Add(Birth.Address);
                return;
            case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                Call(instruction, number, state);
                return;
            case ILOpCode.Ret:
                CilType gives = Plain(Method.Signature.ReturnType);
                if (gives.Is(PrimitiveTypeCode.Void)) return;
                Births result = state.Pop();
                Require(instruction, result, gives);
                // What a method of the project gives counts by its type, whoever gets it.
                if (!_isOfTest) return;
                if (!isGiven || !program.IsOfProgram(gives)) Hand(instruction, result);
                if (!isGiven) Show(instruction, result);
                return;
            default:
                throw new NotModeledException($"the instruction {operation}", Method.Display, instruction.Offset);
        }
    }

    /// <summary>Whether what is in a variable to which there are references has been looked at. What an argument has at the beginning is up to the caller.</summary>
    private bool IsKnownIn(int variable) => variable >= Arguments || isGiven;

    private static bool IsAllKnown(Births value) => value.All(static v => v.Kind == BirthKind.Known || v.IsKnown);

    private void Number(CilInstruction instruction, CodeState<Birth> state)
    {
        if (!state.Pop().IsEmpty) throw new NotModeledException("an address as a number", Method.Display, instruction.Offset);
    }

    private void NoteCall(CilInstruction instruction, Births[] given)
    {
        if (!Calls.TryGetValue(instruction.Offset, out Births[]? before)) Calls.Add(instruction.Offset, given);
        else for (int i = 0; i < given.Length; i++) before[i] = before[i].Union(given[i]);
    }

    private void Hand(CilInstruction instruction, Births value) => Handed[instruction.Offset] = Handed.TryGetValue(instruction.Offset, out Births? before) ? before.Union(value) : value;

    private void Show(CilInstruction instruction, Births value) => Shown[instruction.Offset] = Shown.TryGetValue(instruction.Offset, out Births? before) ? before.Union(value) : value;

    private void Put(CilInstruction instruction, Births value, CilType place)
    {
        Require(instruction, value, place);
        if (!program.IsOfProgram(place)) Hand(instruction, value);
    }

    private void Require(CilInstruction instruction, Births value, CilType place)
    {
        if (!program.Fits(value, place)) throw new NotModeledException($"an object of another type in place of {place.Text}", Method.Display, instruction.Offset);
    }

    /// <summary>The same births, all of which have to be addresses.</summary>
    private Births PlacesOf(CilInstruction instruction, Births value, CilType? type)
        => !value.IsEmpty && value.All(p => p.Kind == BirthKind.Place && (type is null || program.IsSame(p.Type!, type))) ? value : throw new NotModeledException("what is at the address in a pointer", Method.Display, instruction.Offset);

    /// <summary>The object that stands for a value of some type where an object has to be. What has a class already stays as it is.</summary>
    private Births InABox(Births value, CilType type)
    {
        if (!MethodsOfObjects.IsValue(type)) return value;
        // .NET puts the value of an `int?` into a box of its own, or gives null.
        if (program.IsNullable(type)) type = CodeTypes.AsInSignature(type.Arguments[0]);
        return program.IsOfProgram(type) ? [Birth.Made(type)] : program.HoldsNothing(type) || IsAllKnown(value) ? [Birth.Known(type)] : [Birth.Elsewhere(type)];
    }

    /// <summary>The same objects, after .NET has asked each whether it is of some type. Another one is null then, or an exception comes.</summary>
    private Births As(Births value, CilType type)
    {
        bool isOfProgram = program.IsOfProgram(type);
        return [.. value.SelectMany(one => one switch
        {
            { Kind: BirthKind.Place or BirthKind.Address } => throw new NotModeledException("an address as an object", Method.Display),
            // The class says more about the object than the type does, and so does a type of the program.
            { Kind: BirthKind.Made } or { Kind: BirthKind.Elsewhere, Type: not null } when (isOfProgram ? program.IsAtOrBelow(one.Type!, type) : one.Kind == BirthKind.Made || program.IsOfProgram(one.Type!)) => [one],
            _ => program.Loaded(type, one.Kind == BirthKind.Known),
        })];
    }

    private Births FieldOf(bool isPlace, CilType type, bool isKnown) => isPlace && !type.IsPlace ? [Birth.Place(type, isKnown)] : program.Loaded(type, isKnown);

    /// <summary>The type of a field, and where it stands.</summary>
    private CilType FieldAt(CilInstruction instruction, Births? of, out CodeAssembly home)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        CilType owner, type;
        if (token.Kind == HandleKind.FieldDefinition)
        {
            FieldDefinition field = _from.Metadata.GetFieldDefinition((FieldDefinitionHandle)token);
            (owner, type, home) = (_from.Types.GetTypeFromDefinition(_from.Metadata, field.GetDeclaringType(), 0), field.DecodeSignature(_from.Types, Method.Context), _from);
        }
        else
        {
            MemberReference reference = _from.Metadata.GetMemberReference((MemberReferenceHandle)token);
            owner = TypeAt(reference.Parent);
            (type, home) = (reference.DecodeFieldSignature(_from.Types, new CilContext(owner.Arguments, [])), CilMethod.DefinitionOf(owner, _from).Assembly);
        }
        if (program.HasObjectsInOnePlace(CilMethod.DefinitionOf(owner, _from))) throw new NotModeledException($"{owner.Text}, in which objects lie in one place", Method.Display, instruction.Offset);
        if (of is not null && !of.All(o => o.Kind == BirthKind.Place ? program.IsSame(o.Type!, owner, ofDeclaration: true) : o.Type is not null && program.IsAtOrBelow(o.Type, owner, ofDeclaration: true)))
            throw new NotModeledException($"a field of {owner.Text} in an object of another type", Method.Display, instruction.Offset);
        return CodeTypes.AsInSignature(Plain(type));
    }

    // ---- calls ----------------------------------------------------------------------------------

    private void Call(CilInstruction instruction, int number, CodeState<Birth> state)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        bool isNew = instruction.Operation == ILOpCode.Newobj;
        CilMethod? called = CalledAt(token);
        if (called is null)
        {
            (int takes, int puts) = CilStack.Of(_from, instruction);
            NoteCall(instruction, Pop(state, takes, 0));
            for (int i = 0; i < puts; i++) state.Stack.Add(OfArray(token, isNew));
            return;
        }
        CilType[] parameters = [.. called.Signature.ParameterTypes.Select(static t => CodeTypes.AsInSignature(Plain(t)))];
        Births[] given = Pop(state, parameters.Length + (called.IsStatic ? 0 : 1), isNew ? 1 : 0);
        if (given.Any(static g => g is not null && g.Contains(Birth.Memory.First())))
        {
            if (!isNew || TypeOfThis(called) is not { Element: { Element.Text: "System.Span`1" or "System.ReadOnlySpan`1", Arguments: [var ofSpan] } } || !called.Assembly.IsPartOfDotnet || !program.HoldsNoObject(ofSpan)) throw new NotModeledException("an address as a number", Method.Display, instruction.Offset);
            given = [.. given.Select(static g => g is null ? null! : g.Except(Birth.Memory))];
        }
        bool isOfProgram = program.IsHome(called.Assembly), isDelegate = CodeTypes.IsDelegate(called.Assembly, called.DeclaringType);
        CilType owner = TypeOfThis(called);
        for (int i = 0; i < parameters.Length; i++)
            if (isOfProgram && !isDelegate) Require(instruction, given[i + (called.IsStatic ? 0 : 1)], parameters[i]);
        if (isNew)
        {
            if (owner.IsPlace) owner = owner.Element!;
            if (isDelegate && !(number > 0 && Code[number - 1].Operation is ILOpCode.Ldftn or ILOpCode.Ldvirtftn && given[2].SetEquals(Birth.Address))) throw new NotModeledException("a delegate for an unknown address", Method.Display, instruction.Offset);
            Births made = program.HoldsNothing(owner) ? [] : isOfProgram && !isDelegate ? [Birth.Made(owner)] : [Birth.Known(owner)];
            given[0] = made;
            NoteCall(instruction, given);
            state.Stack.Add(made);
            return;
        }
        if (CilStack.TypeBefore(Code, number) is { } before && !called.IsStatic)
        {
            // The object is behind the address.
            CilType exactly = TypeAt(CilStack.TokenOf(before));
            bool isKnown = IsAllKnown(PlacesOf(instruction, given[0], exactly));
            given[0] = MethodsOfObjects.IsValue(exactly) ? InABox(program.Loaded(exactly, isKnown), exactly) : program.Loaded(exactly, isKnown);
        }
        else if (isOfProgram && !called.IsStatic)
        {
            Require(instruction, given[0], owner);
        }
        NoteCall(instruction, given);
        CilType gives = CodeTypes.AsInSignature(Plain(called.Signature.ReturnType));
        if (!gives.Is(PrimitiveTypeCode.Void)) state.Stack.Add(program.Loaded(gives, program.IsKnownFrom(called, given, gives)));
    }

    private static Births[] Pop(CodeState<Birth> state, int count, int from)
    {
        var given = new Births[count];
        for (int i = count - 1; i >= from; i--) given[i] = state.Pop();
        return given;
    }

    /// <summary>What the methods give that every array with more than one dimension has. What goes in has been looked at.</summary>
    private Births OfArray(EntityHandle token, bool isNew)
    {
        if (token.Kind != HandleKind.MemberReference || _from.Metadata.GetMemberReference((MemberReferenceHandle)token) is not { Parent.Kind: HandleKind.TypeSpecification } reference || TypeAt(reference.Parent) is not { Dimensions: > 0 } array) return Birth.Unknown;
        CilType gives = CodeTypes.AsInSignature(Plain(reference.DecodeMethodSignature(_from.Types, Method.Context).ReturnType));
        return isNew ? [Birth.Known(array)] : program.Loaded(gives, true);
    }
}
