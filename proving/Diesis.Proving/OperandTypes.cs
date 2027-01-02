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

/// <summary>
/// Whether every value of a method goes only where one of its type belongs, for all types of which that is not seen in the model: an array, a list, a span, a <c>Memory&lt;T&gt;</c>, a dictionary and the interfaces of them are
/// all an array there. .NET does not ask either: it takes the bytes of a span for a reference to an array, and those of an array for the fields of a list, when the code says so. No compiler writes such code.
/// So a value goes to such a place only when its type is known and .NET gives it there without a question. The same is asked for every struct.
/// </summary>
internal sealed class OperandTypes
{
    public const string OtherType = "a value of another type than its variable", OtherDepth = "ways that bring different numbers of values", NoVariable = "a variable that does not exist";

    /// <summary>C# writes that, too. No model has pointers, so this is what the method is refused for.</summary>
    private const string Pointer = "a reference, a pointer or a type parameter";

    private readonly CilMethod _method;
    private readonly CilType[] _locals;
    private readonly List<CilInstruction> _code;
    private readonly CodeAssembly _assembly;
    private readonly CilType _number, _text;
    private readonly Dictionary<int, int> _at = [];
    private readonly Dictionary<int, ImmutableArray<Operand>> _before = [];
    private readonly Stack<int> _open = new();

    /// <summary>Why a type could not be read last, and what is wrong with the value that was asked about last when it is no value of another type.</summary>
    private string? _problem, _reason;

    /// <summary>What is known of a value on the stack: the types that it can have, one for each way that brings another one, whether it can be <c>null</c>, and why no type is known when it can be something else.</summary>
    private sealed class Operand(ImmutableArray<CilType> types, bool isNull = false, string? problem = null)
    {
        public static readonly Operand Null = new([], isNull: true), Unknown = new([], problem: OtherType);

        public ImmutableArray<CilType> Types { get; } = types;

        public bool IsNull { get; } = isNull;

        public bool IsUnknown => Problem is not null;

        public string? Problem { get; } = problem;

        /// <summary>This one when another way brings nothing new.</summary>
        public Operand Or(Operand other)
        {
            if (ReferenceEquals(this, other)) return this;
            ImmutableArray<CilType> more = [.. other.Types.Where(t => !Types.Any(t.SameAs))];
            return more.IsEmpty && (IsNull || !other.IsNull) && (IsUnknown || !other.IsUnknown) ? this : new Operand(Types.AddRange(more), IsNull || other.IsNull, Problem ?? other.Problem);
        }
    }

    private OperandTypes(CilMethod method, CilType[] locals, List<CilInstruction> code)
    {
        (_method, _locals, _code, _assembly) = (method, locals, code, method.Assembly);
        (_number, _text) = (_assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Int32), _assembly.Types.GetPrimitiveType(PrimitiveTypeCode.String));
    }

    /// <summary>The first instruction that is given one of another type, and what is wrong with it. Null when there is none.</summary>
    /// <param name="method">The method.</param>
    /// <param name="locals">The types of its variables.</param>
    /// <param name="body">Its blocks for exceptions.</param>
    /// <param name="code">Its instructions, or those of a part of it.</param>
    public static (CilInstruction Instruction, string Construct)? FindOther(CilMethod method, CilType[] locals, MethodBodyBlock body, List<CilInstruction> code)
    {
        // A damaged method can have no code. That is refused elsewhere.
        if (code.Count == 0) return null;
        // For .NET that is a damaged method, too, also when no way leads to the instruction.
        int arguments = method.Signature.ParameterTypes.Length + (method.IsStatic ? 0 : 1);
        if (code.FindIndex(i => CilStack.LocalOf(i) >= locals.Length || CilStack.ArgumentOf(i) >= arguments) is >= 0 and var none) return (code[none], NoVariable);
        var types = new OperandTypes(method, locals, code);
        for (int i = 0; i < code.Count; i++) types._at.Add(code[i].Offset, i);
        types.Come(code[0].Offset, []);
        foreach (ExceptionRegion region in body.ExceptionRegions)
        {
            Operand caught = region.Kind == ExceptionRegionKind.Catch && types.Try(() => CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, region.CatchType, method.Context))) is { } type ? new Operand([type]) : Operand.Unknown;
            types.Come(region.HandlerOffset, region.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter ? [caught] : []);
            if (region.Kind == ExceptionRegionKind.Filter) types.Come(region.FilterOffset, [caught]);
        }
        while (types._open.TryPop(out int at))
            if (types.Follow(at) is { } wrong) return (code[at], wrong);
        return null;
    }

    /// <summary>
    /// What another way brings to an instruction is put together with what was there. A jump out of the part of a method that is looked at leads nowhere. False when the two ways bring different numbers of values: one of them can
    /// be a way that the code never takes, and then neither .NET nor the translator looks at it.
    /// </summary>
    private bool Come(int offset, ImmutableArray<Operand> stack)
    {
        if (!_at.TryGetValue(offset, out int at)) return true;
        if (_before.TryGetValue(at, out ImmutableArray<Operand> known))
        {
            if (known.Length != stack.Length) return false;
            ImmutableArray<Operand> both = [.. known.Zip(stack, static (a, b) => a.Or(b))];
            if (both.SequenceEqual(known)) return true;
            stack = both;
        }
        _before[at] = stack;
        _open.Push(at);
        return true;
    }

    /// <summary>Whether the model has the same type for values of other types than this one, which .NET takes for something else. For a class or an interface that is no array in a model, the model mostly says which one it is. For an enumerator it does not, and nothing here asks.</summary>
    private static bool IsAsked(CilType type) => IsStruct(type) || CodeTypes.IsArrayInModels(type);

    /// <summary>Whether it is a struct and no number. What <c>ldtoken</c> gives is none here: the translator knows which one it is.</summary>
    private static bool IsStruct(CilType type)
        => (type.Kind == CilTypeKind.Generic ? type.Element!.IsValueType : type is { Kind: CilTypeKind.Named, IsValueType: true } && type.Text is not ("System.RuntimeTypeHandle" or "System.RuntimeFieldHandle" or "System.RuntimeMethodHandle"))
            && CodeTypes.Underlying(type).Kind != CilTypeKind.Primitive;

    /// <summary>Whether a variable of the type has a reference to an object.</summary>
    public static bool IsObject(CilType type) => type.Kind switch
    {
        CilTypeKind.Primitive => type.Primitive is PrimitiveTypeCode.String or PrimitiveTypeCode.Object,
        CilTypeKind.Named => !type.IsValueType,
        CilTypeKind.Generic => !type.Element!.IsValueType,
        CilTypeKind.Array => true,
        _ => type.Dimensions > 0 || IsBox(type),
    };

    /// <summary>Whether it is a pointer, or a number that was made of one.</summary>
    private static bool IsAddress(CilType type) => type.Kind == CilTypeKind.Primitive ? !IsObject(type) : type is { Kind: CilTypeKind.Other, IsPlace: false } && type.Text.EndsWith('*');

    private static bool IsBox(CilType type) => type.Kind == CilTypeKind.Other && type.Text.StartsWith(Box, StringComparison.Ordinal);

    private const string Box = "box of ";

    /// <summary>The type of an object with a number or struct in it. No signature has one.</summary>
    private static CilType BoxOf(CilType type) => new(CilTypeKind.Other, Box + type.Text) { Element = type };

    /// <summary>Whether a value may be put where one of a type belongs. For the types that are not asked for here, it is asked where the value is used.</summary>
    private bool Fits(Operand value, CilType to)
    {
        to = WithoutMark(to);
        bool isAsked = IsAsked(to.IsPlace ? WithoutMark(to.Element!) : to);
        if (isAsked) _reason ??= value.Problem;
        return (!isAsked || (!value.IsUnknown && !(value.IsNull && (to.IsPlace || IsStruct(to))))) && value.Types.All(t => Fits(t, to));
    }

    private bool Fits(CilType from, CilType to)
    {
        if (ReferenceEquals(from, to)) return true;
        if (from.IsPlace || to.IsPlace)
        {
            // A table in the file of the program is handed over as a pointer.
            if (!to.IsPlace) return !IsAsked(to);
            CilType there = WithoutMark(from.IsPlace ? from.Element! : from), wanted = WithoutMark(to.Element!);
            if (!from.IsPlace && IsAddress(from)) _reason ??= Pointer;
            return !(IsAsked(there) || IsAsked(wanted)) || (from.IsPlace && there.SameAs(wanted));
        }
        if (from.Kind == CilTypeKind.Primitive && to.Kind == CilTypeKind.Primitive) return true;
        if (IsStruct(from) || IsStruct(to)) return from.SameAs(to);
        // Where no array in a model belongs, the model of the place has another type. Only for a number nobody would have to ask.
        return CodeTypes.IsArrayInModels(to) ? Gives(from, to) : to.Kind != CilTypeKind.Primitive || to.Is(PrimitiveTypeCode.Object) || !CodeTypes.IsArrayInModels(from);
    }

    /// <summary>Whether what is at a place, or in an array, is what an instruction names there. Both ways, since it can be read and written.</summary>
    private static bool IsThere(CilType there, CilType named)
        => ReferenceEquals(there, named) || WithoutMark(there) is var at && !(IsAsked(at) || IsAsked(named)) || at.SameAs(named);

    /// <summary>The interfaces that .NET gives to an array <c>T[]</c> for its <c>T</c>.</summary>
    private static readonly FrozenSet<string> InterfacesOfArrays
        = new[] { "IList`1", "ICollection`1", "IEnumerable`1", "IReadOnlyList`1", "IReadOnlyCollection`1" }.Select(static n => "System.Collections.Generic." + n).ToFrozenSet();

    /// <summary>A name can lead to ever longer ones, when a class is derived from one with itself as the type argument of a type argument.</summary>
    private const int MostAbove = 500, MostInside = 50;

    /// <summary>Whether .NET gives a reference of one type where one of another belongs, without a question.</summary>
    /// <param name="method">The method with the code that does so.</param>
    /// <param name="from">The type of the reference.</param>
    /// <param name="to">The type that belongs there.</param>
    public static bool IsGiven(CilMethod method, CilType from, CilType to) => new OperandTypes(method, [], []).Gives(from, to);

    /// <summary>
    /// Whether .NET gives a reference of one type where one of another belongs, without a question: to an object of a class that is derived from the other or has that interface, to an array for the interfaces that arrays have, and to an
    /// array of a class for one of its base class.
    /// </summary>
    private bool Gives(CilType from, CilType to, int inside = 0)
    {
        if (inside > MostInside) return false;
        if (to.Is(PrimitiveTypeCode.Object) || from.SameAs(to)) return true;
        if (from.Kind == CilTypeKind.Array)
        {
            return to.Kind == CilTypeKind.Array ? GivesInside(from.Element!, to.Element!, inside)
                : to.Kind == CilTypeKind.Generic && InterfacesOfArrays.Contains(to.Element!.Text) && CodeTypes.IsOfNet(to.Element) && GivesInside(from.Element!, to.Arguments[0], inside);
        }
        if (to.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return false;
        var seen = new HashSet<string>();
        var open = new Stack<CilType>([IsBox(from) ? from.Element! : from]);
        while (open.TryPop(out CilType? next) && seen.Count < MostAbove)
        {
            if (next.Kind is not (CilTypeKind.Primitive or CilTypeKind.Named or CilTypeKind.Generic) || !seen.Add(next.Key)) continue;
            if (IsOne(next, to, inside)) return true;
            (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(next, _assembly);
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
            var context = new CilContext(next.Arguments, []);
            foreach (InterfaceImplementationHandle above in definition.GetInterfaceImplementations()) open.Push(CilMethod.TypeAt(assembly, assembly.Metadata.GetInterfaceImplementation(above).Interface, context));
            if (!definition.BaseType.IsNil) open.Push(CilMethod.TypeAt(assembly, definition.BaseType, context));
        }
        return false;
    }

    /// <summary>The same for what stands in an array, or for a type parameter. There a number stays what it is, and a reference is not boxed.</summary>
    private bool GivesInside(CilType from, CilType to, int inside) => from.SameAs(to) || (IsObject(from) && IsObject(to) && Gives(from, to, inside + 1));

    /// <summary>Whether two types are one, or the same interface of which one can stand for the other (<c>in</c> and <c>out</c>).</summary>
    private bool IsOne(CilType from, CilType to, int inside)
    {
        if (from.SameAs(to)) return true;
        if (from.Kind != CilTypeKind.Generic || to.Kind != CilTypeKind.Generic || from.Arguments.Length != to.Arguments.Length || !from.Element!.SameAs(to.Element!)) return false;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(to, _assembly);
        int i = 0;
        foreach (GenericParameterHandle parameter in assembly.Metadata.GetTypeDefinition(handle).GetGenericParameters())
        {
            (CilType given, CilType wanted) = (from.Arguments[i], to.Arguments[i++]);
            if (!((assembly.Metadata.GetGenericParameter(parameter).Attributes & GenericParameterAttributes.VarianceMask) switch
            {
                GenericParameterAttributes.Covariant => GivesInside(given, wanted, inside),
                GenericParameterAttributes.Contravariant => GivesInside(wanted, given, inside),
                _ => given.SameAs(wanted),
            })) return false;
        }
        return true;
    }

    /// <summary>What an instruction makes of the stack. It says what is wrong when it is given a value that does not belong there.</summary>
    private string? Follow(int at)
    {
        CilInstruction instruction = _code[at];
        ImmutableArray<Operand> before = _before[at];
        ILOpCode operation = instruction.Operation;
        // No model has these, and nothing behind them is reached by them.
        if (operation is ILOpCode.Calli or ILOpCode.Jmp) return null;
        if (operation == ILOpCode.Ret)
        {
            CilType returns = WithoutMark(_method.Signature.ReturnType);
            return before.Length != (returns.Is(PrimitiveTypeCode.Void) ? 0 : 1) ? OtherDepth : before.Length == 0 || Fits(before[0], returns) ? null : OtherType;
        }

        (int takes, int puts) = CilStack.Of(_assembly, instruction);
        if (takes > before.Length) return OtherDepth;
        ImmutableArray<Operand> given = before[^takes..], rest = before[..^takes];
        _reason = null;
        if (!Accepts(instruction, given, at)) return _reason ?? OtherType;
        ImmutableArray<Operand> after = operation is ILOpCode.Leave or ILOpCode.Leave_s ? [] : operation == ILOpCode.Dup ? before.Add(before[^1]) : puts == 0 ? rest : rest.Add(MadeBy(instruction, given));
        bool isSame = !instruction.IsBranch || Come((int)instruction.Operand, after);
        foreach (int target in instruction.Targets) isSame &= Come(target, after);
        if (instruction.FallsThrough) isSame &= Come(instruction.Next, after);
        return isSame ? null : OtherDepth;
    }

    /// <summary>Whether an instruction is given what it takes. An instruction that is not named here takes numbers, and what is none has another type in the model, but for a struct.</summary>
    private bool Accepts(CilInstruction instruction, ImmutableArray<Operand> given, int at)
    {
        switch (instruction.Operation)
        {
            case ILOpCode.Dup or ILOpCode.Pop:
                return true;
            case var store when CilStack.IsStore(store):
                return Fits(given[0], CilStack.LocalOf(instruction) is { } variable ? _locals[variable] : ArgumentAt(CilStack.ArgumentOf(instruction)!.Value));
            case ILOpCode.Ldfld or ILOpCode.Ldflda:
                return IsWhole(given[0], instruction);
            case ILOpCode.Stfld:
                return IsWhole(given[0], instruction) && (Try(() => TypeOfField(instruction)) is not { } field || Fits(given[1], field));
            case ILOpCode.Stsfld:
                return Try(() => TypeOfField(instruction)) is not { } shared || Fits(given[0], shared);
            case ILOpCode.Stobj:
                return Try(() => Named(instruction)) is not { } written || (Fits(given[0], PlaceOf(written)) && Fits(given[1], written));
            case ILOpCode.Ldobj or ILOpCode.Initobj or ILOpCode.Cpobj:
                return Try(() => Named(instruction)) is not { } read || given.All(g => Fits(g, PlaceOf(read)));
            case ILOpCode.Stind_ref:
                return Places(given[0]) is { } into ? into.All(t => !IsStruct(t) && Fits(given[1], t)) : Fits(given[1], _number);
            case ILOpCode.Ldind_ref:
                return Places(given[0]) is not { } from || !from.Any(IsStruct);
            case (>= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_r8) or (>= ILOpCode.Stind_i1 and <= ILOpCode.Stind_r8) or ILOpCode.Stind_i:
                return !(Places(given[0]) ?? []).Any(IsAsked) && given.Skip(1).All(g => Fits(g, _number));
            case ILOpCode.Ldlen:
                return ElementsOf(given[0]) is not null;
            case ILOpCode.Ldelem or ILOpCode.Ldelema:
                return ElementsOf(given[0]) is { } read2 && (Try(() => Named(instruction)) is not { } element || read2.All(t => IsThere(t, element)));
            case ILOpCode.Stelem:
                return ElementsOf(given[0]) is { } written2 && (Try(() => Named(instruction)) is not { } kept || (written2.All(t => IsThere(t, kept)) && Fits(given[2], kept)));
            case ILOpCode.Ldelem_ref:
                return ElementsOf(given[0]) is { } objects && !objects.Any(IsStruct);
            case ILOpCode.Stelem_ref:
                return ElementsOf(given[0]) is { } places && places.All(t => !IsStruct(t) && Fits(given[2], t));
            case >= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_r8:
                return ElementsOf(given[0]) is { } numbers && !numbers.Any(IsAsked);
            case >= ILOpCode.Stelem_i and <= ILOpCode.Stelem_r8:
                return ElementsOf(given[0]) is { } others && !others.Any(IsAsked) && Fits(given[2], _number);
            case ILOpCode.Box:
                return Try(() => Named(instruction)) is not { } boxed || Fits(given[0], boxed);
            case ILOpCode.Castclass:
                return given[0].Types.All(IsObject) && (Try(() => Named(instruction)) is not { } wanted || IsObject(wanted));
            case ILOpCode.Isinst or ILOpCode.Unbox or ILOpCode.Unbox_any or ILOpCode.Throw:
                return given[0].Types.All(IsObject);
            case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                if (Try(() => Called(instruction)) is not { } called) return true;
                int first = given.Length - called.Signature.ParameterTypes.Length;
                for (int i = first; i < given.Length; i++)
                    if (!Fits(given[i], called.Signature.ParameterTypes[i - first])) return false;
                return first != 1 || instruction.Operation == ILOpCode.Newobj || Try(called.Owner) is not { } owner || IsObjectOf(given[0], owner, CilStack.TypeBefore(_code, at));
            // These ask whether two references are one, or whether there is an object.
            case ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s or ILOpCode.Beq or ILOpCode.Beq_s or ILOpCode.Bne_un or ILOpCode.Bne_un_s or ILOpCode.Ceq or ILOpCode.Cgt_un:
                return !given.Any(static g => g.Types.Any(IsStruct));
            default:
                return given.All(g => Fits(g, _number));
        }
    }

    /// <summary>
    /// Whether a method can be called on this. One of a struct is called on the place of one. <c>constrained.</c> names the type of a place, of which what is there is the object, or of a struct its box: then the method is one of an interface
    /// or a base class.
    /// </summary>
    private bool IsObjectOf(Operand value, CilType owner, CilInstruction? constrained)
    {
        bool isStruct = owner.IsValueType || owner.Element is { IsValueType: true } || (owner.Kind == CilTypeKind.Primitive && !IsObject(owner));
        if (constrained is null) return Fits(value, isStruct ? PlaceOf(owner) : owner);
        if (Try(() => Named(constrained.Value)) is not { } named) return true;
        _reason ??= value.Problem;
        return !isStruct && !value.IsNull && !value.IsUnknown && value.Types.All(t => t.IsPlace && WithoutMark(t.Element!).SameAs(named)) && Fits(new Operand([IsObject(named) ? named : BoxOf(named)]), owner);
    }

    /// <summary>Whether a field can be read or written in this: an object, a struct, or the place of one.</summary>
    private bool IsWhole(Operand value, CilInstruction instruction)
    {
        if (Try(() => OwnerOfField(instruction)) is not { } owner) return true;
        _reason ??= value.Problem ?? (value.Types.Any(IsAddress) ? Pointer : null);
        if (!IsAsked(owner)) return !value.Types.Any(t => IsAsked(t.IsPlace ? WithoutMark(t.Element!) : t));
        return !value.IsUnknown && !(value.IsNull && IsStruct(owner)) && value.Types.All(t => t.IsPlace ? IsStruct(owner) && WithoutMark(t.Element!).SameAs(owner) : t.SameAs(owner));
    }

    /// <summary>What is at the places that a reference can lead to. Null when it can be something else.</summary>
    private CilType[]? Places(Operand value) => IsKnown(value) && !value.IsNull && value.Types.All(static t => t.IsPlace) ? [.. value.Types.Select(static t => WithoutMark(t.Element!))] : null;

    /// <summary>The types of the elements of what can only be an array or null. Null when it can be something else.</summary>
    private CilType[]? ElementsOf(Operand value) => IsKnown(value) && value.Types.All(static t => t.Kind == CilTypeKind.Array) ? [.. value.Types.Select(static t => WithoutMark(t.Element!))] : null;

    private bool IsKnown(Operand value)
    {
        _reason ??= value.Problem;
        return !value.IsUnknown;
    }

    private Operand MadeBy(CilInstruction instruction, ImmutableArray<Operand> given)
    {
        switch (instruction.Operation)
        {
            case ILOpCode.Ldnull:
                return Operand.Null;
            case ILOpCode.Ldstr:
                return new Operand([_text]);
            case ILOpCode.Ldelem_ref:
                return ElementsOf(given[0]) is { Length: > 0 } elements ? new Operand([.. elements]) : Operand.Unknown;
            case ILOpCode.Ldind_ref:
                return Places(given[0]) is { } places ? new Operand([.. places]) : Operand.Unknown;
            case ILOpCode.Isinst or ILOpCode.Box:
                return Try(() => Named(instruction)) is { } inside ? new Operand([IsObject(inside) ? inside : BoxOf(inside)], isNull: true) : new Operand([], problem: _problem ?? OtherType);
        }
        CilType? type = instruction.Operation switch
        {
            _ when CilStack.LocalOf(instruction) is { } local => instruction.Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s ? PlaceOf(_locals[local]) : _locals[local],
            _ when CilStack.ArgumentOf(instruction) is { } argument => instruction.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s ? PlaceOf(ArgumentAt(argument)) : ArgumentAt(argument),
            ILOpCode.Ldfld or ILOpCode.Ldsfld => Try(() => TypeOfField(instruction)),
            ILOpCode.Ldflda or ILOpCode.Ldsflda => Try(() => TypeOfField(instruction)) is { } field ? PlaceOf(field) : null,
            ILOpCode.Newarr => Try(() => Named(instruction)) is { } element ? _assembly.Types.GetSZArrayType(element) : null,
            ILOpCode.Ldelema or ILOpCode.Unbox => Try(() => Named(instruction)) is { } there ? PlaceOf(there) : null,
            ILOpCode.Ldelem or ILOpCode.Ldobj or ILOpCode.Castclass or ILOpCode.Unbox_any => Try(() => Named(instruction)),
            ILOpCode.Newobj => Try(() => Called(instruction))?.Owner(),
            ILOpCode.Call or ILOpCode.Callvirt => Try(() => Called(instruction))?.Signature.ReturnType,
            _ => _number,
        };
        return type is null ? new Operand([], problem: _problem ?? OtherType) : new Operand([WithoutMark(type)]);
    }

    /// <summary>What the signature of a parameter says. An object of a method is a reference to it, or to the place of a struct.</summary>
    private CilType ArgumentAt(int argument)
    {
        if (_method.IsStatic) return WithoutMark(_method.Signature.ParameterTypes[argument]);
        if (argument > 0) return WithoutMark(_method.Signature.ParameterTypes[argument - 1]);
        CilType type = _method.Parameters[0].Type;
        type = type.Kind == CilTypeKind.Generic ? type with { Element = CodeTypes.AsInSignature(type.Element!) } : CodeTypes.AsInSignature(type);
        return CodeTypes.IsStruct(_assembly, _method.DeclaringType) ? PlaceOf(type) : type;
    }

    private CilType PlaceOf(CilType type) => _assembly.Types.GetByReferenceType(WithoutMark(type));

    /// <summary>The type without what a signature says beside it, such as that a caller may not write there, or that the object stays where it is.</summary>
    private static CilType WithoutMark(CilType type)
    {
        while (type.Element is { } marked && (type.Modifier is not null || (type.Kind == CilTypeKind.Other && type.Text.StartsWith("pinned ", StringComparison.Ordinal))))
        {
            // With the mark of `in`, it is the place itself that has the mark.
            if (type.IsPlace) return marked.Kind == CilTypeKind.Other && marked.IsPlace ? marked : new CilType(CilTypeKind.Other, marked.Text + "&") { Element = marked, IsPlace = true };
            type = marked;
        }
        return type;
    }

    private CilType Named(CilInstruction instruction) => CodeTypes.AsInSignature(CilMethod.TypeAt(_assembly, CilStack.TokenOf(instruction), _method.Context));

    private CilType TypeOfField(CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        if (token.Kind == HandleKind.FieldDefinition) return WithoutMark(_assembly.Metadata.GetFieldDefinition((FieldDefinitionHandle)token).DecodeSignature(_assembly.Types, _method.Context));
        MemberReference reference = ReferenceAt(token);
        return WithoutMark(reference.DecodeFieldSignature(_assembly.Types, new CilContext(CilMethod.TypeAt(_assembly, reference.Parent, _method.Context).Arguments, [])));
    }

    /// <summary>The type of which an object or a struct has a field.</summary>
    private CilType OwnerOfField(CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        EntityHandle owner = token.Kind == HandleKind.FieldDefinition ? _assembly.Metadata.GetFieldDefinition((FieldDefinitionHandle)token).GetDeclaringType() : ReferenceAt(token).Parent;
        return CodeTypes.AsInSignature(CilMethod.TypeAt(_assembly, owner, _method.Context));
    }

    /// <summary>The signature of a called method with the types that stand for its type parameters, and the type that it belongs to.</summary>
    private sealed record CalledMethod(MethodSignature<CilType> Signature, Func<CilType> Owner);

    private CalledMethod Called(CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        IReadOnlyList<CilType> ofMethod = [];
        if (token.Kind == HandleKind.MethodSpecification)
        {
            MethodSpecification specification = _assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)token);
            (ofMethod, token) = (specification.DecodeSignature(_assembly.Types, _method.Context), specification.Method);
        }
        if (token.Kind == HandleKind.MethodDefinition)
        {
            MethodDefinition definition = _assembly.Metadata.GetMethodDefinition((MethodDefinitionHandle)token);
            return new CalledMethod(definition.DecodeSignature(_assembly.Types, new CilContext(_method.Context.OfType, ofMethod)), () => CodeTypes.AsInSignature(CilMethod.TypeAt(_assembly, definition.GetDeclaringType(), _method.Context)));
        }
        MemberReference reference = ReferenceAt(token);
        if (reference.Parent.Kind == HandleKind.MethodDefinition) throw new NotModeledException("a method with a variable number of arguments");
        CilType owner = CilMethod.TypeAt(_assembly, reference.Parent, _method.Context);
        return new CalledMethod(reference.DecodeMethodSignature(_assembly.Types, new CilContext(owner.Arguments, ofMethod)), () => CodeTypes.AsInSignature(owner));
    }

    /// <summary>In damaged code, a token can be one of anything.</summary>
    private MemberReference ReferenceAt(EntityHandle token)
        => token.Kind == HandleKind.MemberReference ? _assembly.Metadata.GetMemberReference((MemberReferenceHandle)token) : throw new NotModeledException("code that cannot be read");

    /// <summary>A type that cannot be read is no type here. Where the translator comes to the instruction, it says so.</summary>
    private T? Try<T>(Func<T> read) where T : class
    {
        try
        {
            return read();
        }
        catch (NotModeledException problem)
        {
            _problem = problem.Construct;
            return null;
        }
    }
}
