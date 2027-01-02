// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <remarks>
/// What the constructor of an exception does. A model says nothing of it, so it has to do nothing that a model would have to say. It may hand arguments and constants on to the constructor of its base class, calculate without
/// an exception, write fields of its own object, and put together a text of values that .NET itself writes. Only the forms for that are named here, and of each value it is known where it comes from and of which type it is.
/// Everything else has no model. And of each text it is known how many characters it has at most, if there is a reason to say so: where the end of the memory is caught, one that could be too long for .NET has no model.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private const string CoreLibrary = "System.Private.CoreLib", Messages = "System.SR";

    /// <summary>How many constructors may stand between an exception and <c>System.Exception</c>.</summary>
    private const int MostConstructors = 9;

    /// <summary>Where a value in the constructor of an exception comes from.</summary>
    private enum Origin
    {
        /// <summary>A local variable that is not written on every way, or not with the same thing. Nothing can be done with what is in it.</summary>
        Unwritten,

        /// <summary>The exception itself.</summary>
        This,

        /// <summary>An argument, a field, a constant, or what was calculated from them.</summary>
        Value,

        Null,

        /// <summary>A text that stands in the code.</summary>
        Literal,

        /// <summary>A number of 32 bits that stands in the code.</summary>
        Number,

        InvariantCulture,

        /// <summary>A message of .NET itself, with a place for each value that goes into it.</summary>
        Message,

        /// <summary>A number or a struct in an object.</summary>
        Boxed,

        /// <summary>The address of a variable.</summary>
        Variable,

        /// <summary>An interpolated text that has begun. It stays in its variable: a copy would give the same array back to .NET a second time.</summary>
        Interpolation,
    }

    /// <param name="Origin">Where it comes from.</param>
    /// <param name="Type">Its type, and for an address that of the variable. Null has none.</param>
    /// <param name="Text">The text that stands in the code.</param>
    /// <param name="Boxed">The type of what is in a box.</param>
    /// <param name="Number">The number that stands in the code, or that of the local variable an address leads to. It is -1 for an argument.</param>
    /// <param name="Most">How many characters a text has at most, where there is a reason to say so. Without one it can be of any length.</param>
    private readonly record struct Given(Origin Origin, CilType? Type = null, string? Text = null, KnownType? Boxed = null, int Number = 0, int? Most = null);

    /// <summary>
    /// How many characters the longest text has at most that the constructors of an exception make, as in <c>: Exception("no row " + name)</c>, and all together that they put into interpolated texts. Each instruction of
    /// them runs once at most.
    /// </summary>
    private int _mostInException, _writtenInException;

    /// <summary>Whether the constructor of an exception does nothing but what is named here.</summary>
    /// <param name="constructor">The constructor.</param>
    /// <param name="most">How many characters each argument has at most.</param>
    private bool IsPureExceptionConstructor(CilMethod constructor, int[] most)
    {
        _mostInException = _writtenInException = 0;
        try
        {
            FollowExceptionConstructor(constructor, most, constructor, []);
            return true;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <param name="constructor">The constructor, or one that it calls for the same object.</param>
    /// <param name="most">How many characters each argument has at most.</param>
    /// <param name="first">The constructor of the exception that is made.</param>
    /// <param name="before">Those that have been followed.</param>
    /// <exception cref="NotModeledException">It does something else.</exception>
    private void FollowExceptionConstructor(CilMethod constructor, int[] most, CilMethod first, HashSet<CilMethod> before)
    {
        if (!IsExceptionType(constructor.Assembly, constructor.DeclaringType) || HasSerializationParameter(constructor)) throw Other("another constructor");
        if (constructor.Assembly.Name == CoreLibrary && constructor.TypeName == "System.Exception") return;
        TypeDefinition type = constructor.Assembly.Metadata.GetTypeDefinition(constructor.DeclaringType);
        if (before.Count >= MostConstructors || !before.Add(constructor)) throw Other("too many constructors");
        if (constructor.IsOpen || constructor.Address == 0 || type.GetGenericParameters().Count > 0) throw Other("a generic exception");
        if ((constructor.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged | MethodImplAttributes.Synchronized)) != 0) throw Other("a constructor without CIL");
        if (HasStaticConstructor(constructor.Assembly, type)) _assembly.Library.StaticFields.RequireNoEffect(constructor.Assembly, constructor.DeclaringType, _models);

        MethodBodyBlock body = constructor.BodyToFollow();
        List<CilInstruction> code = CilCode.Read(body.GetILReader(), constructor.Display);
        if (code.Count == 0 || body.ExceptionRegions.Length > 0) throw Other("a try block");
        CilType[] types = constructor.LocalsOf(body);
        CilType @int = Primitive(PrimitiveTypeCode.Int32), @string = Primitive(PrimitiveTypeCode.String);

        // Every jump goes forward, so each way to an instruction has been followed before it.
        HashSet<int> offsets = [.. code.Select(static i => i.Offset)];
        var ways = new Dictionary<int, (Given[] Stack, Given[] Locals)> { [code[0].Offset] = ([], new Given[types.Length]) };
        for (int at = 0; at < code.Count; at++)
        {
            CilInstruction instruction = code[at];
            if (!ways.TryGetValue(instruction.Offset, out (Given[] Stack, Given[] Locals) way)) continue;
            var stack = new List<Given>(way.Stack);
            Given[] locals = [.. way.Locals];
            Follow(instruction, stack, locals);
            if (instruction.Operation == ILOpCode.Ret) continue;
            foreach (int target in instruction.IsBranch ? [(int)instruction.Operand] : instruction.Targets)
            {
                if (target <= instruction.Offset || !offsets.Contains(target)) throw Other("a loop");
                Come(target, stack, locals);
            }
            if (instruction.FallsThrough) Come(at + 1 < code.Count ? code[at + 1].Offset : throw Other("code without an end"), stack, locals);
        }

        void Come(int offset, List<Given> stack, Given[] locals)
        {
            if (!ways.TryGetValue(offset, out (Given[] Stack, Given[] Locals) other)) ways.Add(offset, ([.. stack], [.. locals]));
            else if (other.Stack.Length != stack.Count) throw Other("a stack of different heights");
            else
            {
                for (int i = 0; i < stack.Count; i++)
                    if ((other.Stack[i] = Meet(other.Stack[i], stack[i])).Origin == Origin.Unwritten) throw Other("another value on each way");
                for (int i = 0; i < locals.Length; i++) other.Locals[i] = Meet(other.Locals[i], locals[i]);
            }
        }

        // What is not written on one of two ways is not written after them.
        Given Meet(Given one, Given other)
        {
            if (one.Origin is Origin.Unwritten || other.Origin is Origin.Unwritten) return default;
            if (one with { Type = null } == other with { Type = null } && (one.Type is null || one.Type.SameAs(other.Type!))) return one;
            if (!IsPlain(one) || !IsPlain(other)) return default;
            int? longer = one.Most is { } a && other.Most is { } b ? Math.Max(a, b) : null;
            if (one.Type is null || other.Type is null) return IsReference(one) && IsReference(other) ? new Given(Origin.Value, one.Type ?? other.Type, Most: longer) : default;
            if (one.Type.SameAs(other.Type)) return new Given(Origin.Value, one.Type, Most: longer);
            if (SizeOf(one.Type) is { } size && size == SizeOf(other.Type)) return new Given(Origin.Value, one.Type);
            return IsReference(one) && IsReference(other) ? new Given(Origin.Value, Primitive(PrimitiveTypeCode.Object), Most: longer) : default;
        }

        void Follow(CilInstruction instruction, List<Given> stack, Given[] locals)
        {
            switch (instruction.Operation)
            {
                case ILOpCode.Nop or ILOpCode.Br or ILOpCode.Br_s:
                    return;
                case ILOpCode.Dup:
                    Given top = Take();
                    stack.AddRange([top, top]);
                    return;
                case ILOpCode.Pop:
                    Take();
                    return;
                case ILOpCode.Ret:
                    if (stack.Count != 0) throw Other("a constructor that gives something");
                    return;

                case ILOpCode.Ldarga or ILOpCode.Ldarga_s:
                    stack.Add(new Given(Origin.Variable, Argument(instruction), Number: -1));
                    return;
                case ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                    stack.Add(new Given(Origin.Variable, types[Local(instruction)], Number: Local(instruction)));
                    return;
                case ILOpCode.Ldarg or ILOpCode.Ldarg_s or (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3):
                    stack.Add(CilStack.ArgumentOf(instruction) is > 0 and { } number ? OfArgument(Argument(instruction), most[number - 1]) : new Given(Origin.This));
                    return;
                case ILOpCode.Ldloc or ILOpCode.Ldloc_s or (>= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3):
                    stack.Add(locals[Local(instruction)] is var there && (there.Origin == Origin.This || IsPlain(there)) ? there : throw Other("a variable that is read before it is written"));
                    return;
                case ILOpCode.Stloc or ILOpCode.Stloc_s or (>= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3):
                    locals[Local(instruction)] = For(types[Local(instruction)], Take());
                    return;
                case ILOpCode.Initobj:
                    if (Take() is not { Origin: Origin.Variable, Type: { } empty, Number: var emptied } || IsInterpolatedStringHandler(empty) || !Named(instruction).SameAs(empty)) throw Other(instruction);
                    if (emptied >= 0) locals[emptied] = new Given(Origin.Value, empty);
                    return;

                case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8:
                    stack.Add(new Given(Origin.Number, @int, Number: instruction.Operation - ILOpCode.Ldc_i4_0));
                    return;
                case ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s:
                    stack.Add(new Given(Origin.Number, @int, Number: (int)instruction.Operand));
                    return;
                case ILOpCode.Ldc_i8:
                    stack.Add(new Given(Origin.Value, Primitive(PrimitiveTypeCode.Int64)));
                    return;
                case ILOpCode.Ldc_r4 or ILOpCode.Ldc_r8:
                    stack.Add(new Given(Origin.Value, Primitive(PrimitiveTypeCode.Double)));
                    return;
                case ILOpCode.Ldnull:
                    stack.Add(new Given(Origin.Null, Most: 0));
                    return;
                case ILOpCode.Ldstr:
                    string literal = constructor.Assembly.Metadata.GetUserString(MetadataTokens.UserStringHandle((int)instruction.Operand & 0xffffff));
                    stack.Add(new Given(Origin.Literal, @string, literal, Most: literal.Length));
                    return;
                case ILOpCode.Ldsfld:
                    stack.Add(new Given(Origin.Value, TypeOfKnownField(constructor.Assembly, CilStack.TokenOf(instruction), out int? length), Most: length));
                    return;

                case ILOpCode.Ldfld:
                    if (Take().Origin != Origin.This) throw Other(instruction);
                    stack.Add(new Given(Origin.Value, TypeOfOwnField(constructor.Assembly, CilStack.TokenOf(instruction), constructor)));
                    return;
                case ILOpCode.Stfld:
                    Given stored = Take();
                    if (Take().Origin != Origin.This) throw Other(instruction);
                    For(TypeOfOwnField(constructor.Assembly, CilStack.TokenOf(instruction), constructor), stored);
                    return;

                case ILOpCode.Box:
                    CilType boxed = Named(instruction);
                    For(boxed, Take());
                    if (IsReference(boxed) || KnownType.TryFrom(constructor.Assembly, boxed) is not { } known) throw Other(instruction);
                    stack.Add(new Given(Origin.Boxed, Primitive(PrimitiveTypeCode.Object), Boxed: known));
                    return;
                case ILOpCode.Neg or ILOpCode.Not:
                    stack.Add(new Given(Origin.Value, NumberFor(Take()) is var negated && (instruction.Operation == ILOpCode.Neg || SizeOf(negated) != PrimitiveTypeCode.Double) ? negated : throw Other(instruction)));
                    return;
                case ILOpCode.Conv_i1 or ILOpCode.Conv_u1 or ILOpCode.Conv_i2 or ILOpCode.Conv_u2 or ILOpCode.Conv_i4 or ILOpCode.Conv_u4:
                    NumberFor(Take());
                    stack.Add(new Given(Origin.Value, @int));
                    return;
                case ILOpCode.Conv_i8 or ILOpCode.Conv_u8:
                    NumberFor(Take());
                    stack.Add(new Given(Origin.Value, Primitive(PrimitiveTypeCode.Int64)));
                    return;
                case ILOpCode.Conv_r4 or ILOpCode.Conv_r8 or ILOpCode.Conv_r_un:
                    NumberFor(Take());
                    stack.Add(new Given(Origin.Value, Primitive(PrimitiveTypeCode.Double)));
                    return;
                case ILOpCode.Shl or ILOpCode.Shr or ILOpCode.Shr_un:
                    if (SizeOf(NumberFor(Take())) != PrimitiveTypeCode.Int32 || NumberFor(Take()) is not { } shifted || SizeOf(shifted) == PrimitiveTypeCode.Double) throw Other(instruction);
                    stack.Add(new Given(Origin.Value, shifted));
                    return;
                case ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul:
                    stack.Add(new Given(Origin.Value, Pair(Take(), Take())));
                    return;
                case ILOpCode.And or ILOpCode.Or or ILOpCode.Xor:
                    stack.Add(new Given(Origin.Value, Pair(Take(), Take()) is var bits && SizeOf(bits) != PrimitiveTypeCode.Double ? bits : throw Other(instruction)));
                    return;

                case ILOpCode.Ceq or ILOpCode.Cgt_un:
                    Compare(Take(), Take());
                    stack.Add(new Given(Origin.Value, @int));
                    return;
                case ILOpCode.Cgt or ILOpCode.Clt or ILOpCode.Clt_un:
                    Pair(Take(), Take());
                    stack.Add(new Given(Origin.Value, @int));
                    return;
                case ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                    if (Take() is var asked && !IsReference(asked)) NumberFor(asked);
                    return;
                case ILOpCode.Beq or ILOpCode.Beq_s or ILOpCode.Bne_un or ILOpCode.Bne_un_s:
                    Compare(Take(), Take());
                    return;
                case ILOpCode.Blt or ILOpCode.Blt_s or ILOpCode.Blt_un or ILOpCode.Blt_un_s or ILOpCode.Bgt or ILOpCode.Bgt_s or ILOpCode.Bgt_un or ILOpCode.Bgt_un_s
                    or ILOpCode.Bge or ILOpCode.Bge_s or ILOpCode.Bge_un or ILOpCode.Bge_un_s or ILOpCode.Ble or ILOpCode.Ble_s or ILOpCode.Ble_un or ILOpCode.Ble_un_s:
                    Pair(Take(), Take());
                    return;
                case ILOpCode.Switch:
                    if (SizeOf(NumberFor(Take())) != PrimitiveTypeCode.Int32) throw Other(instruction);
                    return;

                case ILOpCode.Newobj:
                {
                    CilMethod called = Called(instruction);
                    TakeFor(called);
                    if (!IsOfNullable(called)) throw Other(instruction);
                    stack.Add(new Given(Origin.Value, OwnerOf(called)));
                    return;
                }
                case ILOpCode.Call or ILOpCode.Callvirt:
                {
                    CilMethod called = Called(instruction);
                    Given[] given = TakeFor(called);
                    CilType returns = called.Signature.ReturnType;
                    if (called.IsStatic ? !CallsPureFunction(called, given)
                        : Take() is var on && !(on.Origin == Origin.This ? CallsOnItself(called, given, instruction.Operation == ILOpCode.Callvirt) : on.Origin == Origin.Variable && CallsOnVariable(called, given, on, locals))) throw Other(instruction);
                    int? made = IsString(returns) || called.TypeName == Interpolation ? MostJoined(called, given) : null;
                    if (!called.IsConstructor && !returns.Is(PrimitiveTypeCode.Void)) stack.Add(new Given(called is { TypeName: Culture, Name: "get_InvariantCulture" } ? Origin.InvariantCulture : IsMessage(called) ? Origin.Message : Origin.Value, returns, Most: made));
                    return;
                }
                default:
                    throw Other(instruction);
            }

            Given Take()
            {
                if (stack.Count == 0) throw Other("an empty stack");
                Given last = stack[^1];
                stack.RemoveAt(stack.Count - 1);
                return last;
            }

            // What a method takes, each of the type that it asks for.
            Given[] TakeFor(CilMethod called)
            {
                var given = new Given[called.Signature.ParameterTypes.Length];
                for (int i = given.Length - 1; i >= 0; i--) given[i] = For(called.Signature.ParameterTypes[i], Take());
                return given;
            }

            CilType Pair(Given right, Given left) => NumberFor(left) is var type && SizeOf(type) == SizeOf(NumberFor(right)) ? type : throw Other(instruction);

            void Compare(Given right, Given left)
            {
                if (!IsReference(left) || !IsReference(right)) Pair(right, left);
            }
        }

        // A call of a method that has no object.
        bool CallsPureFunction(CilMethod called, Given[] given) => called switch
        {
            { Assembly.Name: CoreLibrary, TypeName: Culture, Name: "get_InvariantCulture" } => true,
            { Assembly.Name: CoreLibrary, TypeName: "System.String", Name: "IsNullOrEmpty" } => true,
            { Assembly.Name: CoreLibrary, TypeName: "System.String", Name: "Concat" } => called.Signature.ParameterTypes.All(IsString),
            { Assembly.Name: CoreLibrary, TypeName: "System.String", Name: "Format" } => IsSafeExceptionCtorFormat(called, given),
            // The messages of .NET itself. What stands in them is written in the same way.
            { Assembly.IsPartOfDotnet: true, TypeName: Messages } => IsMessage(called) || (called.Name == "Format" && given is [{ Origin: Origin.Message }, ..] && given.Skip(1).All(static g => (g.Type is { } text && IsString(text)) || IsWrittenInMessage(g, false))),
            _ => false,
        };

        // A call on the exception itself: the constructor of its base class or another one of its own, a setter of System.Exception, or a method that does nothing but write a field.
        bool CallsOnItself(CilMethod called, Given[] given, bool isVirtual)
        {
            if (called.IsConstructor)
            {
                if (!IsOrDerivesFrom(constructor, called.Assembly, called.DeclaringType)) return false;
                FollowExceptionConstructor(called, [.. given.Select((g, i) => MostOf(g, called.Signature.ParameterTypes[i]))], first, before);
                return true;
            }
            if (called is { Assembly.Name: CoreLibrary, TypeName: "System.Exception", Name: "set_HResult" or "set_Source" or "set_HelpLink" }) return !isVirtual || !called.IsOverridable || !IsReplaced(called, first);
            return (!isVirtual || !called.IsOverridable) && called.Assembly == constructor.Assembly && called.DeclaringType == constructor.DeclaringType && called.Address != 0
                && FieldSetBy(called.CodeToFollow()) is { } written && For(TypeOfOwnField(called.Assembly, CilStack.TokenOf(written), constructor), new Given(Origin.Value, called.Signature.ParameterTypes[0])) is var _;
        }

        // A call on a variable: a number that can be missing, the text of a number, or a part of an interpolated text.
        bool CallsOnVariable(CilMethod called, Given[] given, Given on, Given[] locals)
        {
            if (!OwnerOf(called).SameAs(on.Type!)) return false;
            bool isLocal = on.Number >= 0;
            if (IsInterpolatedStringHandler(on.Type!))
            {
                if (!isLocal || (!called.IsConstructor && locals[on.Number].Origin != Origin.Interpolation) || !OnlyWritesText(called, given)) return false;
                if (called.IsConstructor) locals[on.Number] = new Given(Origin.Interpolation);
                return true;
            }
            if (called.IsConstructor)
            {
                if (!isLocal || !IsOfNullable(called)) return false;
                locals[on.Number] = new Given(Origin.Value, on.Type);
                return true;
            }
            return called.Name == "ToString" && given.Length == 0 && Numbers.Contains(called.TypeName) && called.Assembly.Name == CoreLibrary && (!isLocal || IsPlain(locals[on.Number]));
        }

        // The value, when one of its type belongs there.
        Given For(CilType type, Given given)
        {
            if (given.Origin == Origin.This && IsReference(type) && OperandTypes.IsGiven(constructor, OwnerOf(constructor), type)) return given;
            if (!IsPlain(given) || type.IsPlace || IsInterpolatedStringHandler(type)) throw Other("a value of another type than its place");
            bool fits = given.Type is not { } own ? IsReference(type) : SizeOf(type) is { } size ? size == SizeOf(own) : own.SameAs(type) || (IsReference(own) && IsReference(type) && OperandTypes.IsGiven(constructor, own, type));
            return fits ? given : throw Other("a value of another type than its place");
        }

        CilType NumberFor(Given given) => IsPlain(given) && given.Type is { } type && SizeOf(type) is not null ? type : throw Other("a calculation with something else than numbers");

        CilType Primitive(PrimitiveTypeCode code) => constructor.Assembly.Types.GetPrimitiveType(code);

        int Local(CilInstruction instruction) => CilStack.LocalOf(instruction) is { } number && number < types.Length ? number : throw Other("a variable that does not exist");

        CilType Argument(CilInstruction instruction)
            => CilStack.ArgumentOf(instruction) is > 0 and { } number && number <= constructor.Signature.ParameterTypes.Length && constructor.Signature.ParameterTypes[number - 1] is var type && !IsInterpolatedStringHandler(type) ? type : throw Other("another argument");

        // A number is as long as the type says with which it is written. That can be an enum with long names.
        static Given OfArgument(CilType type, int most) => new(Origin.Value, type, Most: IsReference(type) ? most : null);

        CilType Named(CilInstruction instruction) => CodeTypes.AsInSignature(CilMethod.TypeAt(constructor.Assembly, CilStack.TokenOf(instruction), CilContext.None));

        CilMethod Called(CilInstruction instruction) => CilMethod.Resolve(constructor.Assembly, CilStack.TokenOf(instruction), CilContext.None);

        NotModeledException Other(object what) => new(what is CilInstruction { Operation: var operation } ? $"the instruction {operation}" : $"{what}", constructor.Display);
    }

    /// <summary>A constructor of an exception calls a method that gives a text, or adds to one.</summary>
    /// <returns>How many characters that text has at most.</returns>
    private int MostJoined(CilMethod called, Given[] given)
    {
        int[] parts = [.. given.Select((g, i) => g.Origin == Origin.InvariantCulture ? 0 : MostOf(g, i == 0 && called.TypeArguments is [var only] ? only : called.Signature.ParameterTypes[i]))];
        long most = parts.Sum(static p => (long)p);
        if (called.TypeName == Interpolation)
        {
            // An interpolated text that is begun gets a number for its characters, and for its values.
            most = _writtenInException = (int)Math.Min(Long, _writtenInException + (called.IsConstructor ? 0 : most + (called.Name == "AppendFormatted" ? MostFormatAlignment : 0)));
        }
        else if (called.TypeName == Messages)
        {
            most = MostOfNumber + (MostPlacesInMessage * most);
        }
        else if (called.Name == "Format")
        {
            // A format can have several places for what comes behind it, each with a width.
            most += given.FirstOrDefault(static g => g.Origin == Origin.Literal).Text is { } format ? format.Count(static c => c == '{') * (MostFormatAlignment + (long)parts.Max()) : Long;
        }
        else if (called.TypeName != "System.String")
        {
            // The text of a number.
            most = Numbers.Contains(called.TypeName) ? MostOfNumber : Long;
        }
        int length = (int)Math.Min(Long, most);
        _mostInException = Math.Max(_mostInException, length);
        return length;
    }

    /// <summary>How many characters come from a value where one of this type belongs: of a text as many as somebody had a reason to say, and of everything else what .NET writes for its type.</summary>
    private int MostOf(Given given, CilType type) => IsReference(type) ? given.Most ?? (given.Boxed is { } boxed ? MostWritten(boxed) : Long) : MostWritten(type);

    /// <summary>Whether a value can be put into a variable, a field or an argument.</summary>
    private static bool IsPlain(Given given) => given.Origin is Origin.Value or Origin.Null or Origin.Literal or Origin.Number or Origin.InvariantCulture or Origin.Message or Origin.Boxed;

    private static bool IsReference(Given given) => IsPlain(given) && (given.Type is not { } type || IsReference(type));

    private static bool IsReference(CilType type) => OperandTypes.IsObject(type);

    /// <summary>What a number is on the stack: one of 32 or 64 bits, one of the size of an address, or a real number. Null for everything else.</summary>
    private static PrimitiveTypeCode? SizeOf(CilType type) => CodeTypes.Underlying(type) is { Kind: CilTypeKind.Primitive, Primitive: var number } ? number switch
    {
        PrimitiveTypeCode.Boolean or PrimitiveTypeCode.Char or (>= PrimitiveTypeCode.SByte and <= PrimitiveTypeCode.UInt32) => PrimitiveTypeCode.Int32,
        PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 => PrimitiveTypeCode.Int64,
        PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr => PrimitiveTypeCode.IntPtr,
        PrimitiveTypeCode.Single or PrimitiveTypeCode.Double => PrimitiveTypeCode.Double,
        _ => null,
    } : null;

    /// <summary>The type that a method belongs to, as a signature has it.</summary>
    private static CilType OwnerOf(CilMethod method)
    {
        TypeDefinitionHandle handle = method.DeclaringType;
        CilType type = CodeTypes.AsInSignature(method.Assembly.Types.GetTypeFromDefinition(method.Assembly.Metadata, handle, 0));
        return method.Context.OfType.Count == 0 ? type : method.Assembly.Types.GetGenericInstantiation(type, [.. method.Context.OfType]);
    }

    private static bool IsMessage(CilMethod called)
        => called is { IsStatic: true, Assembly.IsPartOfDotnet: true, TypeName: Messages } && called.Name.StartsWith("get_", StringComparison.Ordinal) && called.Signature.ParameterTypes.IsEmpty && IsString(called.Signature.ReturnType);

    private static bool IsOfNullable(CilMethod constructor) => constructor is { IsConstructor: true, Assembly.Name: CoreLibrary } && constructor.TypeName.StartsWith("System.Nullable<", StringComparison.Ordinal);

    /// <summary>Whether the object of a constructor is one of this class.</summary>
    private static bool IsOrDerivesFrom(CilMethod constructor, CodeAssembly assembly, TypeDefinitionHandle type)
        => Above(constructor.Assembly, constructor.DeclaringType).Any(a => a == (assembly, type));

    /// <summary>A class and all that it is derived from.</summary>
    private static IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type)> Above(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle)>();
        while (seen.Add((assembly, type)))
        {
            yield return (assembly, type);
            EntityHandle above = assembly.Metadata.GetTypeDefinition(type).BaseType;
            if (above.IsNil || above.Kind is not (HandleKind.TypeDefinition or HandleKind.TypeReference)) yield break;
            (assembly, type) = assembly.Resolve(above);
        }
    }

    /// <summary>Whether a class below the one of a virtual method has another one in its place, for the exception that is made.</summary>
    private static bool IsReplaced(CilMethod called, CilMethod first)
        => Above(first.Assembly, first.DeclaringType).TakeWhile(a => a != (called.Assembly, called.DeclaringType)).Any(a => a.Assembly.Metadata.GetTypeDefinition(a.Type).GetMethods().Any(m => a.Assembly.Metadata.GetString(a.Assembly.Metadata.GetMethodDefinition(m).Name).EndsWith(called.Name, StringComparison.Ordinal))
            || a.Assembly.Metadata.GetTypeDefinition(a.Type).GetMethodImplementations().Count > 0);

    /// <summary>The type of a field of the exception itself. For .NET, a <c>static</c> field is one that <c>ldfld</c> and <c>stfld</c> can name, too, and a field of any other class is a place that the exception does not have.</summary>
    private static CilType TypeOfOwnField(CodeAssembly from, EntityHandle token, CilMethod constructor)
    {
        (CodeAssembly home, FieldDefinitionHandle handle) = CodeTypes.FieldOf(from, token);
        FieldDefinition field = home.Metadata.GetFieldDefinition(handle);
        if ((field.Attributes & FieldAttributes.Static) != 0 || !IsOrDerivesFrom(constructor, home, field.GetDeclaringType())) throw new NotModeledException("a field of something else");
        return field.DecodeSignature(home.Types, CilContext.None);
    }

    /// <summary>The type of a <c>static</c> field that has one value for good, and for which no code runs that does something else.</summary>
    /// <param name="from">Where the field is named.</param>
    /// <param name="token">Its name there.</param>
    /// <param name="most">How many characters it has, if it is a text.</param>
    private CilType TypeOfKnownField(CodeAssembly from, EntityHandle token, out int? most)
    {
        (CodeAssembly home, FieldDefinitionHandle handle) = CodeTypes.FieldOf(from, token);
        FieldDefinition field = home.Metadata.GetFieldDefinition(handle);
        if (home.Library.StaticFields.IsEmptyText(home, handle)) most = 0;
        else most = home.Library.StaticFields.ValueOf(home, handle, _method, _models).Value is var value && IsCharacters(value) && HasFew(value) ? MostOf(value) : null;
        return field.DecodeSignature(home.Types, CilContext.None);
    }

    /// <summary>Whether a call on an interpolated text only writes a text, as in <c>: Exception($"no row {row}")</c>.</summary>
    /// <param name="called">The method.</param>
    /// <param name="given">What it takes.</param>
    private static bool OnlyWritesText(CilMethod called, Given[] given)
    {
        CilType[] types = [.. called.Signature.ParameterTypes];
        string? literal = given is [.., { Origin: Origin.Literal } last] ? last.Text : null;
        return called.Name switch
        {
            ".ctor" => types.Length == 2 && given.All(static g => g is { Origin: Origin.Number, Number: >= 0 and <= MostHandlerInitialCount }),
            "AppendLiteral" => literal is not null,
            "AppendFormatted" => (called.TypeArguments is [var only] ? IsWrittenByDotnet(SomeOf(only)) : IsString(types[0]))
                && (types.Length == 1 || (types.Length == 2 && IsString(types[1]) && literal is not null && HasFormat(SomeOf(called.TypeArguments is [var one] ? one : types[0]), literal))),
            "ToStringAndClear" => types.Length == 0,
            _ => false,
        };
    }

    /// <summary>Whether .NET itself writes the text of an object in a message: null, a short text, or a number in a box.</summary>
    private static bool IsWrittenInMessage(Given given, bool isInvariant)
        => given is { Origin: Origin.Null } or { Origin: Origin.Literal, Text.Length: <= MostFormatAlignment } || (given is { Origin: Origin.Boxed, Boxed: { } known } && IsHarmlessFormatType(known, isInvariant, allowString: false));

    private static bool IsSafeExceptionCtorFormat(CilMethod called, Given[] given)
    {
        CilType[] types = [.. called.Signature.ParameterTypes];
        if (types.Length < 2) return false;
        bool hasProvider = types[0].Text == FormatProvider && IsCoreNamed(types[0]);
        int format = hasProvider ? 1 : 0;
        // What is null there is the culture of the thread.
        if (hasProvider && given[0].Origin is not (Origin.Null or Origin.InvariantCulture)) return false;
        int count = types.Length - format - 1;
        return count is >= 1 and <= 3 && IsString(types[format]) && types.Skip(format + 1).All(static t => t.Is(PrimitiveTypeCode.Object))
            && given[format] is { Origin: Origin.Literal, Text: { } text } && IsSafeCompositeFormat(text, count) && given.Skip(format + 1).All(g => IsWrittenInMessage(g, hasProvider && given[0].Origin == Origin.InvariantCulture));
    }

    internal static bool HasStaticConstructor(CodeAssembly assembly, TypeDefinition type)
        => type.GetMethods().Any(m => assembly.Metadata.GetString(assembly.Metadata.GetMethodDefinition(m).Name) == ".cctor");
}
