// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <remarks>
/// Exceptions of a program's own types are accepted when their constructor chain (up to <c>System.Exception</c> in the core library) is pure, non-throwing, acyclic, and touches only
/// <c>this</c>, local variables, <c>System.SR</c> message lookups, and non-throwing string helpers. Pure helpers that construct and return an exception (or <c>null</c>) are inlined at
/// their call sites so <c>throw Make(...)</c> and <c>if (Make(...) is { } e) throw e;</c> have exact models, while returning an exception from a modeled method itself stays refused.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Resolved defining assembly and type handle for each exception full name seen in this method.</summary>
    private readonly Dictionary<string, (CodeAssembly Assembly, TypeDefinitionHandle Type)> _exceptionTypes = [];

    /// <summary>One value per exception type name, since a model never distinguishes two instances of the same exception type.</summary>
    private readonly Dictionary<string, ModelValue> _madeExceptions = [];

    /// <summary>Maximum number of factory return leaves expanded at one call site.</summary>
    private const int MostFactoryLeaves = 64;

    /// <summary>Whether a type definition derives from <c>System.Exception</c> in <c>System.Private.CoreLib</c>.</summary>
    internal static bool IsExceptionType(CodeAssembly assembly, TypeDefinitionHandle handle)
    {
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle)>();
        (CodeAssembly currentAsm, TypeDefinitionHandle currentHandle) = (assembly, handle);
        while (seen.Add((currentAsm, currentHandle)))
        {
            if (currentAsm.Name == "System.Private.CoreLib" && currentAsm.NameOf(currentHandle) == "System.Exception")
                return true;
            EntityHandle baseHandle = currentAsm.Metadata.GetTypeDefinition(currentHandle).BaseType;
            if (baseHandle.IsNil || baseHandle.Kind is not (HandleKind.TypeDefinition or HandleKind.TypeReference))
                return false;
            try
            {
                (currentAsm, currentHandle) = currentAsm.Resolve(baseHandle);
            }
            catch (NotModeledException)
            {
                return false;
            }
        }
        return false;
    }

    internal static bool IsExceptionType(CilType type)
    {
        if (type.Kind != CilTypeKind.Named || type.Assembly is null) return false;
        try
        {
            (CodeAssembly asm, TypeDefinitionHandle handle) = type.Assembly.Resolve(type.Handle);
            return IsExceptionType(asm, handle);
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>The name that .NET gives the type of an exception: with a plus before the name of a nested type.</summary>
    private static string ReflectedName(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        TypeDefinitionHandle outer = definition.GetDeclaringType();
        return outer.IsNil ? assembly.NameOf(type) : $"{ReflectedName(assembly, outer)}+{assembly.Metadata.GetString(definition.Name)}";
    }

    /// <summary>
    /// A model knows an exception by its name alone. So a name may stand for one type only: neither for two of different assemblies, nor for one of the program that is named like one of .NET, which
    /// a division or an index throws.
    /// </summary>
    private void NameException(string fullName, (CodeAssembly Assembly, TypeDefinitionHandle Type) type)
    {
        if ((_exceptionTypes.TryGetValue(fullName, out (CodeAssembly Assembly, TypeDefinitionHandle Type) known) && known != type)
            || (type.Assembly.Name != "System.Private.CoreLib" && _assembly.Library.Load("System.Private.CoreLib").TryFindType(fullName, out _)))
            throw Refuse("an exception with the name of another", default);
        _exceptionTypes[fullName] = type;
    }

    private ModelValue MakeExceptionValue(string fullName, (CodeAssembly Assembly, TypeDefinitionHandle Type)? type)
    {
        if (type is { } resolved) NameException(fullName, resolved);
        if (!_madeExceptions.TryGetValue(fullName, out ModelValue? value))
            _madeExceptions.Add(fullName, value = _values.Variable(ModelType.NewException(fullName), null));
        return value;
    }

    /// <summary>Sentinel returned in a <see cref="ReturnStep"/> of an exception-returning helper when it returns <c>null</c>.</summary>
    private ModelValue NullExceptionValue() => _values.Variable(ModelType.NewException(""), null);

    private bool NewException(CilMethod constructor, CilInstruction instruction, CodeState state)
    {
        TypeDefinition def = constructor.Assembly.Metadata.GetTypeDefinition(constructor.DeclaringType);
        if (def.GetGenericParameters().Count > 0 || HasSerializationParameter(constructor))
            throw Refuse("an exception with a type of its own", instruction);
        ModelValue[] given = [.. constructor.Signature.ParameterTypes.Select(_ => Pop(state, instruction))];
        _joinsTexts = false;
        _writtenInException = 0;
        _mostInException = given.Aggregate(MostOfNumber, (most, g) => Math.Max(most, g == _null || IsAnyText(g) || IsCharacters(g) || g.Type.IsBits || g.Type.Kind is ModelTypeKind.Real or ModelTypeKind.Exception ? MostOfPart(g) : Long));
        if (!IsPureExceptionConstructor(constructor, [], 0))
            throw Refuse("an exception with a type of its own", instruction);
        RequireRoom(!_joinsTexts || _mostInException <= MostInShort, AnyText, instruction);
        Push(state, MakeExceptionValue(ReflectedName(constructor.Assembly, constructor.DeclaringType), (constructor.Assembly, constructor.DeclaringType)));
        return true;
    }

    /// <summary>Whether a constructor of an exception that was looked at makes a text of others, as in <c>: Exception("no row " + name)</c>.</summary>
    private bool _joinsTexts;

    /// <summary>How many characters each finished text in such a constructor has at most, and all together that were put into unfinished ones.</summary>
    private int _mostInException, _writtenInException;

    /// <summary>A constructor of an exception calls a method that gives a text, or adds to one.</summary>
    private void NoteJoin(CilMethod called, CtorSlot[] given)
    {
        _joinsTexts |= given.Length > 0;
        long sum = 0;
        for (int i = 0; i < given.Length; i++)
        {
            CilType type = i == 0 && called.TypeArguments is [var only] ? only : called.Signature.ParameterTypes[i];
            sum += given[i] switch
            {
                { Kind: CtorSlotKind.Null } => 0,
                // A format can have several places for what comes behind it.
                { Kind: CtorSlotKind.Literal, Text: { } text } => text.Length + (called.Name == "Format" ? (long)text.Count(static c => c == '{') * MostOfNumber : 0),
                { Kind: CtorSlotKind.Number or CtorSlotKind.Boxed } => MostOfNumber,
                _ when CodeTypes.ElementOfSpan(type) is not null => Long,
                _ when (type.Kind == CilTypeKind.Primitive && !type.Is(PrimitiveTypeCode.String) && !type.Is(PrimitiveTypeCode.Object)) || type.IsValueType => MostOfNumber,
                _ => _mostInException,
            };
        }
        // To an interpolated text it is added, with a width perhaps.
        if (called.TypeName == Interpolation) sum = _writtenInException = (int)Math.Min(Long, _writtenInException + sum + (given.Length > 0 ? MostOfNumber : 0));
        if (called.TypeName != Interpolation || called.Name == "ToStringAndClear") _mostInException = (int)Math.Min(Long, Math.Max(_mostInException, sum));
    }

    private static bool HasSerializationParameter(CilMethod method)
        => method.Signature.ParameterTypes.Any(static p => p.Text == "System.Runtime.Serialization.SerializationInfo");

    private enum CtorSlotKind { Other, This, LocalAddress, Null, Literal, Number, InvariantCulture, Boxed }

    private readonly record struct CtorSlot(CtorSlotKind Kind, string? Text = null, KnownType? Boxed = null, int Number = 0);

    /// <summary>
    /// Verifies that a custom exception constructor and every base/chained constructor it invokes are acyclic, non-throwing, free of static-constructor side effects, and mutate only
    /// fields of <c>this</c> or local variables.
    /// </summary>
    private bool IsPureExceptionConstructor(CilMethod ctor, HashSet<CilMethod> visited, int depth)
    {
        if (ctor.Assembly.Name == "System.Private.CoreLib" && ctor.TypeName == "System.Exception") return !HasSerializationParameter(ctor);
        if (depth > 8 || !visited.Add(ctor) || ctor.IsOpen || ctor.Address == 0) return false;
        if ((ctor.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged | MethodImplAttributes.Synchronized)) != 0)
            return false;
        if (HasSerializationParameter(ctor) || !IsExceptionType(ctor.Assembly, ctor.DeclaringType)) return false;

        TypeDefinition type = ctor.Assembly.Metadata.GetTypeDefinition(ctor.DeclaringType);
        if (type.GetGenericParameters().Count > 0) return false;
        if (HasStaticConstructor(ctor.Assembly, type))
        {
            try
            {
                _assembly.Library.StaticFields.RequireNoEffect(ctor.Assembly, ctor.DeclaringType, _models);
            }
            catch (NotModeledException)
            {
                return false;
            }
        }

        MethodBodyBlock body;
        List<CilInstruction> code;
        try
        {
            body = ctor.BodyToFollow();
            code = CilCode.Read(body.GetILReader(), ctor.Display);
        }
        catch (NotModeledException)
        {
            return false;
        }
        if (code.Count == 0 || body.ExceptionRegions.Length > 0) return false;

        int localCount = body.LocalSignature.IsNil ? 0 : ctor.Assembly.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(ctor.Assembly.Types, CilContext.None).Length;

        // Forward dataflow over strictly acyclic IL.
        HashSet<int> validOffsets = [.. code.Select(static i => i.Offset)];
        var atOffset = new Dictionary<int, (CtorSlot[] Stack, CtorSlot[] Locals)>
        {
            [code[0].Offset] = ([], new CtorSlot[localCount]),
        };
        for (int idx = 0; idx < code.Count; idx++)
        {
            CilInstruction ins = code[idx];
            if (!atOffset.TryGetValue(ins.Offset, out (CtorSlot[] Stack, CtorSlot[] Locals) start)) continue;
            var stack = new List<CtorSlot>(start.Stack);
            var locals = (CtorSlot[])start.Locals.Clone();
            bool fallsThrough = true;
            switch (ins.Operation)
            {
                case ILOpCode.Nop:
                    break;
                case ILOpCode.Dup:
                    if (stack.Count < 1) return false;
                    stack.Add(stack[^1]);
                    break;
                case ILOpCode.Pop:
                    if (!PopSlots(stack, 1)) return false;
                    break;
                case ILOpCode.Ret:
                    if (stack.Count != 0) return false;
                    fallsThrough = false;
                    break;
                case ILOpCode.Ldarg_0:
                    stack.Add(new CtorSlot(CtorSlotKind.This));
                    break;
                case >= ILOpCode.Ldarg_1 and <= ILOpCode.Ldarg_3:
                    stack.Add(default);
                    break;
                case ILOpCode.Ldarg or ILOpCode.Ldarg_s:
                    stack.Add((int)ins.Operand == 0 ? new CtorSlot(CtorSlotKind.This) : default);
                    break;
                case >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 or ILOpCode.Ldloc or ILOpCode.Ldloc_s:
                {
                    int n = ins.Operation is >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 ? ins.Operation - ILOpCode.Ldloc_0 : (int)ins.Operand;
                    if (n < 0 || n >= locals.Length) return false;
                    stack.Add(locals[n]);
                    break;
                }
                case >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 or ILOpCode.Stloc or ILOpCode.Stloc_s:
                {
                    int n = ins.Operation is >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 ? ins.Operation - ILOpCode.Stloc_0 : (int)ins.Operand;
                    if (stack.Count < 1 || n < 0 || n >= locals.Length) return false;
                    locals[n] = stack[^1];
                    stack.RemoveAt(stack.Count - 1);
                    break;
                }
                case ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                    stack.Add(new CtorSlot(CtorSlotKind.LocalAddress));
                    break;
                case ILOpCode.Ldarga or ILOpCode.Ldarga_s when ins.Operand != 0:
                    stack.Add(new CtorSlot(CtorSlotKind.LocalAddress));
                    break;
                case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8:
                    stack.Add(new CtorSlot(CtorSlotKind.Number, Number: (int)ins.Operation - (int)ILOpCode.Ldc_i4_0));
                    break;
                case ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s:
                    stack.Add(new CtorSlot(CtorSlotKind.Number, Number: (int)ins.Operand));
                    break;
                case ILOpCode.Ldc_i8 or ILOpCode.Ldc_r4 or ILOpCode.Ldc_r8:
                    stack.Add(default);
                    break;
                case ILOpCode.Ldnull:
                    stack.Add(new CtorSlot(CtorSlotKind.Null));
                    break;
                case ILOpCode.Ldstr:
                    stack.Add(new CtorSlot(CtorSlotKind.Literal, ctor.Assembly.Metadata.GetUserString(MetadataTokens.UserStringHandle((int)ins.Operand & 0xffffff))));
                    break;
                case ILOpCode.Ldsfld:
                    if (!IsSafeExceptionStaticField(ctor.Assembly, CilStack.TokenOf(ins))) return false;
                    stack.Add(default);
                    break;
                case ILOpCode.Box:
                {
                    if (!PopSlots(stack, 1)) return false;
                    KnownType? boxedType = null;
                    try
                    {
                        CilType cilType = CodeTypes.AsInSignature(CilMethod.TypeAt(ctor.Assembly, CilStack.TokenOf(ins), CilContext.None));
                        boxedType = KnownType.TryFrom(ctor.Assembly, cilType);
                    }
                    catch (NotModeledException) { }
                    stack.Add(boxedType is not null ? new CtorSlot(CtorSlotKind.Boxed, Boxed: boxedType) : default);
                    break;
                }
                case ILOpCode.Neg or ILOpCode.Not
                    or ILOpCode.Conv_i1 or ILOpCode.Conv_u1 or ILOpCode.Conv_i2 or ILOpCode.Conv_u2
                    or ILOpCode.Conv_i4 or ILOpCode.Conv_u4 or ILOpCode.Conv_i8 or ILOpCode.Conv_u8
                    or ILOpCode.Conv_r4 or ILOpCode.Conv_r8 or ILOpCode.Conv_r_un:
                    if (!PopSlots(stack, 1)) return false;
                    stack.Add(default);
                    break;
                case ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un
                    or ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul or ILOpCode.And or ILOpCode.Or or ILOpCode.Xor
                    or ILOpCode.Shl or ILOpCode.Shr or ILOpCode.Shr_un:
                    if (!PopSlots(stack, 2)) return false;
                    stack.Add(default);
                    break;
                case ILOpCode.Ldfld:
                    if (stack.Count < 1 || stack[^1].Kind != CtorSlotKind.This) return false;
                    stack[^1] = default;
                    break;
                case ILOpCode.Stfld:
                    if (stack.Count < 2 || stack[^2].Kind != CtorSlotKind.This) return false;
                    stack.RemoveRange(stack.Count - 2, 2);
                    break;
                case ILOpCode.Initobj:
                    if (stack.Count < 1 || stack[^1].Kind != CtorSlotKind.LocalAddress) return false;
                    stack.RemoveAt(stack.Count - 1);
                    break;
                case ILOpCode.Br or ILOpCode.Br_s:
                    if (!PushTarget((int)ins.Operand, ins.Offset, stack, locals)) return false;
                    fallsThrough = false;
                    break;
                case ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                    if (!PopSlots(stack, 1) || !PushTarget((int)ins.Operand, ins.Offset, stack, locals)) return false;
                    break;
                case ILOpCode.Beq or ILOpCode.Beq_s or ILOpCode.Bne_un or ILOpCode.Bne_un_s
                    or ILOpCode.Blt or ILOpCode.Blt_s or ILOpCode.Blt_un or ILOpCode.Blt_un_s
                    or ILOpCode.Bgt or ILOpCode.Bgt_s or ILOpCode.Bgt_un or ILOpCode.Bgt_un_s
                    or ILOpCode.Bge or ILOpCode.Bge_s or ILOpCode.Bge_un or ILOpCode.Bge_un_s
                    or ILOpCode.Ble or ILOpCode.Ble_s or ILOpCode.Ble_un or ILOpCode.Ble_un_s:
                    if (!PopSlots(stack, 2) || !PushTarget((int)ins.Operand, ins.Offset, stack, locals)) return false;
                    break;
                case ILOpCode.Switch:
                    if (!PopSlots(stack, 1)) return false;
                    foreach (int target in ins.Targets)
                        if (!PushTarget(target, ins.Offset, stack, locals)) return false;
                    break;
                case ILOpCode.Newobj:
                {
                    CilMethod called;
                    try { called = CilMethod.Resolve(ctor.Assembly, CilStack.TokenOf(ins), CilContext.None); }
                    catch (NotModeledException) { return false; }
                    if (called.Assembly.Name != "System.Private.CoreLib" || !called.TypeName.StartsWith("System.Nullable<", StringComparison.Ordinal))
                        return false;
                    if (!PopSlots(stack, called.Signature.ParameterTypes.Length)) return false;
                    stack.Add(default);
                    break;
                }
                case ILOpCode.Call or ILOpCode.Callvirt:
                {
                    CilMethod called;
                    try { called = CilMethod.Resolve(ctor.Assembly, CilStack.TokenOf(ins), CilContext.None); }
                    catch (NotModeledException) { return false; }
                    int argCount = called.Signature.ParameterTypes.Length;
                    if (stack.Count < argCount) return false;
                    CtorSlot[] callArgs = argCount == 0 ? [] : [.. stack.GetRange(stack.Count - argCount, argCount)];
                    stack.RemoveRange(stack.Count - argCount, argCount);
                    CtorSlot receiver = default;
                    if (!called.IsStatic)
                    {
                        if (stack.Count < 1) return false;
                        receiver = stack[^1];
                        stack.RemoveAt(stack.Count - 1);
                    }
                    CtorSlot returned = default;
                    if (!OnlyWritesText(called, receiver.Kind == CtorSlotKind.LocalAddress, callArgs)
                        && !TrySafeExceptionCtorCall(ctor, called, receiver, callArgs, ins.Operation == ILOpCode.Callvirt, visited, depth, out returned))
                        return false;
                    if (!called.IsConstructor && called.TypeName is "System.String" or "System.SR" or Interpolation) NoteJoin(called, callArgs);
                    if (!called.IsConstructor && !called.Signature.ReturnType.Is(PrimitiveTypeCode.Void))
                        stack.Add(returned);
                    break;
                }
                default:
                    return false;
            }
            if (fallsThrough)
            {
                if (idx + 1 >= code.Count) return false;
                if (!MergeState(code[idx + 1].Offset, stack, locals)) return false;
            }
        }
        return true;

        bool PushTarget(int target, int fromOffset, List<CtorSlot> stack, CtorSlot[] locals)
            => target > fromOffset && validOffsets.Contains(target) && MergeState(target, stack, locals);

        bool MergeState(int target, List<CtorSlot> stack, CtorSlot[] locals)
        {
            if (!atOffset.TryGetValue(target, out (CtorSlot[] Stack, CtorSlot[] Locals) existing))
            {
                atOffset.Add(target, ([.. stack], [.. locals]));
                return true;
            }
            if (existing.Stack.Length != stack.Count) return false;
            for (int i = 0; i < existing.Stack.Length; i++)
                if (existing.Stack[i] != stack[i]) existing.Stack[i] = default;
            for (int i = 0; i < existing.Locals.Length; i++)
                if (existing.Locals[i] != locals[i]) existing.Locals[i] = default;
            return true;
        }

        static bool PopSlots(List<CtorSlot> stack, int count)
        {
            if (stack.Count < count) return false;
            stack.RemoveRange(stack.Count - count, count);
            return true;
        }
    }

    private bool IsSafeExceptionStaticField(CodeAssembly from, EntityHandle token)
    {
        try
        {
            (CodeAssembly home, FieldDefinitionHandle field) = CodeTypes.FieldOf(from, token);
            FieldDefinition def = home.Metadata.GetFieldDefinition(field);
            if (home.Library.StaticFields.IsEmptyText(home, field))
                return true;
            if ((def.Attributes & FieldAttributes.InitOnly) == 0) return false;
            home.Library.StaticFields.ValueOf(home, field, _method, _models);
            return true;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    private bool TrySafeExceptionCtorCall(
        CilMethod caller, CilMethod called, CtorSlot receiver, CtorSlot[] callArgs, bool isVirtual,
        HashSet<CilMethod> visited, int depth, out CtorSlot returned)
    {
        returned = default;
        if (called.IsConstructor)
        {
            if (receiver.Kind == CtorSlotKind.This && IsExceptionType(called.Assembly, called.DeclaringType) && !HasSerializationParameter(called))
                return IsPureExceptionConstructor(called, visited, depth + 1);
            if (receiver.Kind == CtorSlotKind.LocalAddress && called.Assembly.Name == "System.Private.CoreLib" && called.TypeName.StartsWith("System.Nullable<", StringComparison.Ordinal))
                return true;
            return false;
        }
        if (called is { TypeName: "System.SR", IsStatic: true, Assembly.IsPartOfDotnet: true } && called.Signature.ReturnType.Is(PrimitiveTypeCode.String))
            return true;
        if (called.Assembly.Name == "System.Private.CoreLib" && called.TypeName == "System.Exception" && !called.IsStatic && receiver.Kind == CtorSlotKind.This
            && called.Name is "set_HResult" or "set_Source" or "set_HelpLink")
            return true;
        if (called is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Globalization.CultureInfo", Name: "get_InvariantCulture", IsStatic: true, Signature.ParameterTypes.Length: 0 })
        {
            returned = new CtorSlot(CtorSlotKind.InvariantCulture);
            return true;
        }
        if (called.Assembly.Name == "System.Private.CoreLib" && called.TypeName == "System.String" && called.IsStatic)
        {
            if (called.Name == "IsNullOrEmpty" || (called.Name == "Concat" && called.Signature.ParameterTypes.All(IsString)))
                return true;
            if (called.Name == "Format")
                return IsSafeExceptionCtorFormat(called, callArgs);
        }
        if (!called.IsStatic && receiver.Kind == CtorSlotKind.This && (!isVirtual || !called.IsOverridable)
            && called.Assembly == caller.Assembly && called.DeclaringType == caller.DeclaringType && called.Address != 0
            && called.Signature.ReturnType.Is(PrimitiveTypeCode.Void) && called.Signature.ParameterTypes.Length == 1)
        {
            try
            {
                return called.CodeToFollow() is [{ Operation: ILOpCode.Ldarg_0 }, { Operation: ILOpCode.Ldarg_1 }, { Operation: ILOpCode.Stfld }, { Operation: ILOpCode.Ret }];
            }
            catch (NotModeledException)
            {
                return false;
            }
        }
        return false;
    }

    private static bool IsSafeExceptionCtorFormat(CilMethod called, CtorSlot[] args)
    {
        CilType[] types = [.. called.Signature.ParameterTypes];
        if (types.Length < 2 || args.Length != types.Length) return false;
        bool hasProvider = types[0].Kind == CilTypeKind.Named && types[0].Text == "System.IFormatProvider" && IsCoreNamed(types[0]);
        int formatIndex = hasProvider ? 1 : 0;
        if (formatIndex >= types.Length || !IsString(types[formatIndex])) return false;

        bool isInvariant = false;
        if (hasProvider)
        {
            if (args[0].Kind == CtorSlotKind.Null) isInvariant = false;
            else if (args[0].Kind == CtorSlotKind.InvariantCulture) isInvariant = true;
            else return false;
        }

        if (args[formatIndex] is not { Kind: CtorSlotKind.Literal, Text: { } format }) return false;
        int restCount = types.Length - formatIndex - 1;
        if (restCount is < 1 or > 3 || !types.Skip(formatIndex + 1).All(static t => t.Is(PrimitiveTypeCode.Object))) return false;
        if (!IsSafeCompositeFormat(format, restCount)) return false;

        for (int i = formatIndex + 1; i < args.Length; i++)
        {
            CtorSlot arg = args[i];
            bool ok = arg.Kind == CtorSlotKind.Null
                || (arg.Kind == CtorSlotKind.Literal && arg.Text is { Length: <= MostFormatAlignment })
                || (arg is { Kind: CtorSlotKind.Boxed, Boxed: { } known } && IsHarmlessFormatType(known, isInvariant, allowString: false));
            if (!ok) return false;
        }
        return true;
    }

    private static bool HasStaticConstructor(CodeAssembly assembly, TypeDefinition type)
        => type.GetMethods().Any(m => assembly.Metadata.GetString(assembly.Metadata.GetMethodDefinition(m).Name) == ".cctor");

    // ---- exception factories (throw Make(...)) --------------------------------------------

    /// <summary>
    /// Handles a call to a helper whose return type derives from <c>System.Exception</c>. If the helper is pure and acyclic, its decision tree is spliced into the caller and each
    /// return leaf continues translating the rest of the current block.
    /// </summary>
    private bool TryCallExceptionFactory(CilInstruction instruction, CodeState state, int block, int index, StepPlace place)
    {
        CilMethod callee;
        try
        {
            callee = _constrained is { } type ? CilMethod.ResolveIn(type, _assembly, Token(instruction), _method.Context)
                : CilMethod.Resolve(_assembly, Token(instruction), _method.Context);
            _assembly.Library.LoadedTypes.Require(callee);
        }
        catch (NotModeledException)
        {
            return false;
        }
        if (callee.IsConstructor || !IsExceptionType(callee.Signature.ReturnType)) return false;

        _constrained = null;
        if (instruction.Operation == ILOpCode.Callvirt && callee.IsOverridable) callee = Overriding(callee, instruction, state);

        IReadOnlyList<CodeParameter> parameters = callee.Parameters;
        var given = new ModelValue?[parameters.Count];
        for (int i = given.Length - 1; i >= 0; i--)
        {
            ModelValue argument = Pop(state, instruction);
            if (IsFunction(argument))
            {
                given[i] = Narrow(state, argument, parameters[i].Type, instruction);
                continue;
            }
            given[i] = parameters[i].IsTested ? ToTest(state, argument, parameters[i], instruction) : IsPerhapsNull(parameters[i], argument) ? argument : Taken(i, argument);
        }
        for (int i = 0; i < given.Length; i++)
            if (given[i] is { } argument && IsPerhapsNull(parameters[i], argument) && !IsOptional(parameters[i])) given[i] = Taken(i, argument);

        ModelValue Taken(int number, ModelValue argument)
        {
            if (parameters[number].IsThis && argument.Type.CanBeNull) FollowValue(argument, instruction);
            else if (parameters[number].IsPlace) PlaceOf(argument, instruction);
            return parameters[number].IsPlace ? argument : Narrow(state, argument, parameters[number].Type, instruction);
        }
        if (given.Any(static g => g is not null && IsFunction(g)))
        {
            callee = WithFunctions(callee, given, instruction);
            parameters = callee.Parameters;
        }
        if (IsItself(callee, instruction)) throw Refuse("a recursive method that gives back an exception", instruction);

        if (OnItsClass(callee, given.Length > 0 ? given[0] : null, instruction, state) is { } below)
        {
            callee = below;
            parameters = callee.Parameters;
        }
        MethodModel model = ModelOfOneThatKeepsNothing(callee, instruction);
        if (model.UsesThrowOnlyMessages && !_inThrowOnly) throw Refuse("a message of an exception that is not thrown", instruction);
        // Whoever calls this method has to throw what it gives as well.
        _usedThrowOnlyMessages |= model.UsesThrowOnlyMessages;
        _restsOnInterfaces |= model.SteadyInterfaces.Count > 0;
        AskKeysOf(model, given);
        if (model.Written.Count > 0 || model.WrittenPlaces.Count > 0) throw Refuse("an exception from a method that changes state", instruction);
        RequireRoom(model, instruction);
        foreach (PlacesApart asked in model.Apart) RequireApart(callee, asked, given, state, instruction);

        var arguments = new Dictionary<ModelValue, ModelValue>();
        var handed = new List<ModelType>();
        for (int i = 0; i < given.Length; i++)
        {
            if (parameters[i].IsPlace && given[i] is { } address)
            {
                if (parameters[i] is { IsOnlyWritten: true, IsThis: false }) continue;
                ModelValue there = address.Place is null ? address : Read(state, address, instruction);
                if (parameters[i].IsThis) there = AsBase(there, CodeTypes.OfThis(callee), instruction, handed) ?? throw Refuse("a method of a base class", instruction);
                if (model.Inputs[i] is { } place1) arguments.Add(place1, there);
            }
            else if (model.Inputs[i] is { } input)
            {
                arguments.Add(input, given[i]!);
            }
        }
        RequireAnswers(model, given, [.. arguments.Values], state, instruction);
        for (int i = 0; i < given.Length; i++)
            if (model.Inputs[i] is { } input && arguments.TryGetValue(input, out ModelValue? argument)) arguments[input] = HandedOver(argument, parameters[i], input.Type, handed, instruction);
        RequireClasses(model, false, handed, instruction);
        if (model.FollowsFields && NullsIn([.. arguments.Values]).Count > 0) throw Refuse("the use of a field that may be null", instruction);
        _followsFields |= model.FollowsFields;

        if (HasLoop(model.Root)) throw Refuse("an exception from a method with a loop", instruction);

        int budget = MostFactoryLeaves;
        (CilInstruction Instruction, CodeState State)? callBefore = _before;
        SpliceFactory(model.Root, model, arguments, state, block, index + 1, place, instruction, callBefore, ref budget);
        return true;
    }

    private void SpliceFactory(
        StepPlace node, MethodModel model, Dictionary<ModelValue, ModelValue> values, CodeState state,
        int block, int nextIndex, StepPlace currentPlace, CilInstruction instruction,
        (CilInstruction Instruction, CodeState State)? callBefore, ref int budget)
    {
        switch (node.Step)
        {
            case ReturnStep ret:
            {
                if (--budget < 0) throw Refuse("an exception from a method with too many branches", instruction);
                CodeState branchState = state.Copy();
                ModelValue pushed = ret.Result is { Type.Kind: ModelTypeKind.Exception, Type.Name.Length: > 0 } ex
                    ? MakeExceptionValue(ex.Type.Name, TryGetExceptionType(model, ex.Type.Name))
                    : _null;
                Push(branchState, pushed);
                if (HasEffect(model)) branchState.Effects++;
                Follow(block, branchState, currentPlace, nextIndex);
                return;
            }
            case ThrowStep fail:
                _ended[instruction.Offset] = _operands;
                _before = callBefore;
                Raise(fail.Exception, currentPlace, fail.Type ?? TryGetExceptionType(model, fail.Exception));
                return;
            case ChoiceStep choice:
            {
                ModelValue cond = Known(_values.Copy(choice.Condition, new Dictionary<ModelValue, ModelValue>(values)), currentPlace);
                if (cond == _values.True)
                {
                    SpliceFactory(choice.First, model, values, state, block, nextIndex, currentPlace, instruction, callBefore, ref budget);
                    return;
                }
                if (cond == _values.False)
                {
                    SpliceFactory(choice.Second, model, values, state, block, nextIndex, currentPlace, instruction, callBefore, ref budget);
                    return;
                }
                StepPlace first = currentPlace.Below(), second = currentPlace.Below();
                currentPlace.Step = new ChoiceStep(cond, first, second);
                SpliceFactory(choice.First, model, new Dictionary<ModelValue, ModelValue>(values), state, block, nextIndex, first, instruction, callBefore, ref budget);
                SpliceFactory(choice.Second, model, new Dictionary<ModelValue, ModelValue>(values), state, block, nextIndex, second, instruction, callBefore, ref budget);
                return;
            }
            case CallStep call:
            {
                if (_handled.Count > 0)
                {
                    if (call.Method is not null)
                    {
                        RequireNothingCaught(ThrownBy(_models(call.Method)), instruction);
                    }
                    else if (call.Function is not null)
                    {
                        RequireNothingCaught(OfCalculations.Select(static name => (name, ((CodeAssembly, TypeDefinitionHandle)?)null)), instruction);
                    }
                }
                var copyMap = new Dictionary<ModelValue, ModelValue>(values);
                ModelValue[] subArgs = [.. call.Arguments.Select(a => _values.Copy(a, copyMap))];
                ModelValue fresh = _values.Variable(call.Result.Type, null);
                StepPlace next = currentPlace.Below();
                currentPlace.Step = new CallStep(call.Method, subArgs, fresh, next) { Function = call.Function };
                var nextValues = new Dictionary<ModelValue, ModelValue>(values) { [call.Result] = fresh };
                SpliceFactory(call.Rest, model, nextValues, state, block, nextIndex, next, instruction, callBefore, ref budget);
                return;
            }
            case JoinStep join:
                SpliceFactory(join.Rest, model, values, state, block, nextIndex, currentPlace, instruction, callBefore, ref budget);
                return;
            case GoStep go:
            {
                var copyMap = new Dictionary<ModelValue, ModelValue>(values);
                var nextValues = new Dictionary<ModelValue, ModelValue>(values);
                for (int i = 0; i < go.Join.Parameters.Count; i++)
                    nextValues[go.Join.Parameters[i]] = _values.Copy(go.Arguments[i], copyMap);
                SpliceFactory(go.Join.Joined, model, nextValues, state, block, nextIndex, currentPlace, instruction, callBefore, ref budget);
                return;
            }
            default:
                throw Refuse("an exception from a method with a loop", instruction);
        }
    }

    private static (CodeAssembly Assembly, TypeDefinitionHandle Type)? TryGetExceptionType(MethodModel model, string name)
        => model.ExceptionTypes is not null && model.ExceptionTypes.TryGetValue(name, out var resolved) ? resolved : null;

    private static bool HasLoop(StepPlace root)
    {
        var open = new Stack<StepPlace>([root]);
        while (open.TryPop(out StepPlace? place))
        {
            if (place.Step is LoopStep) return true;
            foreach (StepPlace next in place.Step.Places) open.Push(next);
        }
        return false;
    }
}
