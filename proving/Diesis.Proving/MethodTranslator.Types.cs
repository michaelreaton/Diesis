// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>A concrete .NET type known from <c>ldtoken</c>, resolved to its defining assembly so identity is exact across type forwards and distinct assemblies.</summary>
internal sealed class KnownType : IEquatable<KnownType>
{
    private KnownType(CodeAssembly? assembly, TypeDefinitionHandle handle, ImmutableArray<KnownType> arguments, KnownType? element)
    {
        Assembly = assembly;
        Handle = handle;
        Arguments = arguments;
        Element = element;
    }

    public CodeAssembly? Assembly { get; }

    public TypeDefinitionHandle Handle { get; }

    public ImmutableArray<KnownType> Arguments { get; }

    /// <summary>The element type for a one-dimensional zero-based array (<c>T[]</c>), or null for a named/generic type.</summary>
    public KnownType? Element { get; }

    public TypeDefinition Definition => Assembly!.Metadata.GetTypeDefinition(Handle);

    private int GenericParameterCount => Element is not null ? 0 : Definition.GetGenericParameters().Count;

    public bool IsArray => Element is not null;

    public bool IsSZArray => Element is not null;

    public bool IsGenericType => Element is null && GenericParameterCount > 0;

    public bool IsGenericTypeDefinition => Element is null && GenericParameterCount > 0 && Arguments.IsEmpty;

    public bool IsConstructedGenericType => Element is null && GenericParameterCount > 0 && !Arguments.IsEmpty;

    public bool ContainsGenericParameters
        => Element is not null ? Element.ContainsGenericParameters
            : IsGenericTypeDefinition || Arguments.Any(static a => a.ContainsGenericParameters);

    public bool IsEnum => Element is null && BaseIsCore("System.Enum");

    public bool IsValueType
        => Element is null && (BaseIsCore("System.Enum") || (BaseIsCore("System.ValueType") && !IsCore("System.Enum")));

    public bool IsNullable => IsCore("System.Nullable`1") && Arguments.Length == 1;

    public bool IsInterface => Element is null && (Definition.Attributes & TypeAttributes.Interface) != 0;

    public bool IsClass => Element is not null || (!IsInterface && !IsValueType);

    public bool IsAbstract => Element is null && (Definition.Attributes & TypeAttributes.Abstract) != 0;

    public bool IsSealed => Element is not null || (Definition.Attributes & TypeAttributes.Sealed) != 0;

    public bool IsByRefLike => Element is null && Assembly!.HasAttributeOfDotnet(Definition.GetCustomAttributes(), "System.Runtime.CompilerServices.IsByRefLikeAttribute");

    public bool IsNested => Element is null && !Definition.GetDeclaringType().IsNil;

    public bool IsPrimitive => Element is null && Assembly!.Name == "System.Private.CoreLib" && Assembly.NameOf(Handle) is
        "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
        or "System.IntPtr" or "System.UIntPtr" or "System.Char" or "System.Double" or "System.Single";

    public string Name => Element is not null ? Element.Name + "[]" : Assembly!.Metadata.GetString(Definition.Name);

    public string? Namespace
    {
        get
        {
            if (Element is not null) return Element.Namespace;
            TypeDefinitionHandle current = Handle;
            while (true)
            {
                TypeDefinition def = Assembly!.Metadata.GetTypeDefinition(current);
                TypeDefinitionHandle outer = def.GetDeclaringType();
                if (outer.IsNil)
                {
                    string ns = Assembly.Metadata.GetString(def.Namespace);
                    return ns.Length == 0 ? null : ns;
                }
                current = outer;
            }
        }
    }

    public string Display
    {
        get
        {
            if (Element is not null) return Element.Display + "[]";
            string own = Assembly!.NameOf(Handle);
            return Arguments.IsEmpty ? own : $"{own}<{string.Join(", ", Arguments.Select(static a => a.Display))}>";
        }
    }

    public bool IsCore(string fullName)
        => Element is null && Assembly!.Name == "System.Private.CoreLib" && Assembly.NameOf(Handle) == fullName;

    private bool BaseIsCore(string fullName)
    {
        EntityHandle baseHandle = Definition.BaseType;
        if (baseHandle.IsNil || baseHandle.Kind == HandleKind.TypeSpecification) return false;
        // A base type that is not found is refused. "No" would be a wrong answer to a question such as IsEnum.
        (CodeAssembly baseAsm, TypeDefinitionHandle baseDef) = Assembly!.Resolve(baseHandle);
        return baseAsm.Name == "System.Private.CoreLib" && baseAsm.NameOf(baseDef) == fullName;
    }

    public static KnownType? TryFrom(CodeAssembly from, CilType raw)
    {
        try
        {
            CilType type = CodeTypes.AsInSignature(raw);
            switch (type.Kind)
            {
                case CilTypeKind.Primitive:
                {
                    CodeAssembly core = from.Library.Load("System.Private.CoreLib");
                    return core.TryFindType("System." + type.Primitive, out TypeDefinitionHandle handle)
                        ? new KnownType(core, handle, [], null) : null;
                }
                case CilTypeKind.Named:
                {
                    (CodeAssembly asm, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
                    return new KnownType(asm, handle, [], null);
                }
                case CilTypeKind.Generic:
                {
                    (CodeAssembly asm, TypeDefinitionHandle handle) = type.Element!.Assembly!.Resolve(type.Element.Handle);
                    if (type.Arguments.Length != asm.Metadata.GetTypeDefinition(handle).GetGenericParameters().Count) return null;
                    var args = ImmutableArray.CreateBuilder<KnownType>(type.Arguments.Length);
                    foreach (CilType arg in type.Arguments)
                    {
                        if (TryFrom(from, arg) is not { } knownArg) return null;
                        args.Add(knownArg);
                    }
                    return new KnownType(asm, handle, args.MoveToImmutable(), null);
                }
                case CilTypeKind.Array:
                    return TryFrom(from, type.Element!) is { } elem ? new KnownType(null, default, [], elem) : null;
                default:
                    return null;
            }
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    public CilType ToCilType()
    {
        if (Element is not null)
        {
            CilType elem = Element.ToCilType();
            return new CilType(CilTypeKind.Array, elem.Text + "[]") { Element = elem };
        }
        var named = new CilType(CilTypeKind.Named, Assembly!.NameOf(Handle)) { Handle = Handle, Assembly = Assembly, IsValueType = IsValueType };
        return Arguments.IsEmpty ? named : Assembly.Types.GetGenericInstantiation(named, [.. Arguments.Select(static a => a.ToCilType())]);
    }

    public KnownType? EnumUnderlyingType()
    {
        if (!IsEnum) return null;
        foreach (FieldDefinitionHandle field in Definition.GetFields())
        {
            FieldDefinition def = Assembly!.Metadata.GetFieldDefinition(field);
            if ((def.Attributes & FieldAttributes.Static) == 0)
                return TryFrom(Assembly, def.DecodeSignature(Assembly.Types, CilContext.None));
        }
        return null;
    }

    public KnownType? GenericTypeDefinition() => IsGenericType ? new KnownType(Assembly, Handle, [], null) : null;

    public bool TryGetBaseType(CodeAssembly from, out KnownType? baseType)
    {
        if (Element is not null)
        {
            CodeAssembly core = from.Library.Load("System.Private.CoreLib");
            if (core.TryFindType("System.Array", out TypeDefinitionHandle arrayHandle))
            {
                baseType = new KnownType(core, arrayHandle, [], null);
                return true;
            }
            baseType = null;
            return false;
        }
        EntityHandle handle = Definition.BaseType;
        if (handle.IsNil)
        {
            baseType = null;
            return true;
        }
        CilContext context = Arguments.IsEmpty ? CilContext.None : new CilContext([.. Arguments.Select(static a => a.ToCilType())], []);
        try
        {
            CilType cilBase = CilMethod.TypeAt(Assembly!, handle, context);
            baseType = TryFrom(Assembly!, cilBase);
            return baseType is not null;
        }
        catch (NotModeledException)
        {
            baseType = null;
            return false;
        }
    }

    public TypeCode GetTypeCode()
    {
        KnownType t = IsEnum ? EnumUnderlyingType() ?? this : this;
        if (t.Element is not null || t.Assembly!.Name != "System.Private.CoreLib") return TypeCode.Object;
        return t.Assembly.NameOf(t.Handle) switch
        {
            "System.DBNull" => TypeCode.DBNull,
            "System.Boolean" => TypeCode.Boolean,
            "System.Char" => TypeCode.Char,
            "System.SByte" => TypeCode.SByte,
            "System.Byte" => TypeCode.Byte,
            "System.Int16" => TypeCode.Int16,
            "System.UInt16" => TypeCode.UInt16,
            "System.Int32" => TypeCode.Int32,
            "System.UInt32" => TypeCode.UInt32,
            "System.Int64" => TypeCode.Int64,
            "System.UInt64" => TypeCode.UInt64,
            "System.Single" => TypeCode.Single,
            "System.Double" => TypeCode.Double,
            "System.Decimal" => TypeCode.Decimal,
            "System.DateTime" => TypeCode.DateTime,
            "System.String" => TypeCode.String,
            _ => TypeCode.Object,
        };
    }

    public bool Equals(KnownType? other)
        => other is not null && Assembly == other.Assembly && Handle == other.Handle
            && Equals(Element, other.Element) && Arguments.SequenceEqual(other.Arguments);

    public override bool Equals(object? obj) => Equals(obj as KnownType);

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Assembly);
        hash.Add(Handle);
        hash.Add(Element);
        foreach (KnownType arg in Arguments) hash.Add(arg);
        return hash.ToHashCode();
    }
}

/// <summary>
/// <c>typeof(T)</c> where the type is known at translation time: comparisons, type queries, enum underlying type, nullable underlying type, passing known types to helpers, and round-trip
/// <c>box</c>/<c>unbox.any</c> on the exact same non-nullable value type.
/// </summary>
internal sealed partial class MethodTranslator
{
    private readonly Dictionary<ModelValue, KnownType> _typeHandles = [];
    private readonly Dictionary<KnownType, ModelValue> _handleValues = [];
    private readonly Dictionary<ModelValue, KnownType> _knownTypes = [];
    private readonly Dictionary<KnownType, ModelValue> _typeValues = [];
    private readonly Dictionary<ModelValue, (ModelValue Value, KnownType Type)> _boxed = [];
    private readonly Dictionary<ModelValue, KnownType> _boxedNullables = [];

    private bool IsKnownType(ModelValue value) => _knownTypes.ContainsKey(value);

    private bool IsTypeHandle(ModelValue value) => _typeHandles.ContainsKey(value);

    private bool IsBoxedValue(ModelValue value) => _boxed.ContainsKey(value);

    private static bool IsTypeSlot(CilType type)
        => type.Kind == CilTypeKind.Named && type.Text is "System.Type" or "System.Reflection.MemberInfo" && IsCoreNamed(type);

    private static bool IsTypeHandleSlot(CilType type)
        => type.Kind == CilTypeKind.Named && type.Text == "System.RuntimeTypeHandle" && IsCoreNamed(type);

    private static bool IsCoreNamed(CilType type)
    {
        try
        {
            return type.Assembly is { } asm && asm.Resolve(type.Handle).Assembly.Name == "System.Private.CoreLib";
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    private ModelValue HandleValue(KnownType type)
    {
        if (_handleValues.TryGetValue(type, out ModelValue? existing)) return existing;
        ModelValue made = _values.Variable(ModelType.Opaque, null);
        _handleValues.Add(type, made);
        _typeHandles.Add(made, type);
        return made;
    }

    private ModelValue TypeValue(KnownType type)
    {
        if (_typeValues.TryGetValue(type, out ModelValue? existing)) return existing;
        ModelValue made = _values.Variable(ModelType.Opaque, null);
        _typeValues.Add(type, made);
        _knownTypes.Add(made, type);
        return made;
    }

    /// <summary>When every normal return of a called method gives the same constant <c>bool</c>, returns that constant so dead branches in the caller (such as <c>INumberBase.CreateChecked</c>) are skipped.</summary>
    private static bool? ConstantReturnBool(MethodModel model, int resultCount)
    {
        if (!model.Method.Signature.ReturnType.Is(PrimitiveTypeCode.Boolean)) return null;
        bool? seen = null;
        var open = new Stack<StepPlace>([model.Root]);
        while (open.TryPop(out StepPlace? place))
        {
            if (place.Step is ReturnStep { Result: { } r })
            {
                ModelValue ret = resultCount == 1 ? r : r.Operation == ModelOperation.Whole && r.Arguments.Count > 0 ? r.Arguments[0] : r;
                bool? value = ret.Operation switch { ModelOperation.True => true, ModelOperation.False => false, _ => null };
                if (value is null || (seen is not null && seen != value)) return null;
                seen = value;
            }
            if (place.Step is LoopStep loop) open.Push(loop.Round);
            foreach (StepPlace next in place.Step.Places) open.Push(next);
        }
        return seen;
    }

    private void ReadToken(CilInstruction instruction, CodeState state)
    {
        EntityHandle token = Token(instruction);
        if (token.Kind == HandleKind.FieldDefinition)
        {
            ReadData(instruction, state);
            return;
        }
        if (token.Kind is not (HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification))
            throw Refuse("the instruction ldtoken", instruction);
        CilType cilType;
        try
        {
            cilType = CilMethod.TypeAt(_assembly, token, _method.Context);
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
        if (KnownType.TryFrom(_assembly, cilType) is not { } known)
            throw Refuse("the instruction ldtoken", instruction);
        Push(state, HandleValue(known));
    }

    private void BoxValue(CilInstruction instruction, CodeState state)
    {
        ModelValue boxed = Pop(state, instruction);
        if (_open is not null)
        {
            Push(state, boxed);
            return;
        }
        try
        {
            CilType cilType = CodeTypes.AsInSignature(CilMethod.TypeAt(_assembly, Token(instruction), _method.Context));
            if (cilType.IsReference || cilType.Is(PrimitiveTypeCode.String))
            {
                // It does nothing with a reference. C# writes it for a value whose type is a type parameter.
                Push(state, boxed);
                return;
            }
            if (KnownType.TryFrom(_assembly, cilType) is { IsValueType: true } known
                && boxed.Type.Kind is ModelTypeKind.Bits or ModelTypeKind.Bool or ModelTypeKind.Real or ModelTypeKind.Record
                && !boxed.Type.HasReferences && !boxed.Type.CanBeNull)
            {
                if (known.IsNullable)
                {
                    ModelValue carrier = _values.Variable(ModelType.Opaque, null);
                    _boxedNullables.Add(carrier, known);
                    Push(state, carrier);
                    return;
                }
                ModelValue narrowed = Narrow(state, boxed, cilType, instruction);
                // When a cast takes the number out again right behind it, .NET leaves both out, and the number keeps the bits for which the type has no place.
                if (!IsFitted(boxed, cilType)) throw Refuse("a number that may not fit its type", instruction);
                ModelValue valueCarrier = _values.Variable(ModelType.Opaque, null);
                _boxed.Add(valueCarrier, (narrowed, known));
                Push(state, valueCarrier);
                return;
            }
        }
        catch (NotModeledException)
        {
            // Fall back to opaque for values that are only forwarded to error messages or exceptions.
        }
        Push(state, _unknown.OfAnyLength());
    }

    private bool UnboxValue(CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        CilType cilType = TypeIn(instruction);
        // The type parameter of a method can stand for a class.
        if (!IsTakenOutOfABox(cilType)) return CastObject(instruction, state, ref place);
        ModelValue value = Pop(state, instruction);
        if (CastBox(value, cilType, ref place) is { } failed) return failed;
        if (_boxed.TryGetValue(value, out (ModelValue Value, KnownType Type) entry)
            && KnownType.TryFrom(_assembly, cilType) is { } target
            && entry.Type.Equals(target))
        {
            Push(state, Widen(entry.Value, cilType, instruction));
            return true;
        }
        throw Refuse("the instruction unbox.any", instruction);
    }

    /// <summary>A <c>Memory</c> stands for its array in a model. It is a struct all the same, and none is null.</summary>
    private static bool IsTakenOutOfABox(CilType type) => !type.IsReference || CodeTypes.ElementOfMemory(type) is not null || CodeTypes.ElementOfSpan(type) is not null;

    private CilMethod WithKnownTypes(CilMethod callee, ModelValue?[] given)
    {
        int before = callee.IsStatic ? 0 : 1;
        var types = new List<CodeTypeArgument>(callee.KnownTypes);
        for (int i = before; i < given.Length; i++)
        {
            if (given[i] is not { } arg || !_knownTypes.TryGetValue(arg, out KnownType? known)) continue;
            types.Add(new CodeTypeArgument(i - before, known));
            given[i] = _unknown.OfAnyLength();
        }
        return new CilMethod(callee.Assembly, callee.Handle, callee.Context, callee.Functions, callee.Initializer, types);
    }

    private static bool IsEnumHasFlag(CilMethod callee)
        => callee is { TypeName: "System.Enum", Name: "HasFlag", IsStatic: false, Assembly.Name: "System.Private.CoreLib" }
            && callee.Signature.ParameterTypes is [var flag]
            && flag.Kind == CilTypeKind.Named && flag.Text == "System.Enum" && IsCoreNamed(flag);

    private void PushHasFlag(CodeState state, ModelValue value, ModelValue flag)
        => Push(state, _values.FromBool(_values.Compare(ModelOperation.Equal, _values.Binary(ModelOperation.And, value, flag), flag)));

    /// <summary>
    /// <c>System.Enum.HasFlag(System.Enum)</c> when both receiver and flag were boxed from the exact same concrete enum type right before a non-virtual <c>call</c>.
    /// Any other <c>HasFlag</c> call (another enum type, null, or a boxed value from elsewhere) is refused by name.
    /// </summary>
    private bool? CallOfEnumHasFlag(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (!IsEnumHasFlag(callee)) return null;
        if (instruction.Operation == ILOpCode.Call && state.Stack.Count >= 2
            && _boxed.TryGetValue(state.Stack[^2], out (ModelValue Value, KnownType Type) self)
            && _boxed.TryGetValue(state.Stack[^1], out (ModelValue Value, KnownType Type) flag)
            && self.Type.IsEnum && self.Type.Equals(flag.Type)
            && self.Value.Type.IsBits && self.Value.Type == flag.Value.Type)
        {
            Pop(state, instruction);
            Pop(state, instruction);
            PushHasFlag(state, self.Value, flag.Value);
            return true;
        }
        throw Refuse($"the method {callee.Display}", instruction);
    }

    /// <summary>
    /// <c>constrained. T; callvirt System.Enum.HasFlag(System.Enum)</c> emitted for generic <c>value.HasFlag(flag)</c>
    /// when <c>T</c> is closed to one concrete enum type and <c>flag</c> was boxed from that exact same enum type.
    /// </summary>
    private bool? CallOfConstrainedEnumHasFlag(CilType constrainedType, CilInstruction instruction, CodeState state)
    {
        if (instruction.Operation != ILOpCode.Callvirt) return null;
        EntityHandle token = Token(instruction);
        if (token.Kind == HandleKind.MemberReference)
        {
            MemberReference member = _assembly.Metadata.GetMemberReference((MemberReferenceHandle)token);
            if (_assembly.Metadata.GetString(member.Name) != "HasFlag" || member.Parent.Kind == HandleKind.TypeSpecification
                || _assembly.NameOf(member.Parent) != "System.Enum")
                return null;
        }
        else if (token.Kind == HandleKind.MethodDefinition)
        {
            MethodDefinition defined = _assembly.Metadata.GetMethodDefinition((MethodDefinitionHandle)token);
            if (_assembly.Metadata.GetString(defined.Name) != "HasFlag" || _assembly.NameOf(defined.GetDeclaringType()) != "System.Enum")
                return null;
        }
        else
        {
            return null;
        }
        CilMethod callee = CilMethod.Resolve(_assembly, token, _method.Context);
        if (!IsEnumHasFlag(callee)) return null;
        if (KnownType.TryFrom(_assembly, constrainedType) is { IsEnum: true } selfType
            && state.Stack.Count >= 2
            && state.Stack[^2].Type == ModelType.Address
            && _boxed.TryGetValue(state.Stack[^1], out (ModelValue Value, KnownType Type) flag)
            && selfType.Equals(flag.Type))
        {
            ModelValue selfValue = Read(state, state.Stack[^2], instruction);
            if (selfValue.Type.IsBits && selfValue.Type == flag.Value.Type)
            {
                // In .NET 10 and 11 the JIT omits zero/sign extension on the flag register in generic Enum.HasFlag for 8- and 16-bit enums.
                if (selfValue.Type.Width < 32)
                    throw Refuse("System.Enum.HasFlag on a generic enum of fewer than 32 bits, where .NET 10 and 11 can read upper register bits", instruction);
                Pop(state, instruction);
                Pop(state, instruction);
                PushHasFlag(state, selfValue, flag.Value);
                return true;
            }
        }
        throw Refuse($"the method {callee.Display}", instruction);
    }

    /// <summary>Calls on a known <c>System.Type</c>, <c>System.RuntimeTypeHandle</c>, or <c>System.Nullable.GetUnderlyingType</c>. Null when not applicable.</summary>
    private bool? CallOfKnownType(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.Assembly.Name != "System.Private.CoreLib") return null;

        // System.Type.GetTypeFromHandle(RuntimeTypeHandle)
        if (callee is { TypeName: "System.Type", Name: "GetTypeFromHandle", IsStatic: true } && callee.Signature.ParameterTypes.Length == 1
            && state.Stack.Count >= 1 && _typeHandles.TryGetValue(state.Stack[^1], out KnownType? fromHandle))
        {
            Pop(state, instruction);
            Push(state, TypeValue(fromHandle));
            return true;
        }

        // System.RuntimeTypeHandle.op_Equality / op_Inequality / Equals(RuntimeTypeHandle)
        if (callee is { TypeName: "System.RuntimeTypeHandle", Name: "Equals", IsStatic: false } && callee.Signature.ParameterTypes.Length == 1
            && state.Stack.Count >= 2 && _typeHandles.TryGetValue(state.Stack[^1], out KnownType? rhEq))
        {
            ModelValue selfRef = state.Stack[^2];
            ModelValue? selfVal = selfRef.Place is { Path.IsEmpty: true } p && p.Variable < _parameters.Count + _localTypes.Length ? state.Variable(p.Variable) : selfRef;
            if (selfVal is not null && _typeHandles.TryGetValue(selfVal, out KnownType? lhEq))
            {
                Pop(state, instruction);
                Pop(state, instruction);
                Push(state, _values.FromBool(_values.Bool(lhEq.Equals(rhEq))));
                return true;
            }
        }
        if (callee is { TypeName: "System.RuntimeTypeHandle", Name: "op_Equality" or "op_Inequality", IsStatic: true } && callee.Signature.ParameterTypes.Length == 2
            && state.Stack.Count >= 2 && _typeHandles.TryGetValue(state.Stack[^1], out KnownType? rh) && _typeHandles.TryGetValue(state.Stack[^2], out KnownType? lh))
        {
            Pop(state, instruction);
            Pop(state, instruction);
            bool eq = lh.Equals(rh);
            Push(state, _values.FromBool(_values.Bool(callee.Name == "op_Equality" ? eq : !eq)));
            return true;
        }

        // System.Type.op_Equality / op_Inequality
        if (callee is { TypeName: "System.Type", Name: "op_Equality" or "op_Inequality", IsStatic: true } && callee.Signature.ParameterTypes.Length == 2
            && state.Stack.Count >= 2 && IsKnownOrNull(state.Stack[^1]) && IsKnownOrNull(state.Stack[^2]))
        {
            ModelValue right = Pop(state, instruction), left = Pop(state, instruction);
            bool eq = left == right;
            Push(state, _values.FromBool(_values.Bool(callee.Name == "op_Equality" ? eq : !eq)));
            return true;
        }

        // System.Object.Equals(object, object) / ReferenceEquals(object, object) when at least one side is a known Type and both are known Type or null
        if (callee is { TypeName: "System.Object", Name: "Equals" or "ReferenceEquals", IsStatic: true } && callee.Signature.ParameterTypes.Length == 2
            && state.Stack.Count >= 2 && IsKnownOrNull(state.Stack[^1]) && IsKnownOrNull(state.Stack[^2])
            && (_knownTypes.ContainsKey(state.Stack[^1]) || _knownTypes.ContainsKey(state.Stack[^2])))
        {
            ModelValue right = Pop(state, instruction), left = Pop(state, instruction);
            Push(state, _values.FromBool(_values.Bool(left == right)));
            return true;
        }

        // System.Type.Equals(Type / object) and System.Object.Equals(object) on a known Type
        if (callee is { TypeName: "System.Type" or "System.Object", Name: "Equals", IsStatic: false } && callee.Signature.ParameterTypes.Length == 1
            && state.Stack.Count >= 2 && IsKnownOrNull(state.Stack[^1])
            && (_knownTypes.ContainsKey(state.Stack[^2]) || (callee.TypeName == "System.Type" && state.Stack[^2] == _null)))
        {
            ModelValue other = Pop(state, instruction), self = Pop(state, instruction);
            if (self == _null) return Fails(_values.True, "System.NullReferenceException", ref place);
            Push(state, _values.FromBool(_values.Bool(self == other)));
            return true;
        }

        // System.Type.GetTypeCode(Type)
        if (callee is { TypeName: "System.Type", Name: "GetTypeCode", IsStatic: true } && callee.Signature.ParameterTypes.Length == 1
            && state.Stack.Count >= 1 && IsKnownOrNull(state.Stack[^1]))
        {
            ModelValue arg = Pop(state, instruction);
            TypeCode code = arg == _null ? TypeCode.Empty : _knownTypes[arg].GetTypeCode();
            Push(state, _values.Literal(32, (ulong)(int)code));
            return true;
        }

        // System.Nullable.GetUnderlyingType(Type)
        if (callee is { TypeName: "System.Nullable", Name: "GetUnderlyingType", IsStatic: true } && callee.Signature.ParameterTypes.Length == 1
            && state.Stack.Count >= 1 && IsKnownOrNull(state.Stack[^1]))
        {
            ModelValue arg = Pop(state, instruction);
            if (arg == _null) return Fails(_values.True, "System.ArgumentNullException", ref place);
            KnownType known = _knownTypes[arg];
            Push(state, known.IsNullable ? TypeValue(known.Arguments[0]) : _null);
            return true;
        }

        // Instance parameterless queries on System.Type / System.Reflection.MemberInfo
        if (!callee.IsStatic && callee.Signature.ParameterTypes.Length == 0
            && callee.TypeName is "System.Type" or "System.Reflection.MemberInfo"
            && state.Stack.Count >= 1
            && (_knownTypes.ContainsKey(state.Stack[^1]) || state.Stack[^1] == _null))
        {
            ModelValue receiver = state.Stack[^1];
            bool isNull = receiver == _null;
            KnownType? known = isNull ? null : _knownTypes[receiver];
            switch (callee.Name)
            {
                case "get_IsValueType": return AnswerBool(known?.IsValueType, ref place);
                case "get_IsEnum": return AnswerBool(known?.IsEnum, ref place);
                case "get_IsPrimitive":
                    if (known is { Element: null, Assembly.Name: "System.Private.CoreLib" } && known.Assembly.NameOf(known.Handle) == "System.Void")
                        throw Refuse("typeof(void).IsPrimitive, which .NET 10 and 11 constant-fold to true", instruction);
                    return AnswerBool(known?.IsPrimitive, ref place);
                case "get_IsArray": return AnswerBool(known?.IsArray, ref place);
                case "get_IsSZArray": return AnswerBool(known?.IsSZArray, ref place);
                case "get_IsPointer": return AnswerBool(known is null ? null : false, ref place);
                case "get_IsByRef": return AnswerBool(known is null ? null : false, ref place);
                case "get_IsGenericParameter": return AnswerBool(known is null ? null : false, ref place);
                case "get_IsClass": return AnswerBool(known?.IsClass, ref place);
                case "get_IsInterface": return AnswerBool(known?.IsInterface, ref place);
                case "get_IsAbstract": return AnswerBool(known?.IsAbstract, ref place);
                case "get_IsSealed": return AnswerBool(known?.IsSealed, ref place);
                case "get_IsByRefLike": return AnswerBool(known?.IsByRefLike, ref place);
                case "get_IsNested": return AnswerBool(known?.IsNested, ref place);
                case "get_IsGenericType": return AnswerBool(known?.IsGenericType, ref place);
                case "get_IsGenericTypeDefinition": return AnswerBool(known?.IsGenericTypeDefinition, ref place);
                case "get_IsConstructedGenericType": return AnswerBool(known?.IsConstructedGenericType, ref place);
                case "get_ContainsGenericParameters": return AnswerBool(known?.ContainsGenericParameters, ref place);
                case "get_Name":
                    Pop(state, instruction);
                    if (isNull) return Fails(_values.True, "System.NullReferenceException", ref place);
                    Push(state, _values.Characters(known!.Name));
                    return true;
                case "get_Namespace":
                    Pop(state, instruction);
                    if (isNull) return Fails(_values.True, "System.NullReferenceException", ref place);
                    Push(state, _values.Characters(known!.Namespace));
                    return true;
                case "get_TypeHandle":
                    Pop(state, instruction);
                    if (isNull) return Fails(_values.True, "System.NullReferenceException", ref place);
                    Push(state, HandleValue(known!));
                    return true;
                case "GetElementType":
                    Pop(state, instruction);
                    if (isNull) return Fails(_values.True, "System.NullReferenceException", ref place);
                    Push(state, known!.Element is { } elem ? TypeValue(elem) : _null);
                    return true;
                case "GetEnumUnderlyingType":
                    Pop(state, instruction);
                    if (isNull) return Fails(_values.True, "System.NullReferenceException", ref place);
                    if (known!.EnumUnderlyingType() is not { } underlying)
                        return Fails(_values.True, "System.ArgumentException", ref place);
                    Push(state, TypeValue(underlying));
                    return true;
                case "GetGenericTypeDefinition":
                    Pop(state, instruction);
                    if (isNull) return Fails(_values.True, "System.NullReferenceException", ref place);
                    if (known!.GenericTypeDefinition() is not { } def)
                        return Fails(_values.True, "System.InvalidOperationException", ref place);
                    Push(state, TypeValue(def));
                    return true;
                case "get_BaseType":
                    if (isNull)
                    {
                        Pop(state, instruction);
                        return Fails(_values.True, "System.NullReferenceException", ref place);
                    }
                    if (!known!.TryGetBaseType(_assembly, out KnownType? baseType)) return null;
                    Pop(state, instruction);
                    Push(state, baseType is null ? _null : TypeValue(baseType));
                    return true;
            }
        }

        return null;

        bool IsKnownOrNull(ModelValue value) => value == _null || _knownTypes.ContainsKey(value);

        bool AnswerBool(bool? answer, ref StepPlace? at)
        {
            Pop(state, instruction);
            if (answer is not { } value) return Fails(_values.True, "System.NullReferenceException", ref at);
            Push(state, _values.FromBool(_values.Bool(value)));
            return true;
        }
    }
}
