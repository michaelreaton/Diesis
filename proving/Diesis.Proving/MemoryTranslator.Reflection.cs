// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Types as values: <c>typeof(T)</c>, <c>o.GetType()</c>, and what a program asks of them.</summary>
/// <remarks>
/// .NET has one object for each type, and it is the same one as long as the type is there. In a model it is <c>Dotnet.typeOf</c> of the name of the type. What .NET says of a type is an answer that nobody knows and that is always
/// the same, unless the type stands in the code: then it is known here. .NET keeps what it was asked in the object of a type, at any time and without a trace in the code, so no model speaks of the fields of one.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    private const string ClassOfTypes = "System.RuntimeType";

    /// <summary>The types that the code of the method names, by their objects.</summary>
    private readonly Dictionary<ModelValue, CilType> _namedTypes = [];

    /// <summary>The object that .NET has for a type.</summary>
    private ModelValue ObjectOfType(CilType type, CilInstruction instruction)
    {
        type = CodeTypes.AsInSignature(MemoryLayouts.Unmarked(type));
        ModelValue number = _values.Calculate(RealFunction.Named("Dotnet.typeOf"), NameIn(type, instruction));
        _namedTypes.TryAdd(number, type);
        _new.Add(number);
        return IsType(number);
    }

    /// <summary>Notes that a number is that of an object for a type.</summary>
    private ModelValue IsType(ModelValue number)
    {
        _classesOfValues.TryAdd(number, CoreType(ClassOfTypes));
        return number;
    }

    /// <summary>What <c>ldtoken</c> gives for a type: a struct with its object.</summary>
    private MemorySlot HandleOfType(ModelValue type) => new(StackKind.Struct, [type]) { Layout = _layouts.Of(CoreType("System.RuntimeTypeHandle")) };

    /// <summary>The type whose object a value is, when the code names it.</summary>
    private CilType? NamedType(ModelValue number) => _namedTypes.GetValueOrDefault(number);

    /// <summary>The object of which a value is the type, and the memory in which it was asked for.</summary>
    private static (ModelValue Memory, ModelValue Object)? TypeOfWhat(ModelValue number)
        => number.Operation == ModelOperation.Calculate && RealFunction.All[(int)number.Literal].Name == "Dotnet.Memory.typeOf" ? (number.Arguments[0], number.Arguments[1]) : null;

    /// <summary>The type of an object, as <c>GetType</c> gives it.</summary>
    private static void TypeOfObject(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue number = call.Given[0].Kind == StackKind.Object ? call.Given[0].Single : throw t.Refuse("the type of a struct", call.Instruction);
        if (!t.AskForObject(number, state, ref at)) return;
        ModelValue type = t.ExactOf(number, state) is { } exact ? t.ObjectOfType(exact, call.Instruction) : t.IsType(t.Of("typeOf", WithoutWrites(state.Memory), number));
        Push(state, t.OnObject(t.CoreType(ClassOfTypes), type));
    }

    /// <summary>Whether two objects are one. Of types that the code names it is known, and for the type of an object the model asks what the object is.</summary>
    private ModelValue IsOneObject(ModelValue a, ModelValue b)
    {
        if ((IsNew(a) && b.IsLiteral && b.Literal == 0) || (IsNew(b) && a.IsLiteral && a.Literal == 0)) return _values.False;
        if (NamedType(a) is { } one && NamedType(b) is { } other) return AreOne(one, other);
        if (TypeOfWhat(a) is { } x && NamedType(b) is not null) return Of("isOf", x.Memory, x.Object, b.Arguments[0]);
        if (TypeOfWhat(b) is { } y && NamedType(a) is not null) return Of("isOf", y.Memory, y.Object, a.Arguments[0]);
        if (TypeOfWhat(a) is { } first && TypeOfWhat(b) is { } second && first.Memory == second.Memory) return Of("isSameType", first.Memory, first.Object, second.Object);
        return _values.Equal(a, b);
    }

    // ---- what is asked of a type ----------------------------------------------------------

    private static Meaning? MeaningOfType(CilMethod called, int count) => (called.Name, count) switch
    {
        ("GetTypeFromHandle", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
        {
            if (c.Given[0] is not { Kind: StackKind.Struct, Leaves: [{ } number] }) throw t.Refuse("a type that is not known", c.Instruction);
            Push(s, t.OnObject(t.CoreType(ClassOfTypes), number));
        },
        ("get_TypeHandle", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TypeIn(c, 0, s, ref at) is { } type) Push(s, t.HandleOfType(type));
        },
        ("op_Equality", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.IsOneType(c, s, ref at) is { } same) t.PushBool(s, same);
        },
        ("op_Inequality", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.IsOneType(c, s, ref at) is { } same) t.PushBool(s, t._values.Not(same));
        },
        // The one that takes any object asks for the same object. The one that takes a type asks it which type of .NET it stands for, and a class below `Type` says that itself.
        ("Equals", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TypeIn(c, 0, s, ref at) is not { } type) return;
            ModelValue other = c.Given[1].Single;
            ModelValue isKnown = c.Method.Signature.ParameterTypes[0].Is(PrimitiveTypeCode.Object) ? t._values.True : t.IsNullOrOfNet(other, s);
            if (isKnown == t._values.True) t.PushBool(s, t.IsOneObject(type, other));
            else if (t.Either(isKnown, s, ref at, (MemoryState _, ref StepPlace? _) => t.IsOneObject(type, other), (MemoryState own, ref StepPlace? there) =>
            {
                t.CallAsItIs(c, own, ref there);
                return there is null ? null : t._values.Not(t._values.Equal(t.Pop(own, c.Instruction).Single, t._values.Literal(32, 0)));
            }) is { } same) t.PushBool(s, same);
        },
        ("GetHashCode", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TypeIn(c, 0, s, ref at) is { } type) Push(s, StackKind.Int32, t._values.Calculate(RealFunction.Named("Dotnet.identityHash"), type));
        },
        ("get_UnderlyingSystemType", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TypeIn(c, 0, s, ref at) is { } type) Push(s, t.OnObject(t.CoreType(ClassOfTypes), type));
        },
        ("get_IsEnum" or "get_IsValueType" or "get_IsPrimitive" or "get_IsArray" or "get_IsSZArray" or "get_IsInterface" or "get_IsClass" or "get_IsAbstract" or "get_IsSealed" or "get_IsGenericType" or "get_IsGenericTypeDefinition"
            or "get_IsConstructedGenericType" or "get_IsGenericParameter" or "get_ContainsGenericParameters" or "get_IsPublic" or "get_IsNotPublic" or "get_IsNested" or "get_IsNestedPublic" or "get_IsNestedPrivate" or "get_IsNestedAssembly"
            or "get_IsNestedFamily" or "get_IsNestedFamORAssem" or "get_IsNestedFamANDAssem" or "get_IsVisible" or "get_IsByRef" or "get_IsByRefLike" or "get_IsPointer" or "get_HasElementType" or "get_IsSpecialName" or "get_IsSerializable", 0) => SaysOfType,
        ("IsAssignableFrom" or "IsSubclassOf", 1) => SaysOfTwoTypes,
        ("IsInstanceOfType", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TypeIn(c, 0, s, ref at) is not { } type) return;
            ModelValue number = c.Given[1].Single;
            CilType? exact = t.ExactOf(number, s);
            // What can be assigned goes by the class alone. What an object is, it can say itself.
            if (!number.IsLiteral) t.AskWhoSaysInterfaces(exact, t.NamedType(type) is not { } named || CanBeInterface(named), c.Instruction);
            ModelValue of = exact is not null ? t.ObjectOfType(exact, c.Instruction) : t.Of("typeOf", WithoutWrites(s.Memory), number);
            t.PushBool(s, t._values.And(t._values.Not(t.IsNull(number)), t.SaysOf(type, "IsAssignableFrom", of)));
        },
        ("get_Assembly", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushOfType("Assembly", "System.Reflection.RuntimeAssembly", c, s, ref at),
        ("get_Module", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushOfType("Module", "System.Reflection.RuntimeModule", c, s, ref at),
        ("get_BaseType" or "get_DeclaringType" or "GetElementType", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushOfType(QuestionOf(c.Method), null, c, s, ref at),
        ("GetGenericTypeDefinition", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TypeIn(c, 0, s, ref at) is { } type && t.Fails(t._values.Not(t.SaysOf(type, "IsGenericType")), "System.InvalidOperationException", s, ref at)) Push(s, t.OnObject(t.CoreType(ClassOfTypes), t.IsType(t.GivesOf(type, "GetGenericTypeDefinition"))));
        },
        ("get_IsActualEnum", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.NamedType(c.Given[0].Single) is { Kind: CilTypeKind.Named or CilTypeKind.Generic or CilTypeKind.Primitive } type) t.PushBool(s, t._values.Bool(CodeTypes.Underlying(type) != type));
            else t.CallAsItIs(c, s, ref at);
        },
        ("GetEnumUnderlyingType", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.NamedType(c.Given[0].Single) is { } named && CodeTypes.Underlying(named) is var number && number != named)
            {
                Push(s, t.OnObject(t.CoreType(ClassOfTypes), t.ObjectOfType(number, c.Instruction)));
                return;
            }
            if (t.TypeIn(c, 0, s, ref at) is { } type && t.Fails(t._values.Not(t.SaysOf(type, "IsEnum")), "System.ArgumentException", s, ref at)) Push(s, t.OnObject(t.CoreType(ClassOfTypes), t.IsType(t.GivesOf(type, "GetEnumUnderlyingType"))));
        },
        ("GetTypeCode", 1) when called.IsStatic => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            // Of null it is TypeCode.Empty.
            ModelValue number = c.Given[0].Single, isNull = t.IsNull(number);
            if (!t.Require(t._values.Or(isNull, t.IsRuntimeType(number, s)), ref at, Lost, s)) return;
            Push(s, StackKind.Int32, t._values.Select(isNull, t._values.Literal(32, 0), t._values.Resize(t.GivesOf(number, "GetTypeCode"), 32, signed: false)));
        },
        ("get_Name" or "get_FullName" or "get_Namespace" or "get_AssemblyQualifiedName" or "ToString", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TypeIn(c, 0, s, ref at) is { } type) t.PushTextOfType(type, QuestionOf(c.Method), s);
        },
        _ => null,
    };

    /// <summary>What .NET says of a type as a text. It keeps the text for the next time, but the collector can take it.</summary>
    private void PushTextOfType(ModelValue type, string question, MemoryState state)
    {
        ModelValue before = state.Memory, asked = _values.Text(ModelType.Text, question), isNull = _values.False, units;
        if (NamedType(type) is { } named && ReflectedNames.TryGet(named, question, out string? text))
        {
            if (text is null)
            {
                Push(state, OnObject(TypeOfText, Number(0)));
                return;
            }
            units = UnitsOf(text);
        }
        else
        {
            units = _values.Calculate(RealFunction.Named("Dotnet.typeText"), type, asked);
            // A type parameter has no full name, and a type can be in no namespace. An object is of a type that has one.
            if (question is not ("Name" or "ToString") && (question == "Namespace" || (TypeOfWhat(type) is null && NamedType(type) is null))) isNull = SaysOf(type, "HasNo" + question);
        }
        ModelValue number = Of("keptTypeText", before, type, asked);
        ModelValue with = Of("withText", Of("ask", before), number, units);
        if (isNull == _values.False) PushText(number, units, with, state);
        else PushText(_values.Select(isNull, Number(0), number), _values.Select(isNull, NoCharacters, units), _values.Select(isNull, before, with), state, canBeNull: true);
    }

    /// <summary>What <c>GetClassName</c> of an exception gives: the text of its type.</summary>
    private static void NameOfClass(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue number = call.Given[0].Single;
        if (t.AskForObject(number, state, ref at)) t.PushTextOfType(t.ExactOf(number, state) is { } exact ? t.ObjectOfType(exact, call.Instruction) : t.IsType(t.Of("typeOf", WithoutWrites(state.Memory), number)), "ToString", state);
    }

    /// <summary>The name of a property without the <c>get_</c> of its method.</summary>
    private static string QuestionOf(CilMethod called) => called.Name.StartsWith("get_", StringComparison.Ordinal) ? called.Name["get_".Length..] : called.Name;

    /// <summary>Whether an object is one that .NET has for a type. A program can derive classes of its own from <c>Type</c>.</summary>
    private ModelValue IsRuntimeType(ModelValue number, MemoryState state) => IsExactly(state, number, CoreType(ClassOfTypes), _now);

    /// <summary>Whether a type is null or one of .NET. Every other one is of a class below <c>Type</c>, which answers in its own way.</summary>
    private ModelValue IsNullOrOfNet(ModelValue type, MemoryState state) => _values.Or(IsNull(type), IsRuntimeType(type, state));

    /// <summary><c>ObjectDisposedException.ThrowIf</c>. The message has the name of a class in it. Given a type, .NET asks it for its name, and a class below <c>Type</c> can have an answer of its own.</summary>
    private static void ThrowIfDisposed(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue isDisposed = t._values.Not(t._values.Equal(call.Given[0].Single, t._values.Literal(32, 0)));
        ModelValue isKnown = call.Method.Signature.ParameterTypes[1].Is(PrimitiveTypeCode.Object) ? t._values.True : t.IsNullOrOfNet(call.Given[1].Single, state);
        if (t.Fails(t._values.And(isDisposed, isKnown), "System.ObjectDisposedException", state, ref at) && isKnown != t._values.True) t.CallAsItIs(call, state, ref at);
    }

    /// <summary>What a call is given as a type. For an object of another class nothing is said.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? TypeIn(MemoryCall call, int number, MemoryState state, ref StepPlace? at)
    {
        ModelValue type = call.Given[number].Kind == StackKind.Object ? call.Given[number].Single : throw Refuse("a type that is not known", call.Instruction);
        return Require(IsRuntimeType(type, state), ref at, Lost, state) ? type : null;
    }

    /// <summary><c>==</c> of two types. For two objects of classes that are derived from <c>Type</c> it asks one of them.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? IsOneType(MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (call.Given is not [{ Kind: StackKind.Object } a, { Kind: StackKind.Object } b]) throw Refuse("a type that is not known", call.Instruction);
        ModelValue same = IsOneObject(a.Single, b.Single);
        ModelValue isSure = _values.Or(_values.Or(IsNull(a.Single), IsNull(b.Single)), _values.Or(IsRuntimeType(a.Single, state), IsRuntimeType(b.Single, state)));
        return Require(_values.Or(isSure, same), ref at, Lost, state) ? same : null;
    }

    private ModelValue SaysOf(ModelValue type, string question, ModelValue? other = null)
        => other is null && NamedType(type) is { } named && AnswerFor(named, question) is { } answer ? _values.Bool(answer)
            : _values.Calculate(RealFunction.Named("Dotnet.typeSays"), type, _values.Text(ModelType.Text, question), other ?? Number(0));

    private ModelValue GivesOf(ModelValue type, string question) => _values.Calculate(RealFunction.Named("Dotnet.typeGives"), type, _values.Text(ModelType.Text, question));

    private static void SaysOfType(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (t.TypeIn(call, 0, state, ref at) is { } type) t.PushBool(state, t.SaysOf(type, QuestionOf(call.Method)));
    }

    private static void SaysOfTwoTypes(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (t.TypeIn(call, 0, state, ref at) is not { } type) return;
        ModelValue other = call.Given[1].Single, isNull = t.IsNull(other);
        if (call.Method.Name == "IsSubclassOf")
        {
            if (!t.Fails(isNull, "System.ArgumentNullException", state, ref at)) return;
            isNull = t._values.False;
        }
        if (!t.Require(t._values.Or(isNull, t.IsRuntimeType(other, state)), ref at, Lost, state)) return;
        t.PushBool(state, t._values.And(t._values.Not(isNull), t.SaysOf(type, call.Method.Name, other)));
    }

    /// <summary>An object that belongs to a type.</summary>
    /// <param name="question">What was asked for.</param>
    /// <param name="exact">Its class. Null when it is a type, or nothing.</param>
    /// <param name="call">The call.</param>
    /// <param name="state">What is there now.</param>
    /// <param name="at">Where steps are written.</param>
    private void PushOfType(string question, string? exact, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (TypeIn(call, 0, state, ref at) is not { } type) return;
        ModelValue number = GivesOf(type, question);
        if (exact is not null) _classesOfValues.TryAdd(number, CoreType(exact));
        Push(state, OnObject(CoreType(exact ?? ClassOfTypes), number));
    }

    /// <summary>What .NET says of a type that the code names. Null for what only the runtime knows.</summary>
    private static bool? AnswerFor(CilType type, string question)
    {
        // Of what stands for a type parameter here it is known that it is a class, an interface, an array or a delegate.
        if (type.Kind == CilTypeKind.AnyClass) return question is "IsValueType" or "IsPrimitive" or "IsEnum" ? false : null;
        if (type.Kind is CilTypeKind.Other || type.IsPlace) return null;
        if (question == "IsArray") return type.Kind == CilTypeKind.Array;
        if (type.Kind == CilTypeKind.Array) return null;
        if (MissingLibrary.Has(type) && CilMethod.DefinitionOf(type, type.Assembly ?? type.Element!.Assembly!) is var (missing, its)) return MissingLibrary.AnswerFor(missing.Metadata.GetTypeDefinition(its), question);
        switch (question)
        {
            case "IsValueType": return CodeTypes.IsStruct(type);
            case "IsPrimitive": return IsPrimitive(type);
            case "IsEnum": return CodeTypes.Underlying(type) != type;
        }
        if (type.Kind == CilTypeKind.Primitive) return question is "IsInterface" ? false : null;
        CilType declared = type.Kind == CilTypeKind.Generic ? type.Element! : type;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = declared.Assembly!.Resolve(declared.Handle);
        TypeAttributes attributes = assembly.Metadata.GetTypeDefinition(handle).Attributes;
        return question switch
        {
            "IsInterface" => (attributes & TypeAttributes.Interface) != 0,
            "IsClass" => (attributes & TypeAttributes.Interface) == 0 && !CodeTypes.IsStruct(type),
            "IsAbstract" => (attributes & TypeAttributes.Abstract) != 0,
            "IsSealed" => (attributes & TypeAttributes.Sealed) != 0,
            _ => null,
        };
    }

    /// <summary><c>Activator.CreateInstance&lt;T&gt;()</c> for a type that is known: what <c>new</c> does, but an exception of the constructor is in another one.</summary>
    private static void NewByReflection(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CilType type = call.TypeArgument;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, t._method.Assembly);
        CilMethod? constructor = CilMethod.OfType(assembly, handle, ".ctor").SingleOrDefault(static m => m is { IsStatic: false, Signature.ParameterTypes.Length: 0 });
        if (CodeTypes.IsStruct(type))
        {
            if (constructor is not null) throw t.Refuse("a struct with a constructor of its own, made by reflection", call.Instruction);
            MemoryLayout layout = t.LayoutOf(type, call.Instruction);
            Push(state, t.OnStack(layout, t.Zeros(layout), call.Instruction));
            return;
        }
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic) || CodeTypes.IsDelegate(assembly, handle) || (assembly.Metadata.GetTypeDefinition(handle).Attributes & TypeAttributes.Abstract) != 0) throw t.Refuse($"{type.Text}, made by reflection", call.Instruction);
        if (constructor is not { IsPublic: true })
        {
            t.Raise("System.MissingMethodException", state, at!);
            at = null;
            return;
        }
        constructor = new CilMethod(assembly, constructor.Handle, new CilContext(type.Arguments, []));
        if (t._code.NameOfUnknown(constructor) is not null) throw t.Refuse($"{type.Text}, made by reflection", call.Instruction);
        t.MakeObject(type, assembly, handle, new MemoryCall(call.Instruction, constructor, []), state, ref at, wraps: true);
    }
}
