// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Text;

namespace Diesis.Proving;

/// <summary>Writes a value as a person writes it in C#.</summary>
internal static class CodeText
{
    /// <param name="value">The value, as <see cref="ModelRunner"/> has it.</param>
    /// <param name="type">Its type in the code. Null for several results of one call.</param>
    public static string Of(object? value, CilType? type)
    {
        switch (value)
        {
            case null: return "nothing";
            // An object of another type than the method tests for.
            case ModelRunner.Perhaps { Content: ModelRunner.Perhaps { Content: null } }: return "new object()";
            case ModelRunner.Perhaps perhaps: return perhaps.Content is { } content ? Of(content, type) : "null";
            case bool yes: return yes ? "true" : "false";
            case double real:
                return double.IsNaN(real) ? "double.NaN" : double.IsPositiveInfinity(real) ? "double.PositiveInfinity" : double.IsNegativeInfinity(real) ? "double.NegativeInfinity"
                    : real.ToString("R", CultureInfo.InvariantCulture) is var digits && digits.All(static c => char.IsAsciiDigit(c) || c == '-') ? digits + ".0" : digits;
            case float real:
                return float.IsNaN(real) ? "float.NaN" : float.IsPositiveInfinity(real) ? "float.PositiveInfinity" : float.IsNegativeInfinity(real) ? "float.NegativeInfinity" : real.ToString("R", CultureInfo.InvariantCulture) + "f";
            case decimal real: return real.ToString(CultureInfo.InvariantCulture) + "m";
            case BigInteger whole: return whole >= long.MinValue && whole <= long.MaxValue ? whole.ToString(CultureInfo.InvariantCulture) : Parsed("System.Numerics.BigInteger", whole.ToString(CultureInfo.InvariantCulture));
            case UInt128 number: return Number(number, type);
            case string text: return Of(text);
            case object[] pairs when type is not null && CodeTypes.PairOfDictionary(type) is var (key, kept):
                string made = $"new System.Collections.Generic.Dictionary<{TypeOf(key)}, {TypeOf(kept)}>";
                return pairs.Length == 0 ? made + "()" : $"{made} {{ {string.Join(", ", pairs.Cast<object[]>().Select(p => $"[{Of(p[0], key)}] = {Of(p[1], kept)}"))} }}";
            case object[] parts when type is not null && ElementsOf(type) is { } element:
                string all = $"[{string.Join(", ", Elements([.. parts.Select(p => Of(p, element))], element))}]";
                // C# makes a span of this, and no memory. An array becomes one by itself.
                return CodeTypes.ElementOfMemory(type) is null ? all : $"({TypeOf(element)}[]){all}";
            case object[] parts when type is not null && CodeTypes.Of(type).Record is { } record: return record.IsNullable ? parts[0] is true ? Of(parts[1], type.Arguments[0]) : "null" : OfFields(type, record, parts);
            case object[] parts: return $"({string.Join(", ", parts.Select(static p => Of(p, null)))})";
            default: return value.ToString()!;
        }
    }

    /// <summary>Writes what a method is given for an <c>object</c> that it tests for a type. A number there has to say its type itself: <c>7</c> is an <c>int</c> and no <c>uint</c>.</summary>
    public static string OfObject(object? value, CilType type)
    {
        string text = Of(value, type);
        while (value is ModelRunner.Perhaps { Content: { } content }) value = content;
        bool saysItsType = type is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Double or PrimitiveTypeCode.Char } || text.StartsWith('(') || text.StartsWith($"{type.Text}.", StringComparison.Ordinal);
        return value is not (UInt128 or BigInteger or double) || saysItsType ? text : WithType(text, TypeOf(type));
    }

    /// <summary>A type as it stands in C#. Of a generic type in another one, each has its own type arguments there: <c>Outer&lt;int&gt;.Inner&lt;long&gt;</c>.</summary>
    public static string TypeOf(CilType type) => type.Kind switch
    {
        CilTypeKind.Array => TypeOf(type.Element!) + "[]",
        CilTypeKind.Generic => TypeOf(type.Element!.Text, type.Arguments),
        CilTypeKind.Named => TypeOf(type.Text, []),
        _ => type.Text,
    };

    /// <param name="name">The name of the type, with the number of the type parameters behind each part that has some.</param>
    /// <param name="arguments">The type arguments of all parts.</param>
    public static string TypeOf(string name, IReadOnlyList<CilType> arguments)
    {
        string[] parts = name.Split('`');
        var text = new StringBuilder(InCode(parts[0]));
        int next = 0;
        foreach (string part in parts[1..])
        {
            int digits = part.TakeWhile(char.IsAsciiDigit).Count();
            // A name that no C# compiler has written can have the sign for itself.
            if (!int.TryParse(part[..digits], NumberStyles.None, CultureInfo.InvariantCulture, out int count))
            {
                text.Append('`').Append(part);
                continue;
            }
            text.Append('<').AppendJoin(", ", arguments.Skip(next).Take(count).Select(TypeOf)).Append('>').Append(InCode(part[digits..]));
            next += count;
        }
        return text.ToString();

        static string InCode(string names) => string.Join('.', names.Split('.').Select(CallText.Name));
    }

    /// <summary>A text as it stands in C#. What a person cannot see on a screen is written by its number, and so is half of a letter.</summary>
    public static string Of(string text)
    {
        var written = new StringBuilder("\"");
        for (int i = 0; i < text.Length; i++)
        {
            char c = text[i];
            if (c is '"' or '\\') written.Append('\\').Append(c);
            else if (c is >= ' ' and <= '~') written.Append(c);
            else if (char.IsLetterOrDigit(c)) written.Append(c);
            else if (i + 1 < text.Length && char.IsSurrogatePair(c, text[i + 1])) written.Append(c).Append(text[++i]);
            else written.Append(CultureInfo.InvariantCulture, $"\\u{(int)c:x4}");
        }
        return written.Append('"').ToString();
    }

    /// <summary>The type of the elements of an array or a list, or null for another type.</summary>
    public static CilType? ElementOf(CilType type) => type.Kind == CilTypeKind.Generic ? type.Arguments is [var only] ? only : null : type.Element;

    /// <summary>The elements, with many equal ones in a row as one piece.</summary>
    private static IEnumerable<string> Elements(string[] elements, CilType type)
    {
        for (int i = 0, next; i < elements.Length; i = next)
        {
            for (next = i + 1; next < elements.Length && elements[next] == elements[i];) next++;
            if (next - i > 5) yield return $".. System.Linq.Enumerable.Repeat{(type.Is(PrimitiveTypeCode.Int32) ? "" : $"<{TypeOf(type)}>")}({elements[i]}, {next - i})";
            else foreach (string one in elements[i..next]) yield return one;
        }
    }

    /// <summary>The type of the elements for an array, a list, a span and a memory. Null for another type.</summary>
    private static CilType? ElementsOf(CilType type) => type.Kind == CilTypeKind.Array ? type.Element : CodeTypes.ElementOfList(type) ?? CodeTypes.ElementShown(type);

    /// <summary>The same where C# would take a value for one of another type, since a second method has the same name. A cast takes the next operand only, so what has an operator is in brackets.</summary>
    public static string WithType(string text, string type)
        => CallText.HasOperator(text) || text.StartsWith('-') ? $"({type})({text})" : text.StartsWith($"({type})", StringComparison.Ordinal) ? text : $"({type}){text}";

    /// <summary>A struct or an object by its fields. Where C# has no way to make one with them, as for a private field with something else than a constructor is given, the text says what it is and does not look like C#.</summary>
    private static string OfFields(CilType type, ModelRecord record, object[] parts)
    {
        string name = TypeOf(type);
        string[] fields = [.. record.Fields.Zip(parts, static (f, p) => $"{NameOf(f)} = {Of(p, f.Code)}")];
        if (HasInitializer(record)) return fields.Length == 0 ? $"new {name}()" : $"new {name} {{ {string.Join(", ", fields)} }}";
        if (KeptByConstructor(record, type.Arguments) is var (kept, byTypes))
            return $"new {name}({string.Join(", ", kept.Select(k => (k.Field < 0 ? "default" : Of(parts[k.Field], record.Fields[k.Field].Code)) is var given && byTypes ? WithType(given, TypeOf(k.Type)) : given))})";
        // A class and one above it can each have a field with one name.
        string[] told = [.. record.Fields.Zip(parts, (f, p) => $"{NameOf(f)}{(f.Home is { } home && record.Fields.Count(o => NameOf(o) == NameOf(f)) > 1 ? " of " + home.NameOf(home.Metadata.GetFieldDefinition(f.Handle).GetDeclaringType()) : "")} = {Of(p, f.Code)}")];
        return told.Length == 0 ? $"a {name}" : $"a {name} with {string.Join(" and ", told)}";
    }

    /// <summary>The name of a field in C#, which for one that the compiler makes is that of its property.</summary>
    private static string NameOf(ModelField field)
    {
        if (field.Home is not { } home || field.Handle.IsNil) return field.Name;
        string name = home.Metadata.GetString(home.Metadata.GetFieldDefinition(field.Handle).Name);
        return CallText.Name(PropertyOf(name) ?? name);
    }

    private static string? PropertyOf(string field) => field.StartsWith('<') && field.IndexOf(">k__", StringComparison.Ordinal) is > 0 and int end ? field[1..end] : null;

    /// <summary>
    /// For each parameter of the constructor that does nothing but keep what it is given, its type and the number of the field where it does so, or less than zero for a field that no model speaks of. That is the one of a record, and of a
    /// class that is written like one. And whether C# needs the types to take it. Null when there is none that keeps all the fields, or when nobody knows whether C# takes it.
    /// </summary>
    private static ((int Field, CilType Type)[] Kept, bool ByTypes)? KeptByConstructor(ModelRecord record, IReadOnlyList<CilType> arguments)
    {
        if (record.IsInterface || record.Base is not null || record.Definition is not var (assembly, type)) return null;
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        if ((definition.Attributes & TypeAttributes.Abstract) != 0 || HasRequired(assembly, definition)) return null;
        (MethodDefinitionHandle Handle, int[] Fields)[] found = [.. definition.GetMethods().Where(m => assembly.Metadata.GetMethodDefinition(m) is var method && assembly.Metadata.StringComparer.Equals(method.Name, ".ctor") && IsSeen(method))
            .Select(m => (m, Kept(assembly.Metadata.GetMethodDefinition(m))!)).Where(static m => m.Item2 is not null)];
        if (found is not [var (handle, fields)]) return null;
        var constructor = new CilMethod(assembly, handle, new CilContext(arguments, []));
        if (CallText.ChoiceOf(constructor) is var choice && choice == Choice.Unknown) return null;
        CilType[] types = [.. constructor.Signature.ParameterTypes];
        // A number in the field is not always one for the constructor: with `_x = (uint)x`, no instruction says that there is another type.
        if (fields.Zip(types).Any(f => f.First >= 0 && record.Fields[f.First].Code is var code && !(code is not null && (code.SameAs(f.Second) || (code.IsReference && f.Second.IsReference))))) return null;
        return ([.. fields.Zip(types)], choice == Choice.ByTypes);

        int[]? Kept(MethodDefinition constructor)
        {
            if (constructor.RelativeVirtualAddress == 0) return null;
            CilInstruction[] code = [.. CilCode.Read(assembly.BodyAt(constructor.RelativeVirtualAddress).GetILReader(), "").Where(static i => i.Operation != ILOpCode.Nop)];
            var kept = new SortedDictionary<int, int>();
            int at = 0;
            while (at + 1 < code.Length && CilStack.ArgumentOf(code[at]) == 0)
            {
                if (CilStack.ArgumentOf(code[at + 1]) is > 0 and int given && at + 2 < code.Length && code[at + 2].Operation == ILOpCode.Stfld && FieldOf(CilStack.TokenOf(code[at + 2])) is { } field && kept.TryAdd(given, field)) at += 3;
                // What a constructor of a class does besides.
                else if (code[at + 1].Operation == ILOpCode.Call && CilStack.TokenOf(code[at + 1]) is { Kind: HandleKind.MemberReference } token
                    && assembly.NameOf(assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).Parent) == "System.Object") at += 2;
                else return null;
            }
            if (at != code.Length - 1 || code[at].Operation != ILOpCode.Ret || !TakesSoMany(assembly.Metadata.GetBlobReader(constructor.Signature), kept.Count)) return null;
            int[] fields = [.. kept.Values];
            return fields.Where(static f => f >= 0).Order().SequenceEqual(Enumerable.Range(0, record.Fields.Count)) ? fields : null;
        }

        // In a generic type the code names a field of the type with its type arguments.
        int? FieldOf(EntityHandle token)
        {
            string name = token.Kind switch
            {
                HandleKind.FieldDefinition => assembly.Metadata.GetString(assembly.Metadata.GetFieldDefinition((FieldDefinitionHandle)token).Name),
                HandleKind.MemberReference => assembly.Metadata.GetString(assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).Name),
                _ => "",
            };
            for (int i = 0; i < record.Fields.Count; i++)
                if (record.Fields[i] is { Home: { } home, Handle: { IsNil: false } handle } && home.Metadata.StringComparer.Equals(home.Metadata.GetFieldDefinition(handle).Name, name)) return i;
            return definition.GetFields().Any(f => assembly.Metadata.StringComparer.Equals(assembly.Metadata.GetFieldDefinition(f).Name, name)) ? -1 : null;
        }
    }

    /// <summary>Whether <c>new</c> has to come with members that C# calls <c>required</c>.</summary>
    private static bool HasRequired(CodeAssembly assembly, TypeDefinition type) => assembly.HasAttribute(type.GetCustomAttributes(), "System.Runtime.CompilerServices.RequiredMemberAttribute");

    private static bool IsSeen(MethodDefinition method) => (method.Attributes & MethodAttributes.MemberAccessMask) is MethodAttributes.Public or MethodAttributes.Assembly or MethodAttributes.FamORAssem;

    private static bool TakesSoMany(BlobReader signature, int parameters)
    {
        signature.ReadSignatureHeader();
        return signature.ReadCompressedInteger() == parameters;
    }

    /// <summary>Whether <c>new T { X = 1 }</c> can write all these fields.</summary>
    private static bool HasInitializer(ModelRecord record)
    {
        if (record.IsInterface || record.Definition is not var (assembly, type)) return false;
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        if ((definition.Attributes & TypeAttributes.Abstract) != 0 || (record.LeftOut.Count > 0 && HasRequired(assembly, definition))) return false;
        return (CodeTypes.IsStruct(assembly, type) || HasMethod(assembly, definition, ".ctor", 0)) && record.Fields.All(f => f.Home is { } home && !f.Handle.IsNil && CanBeWritten(home, f.Handle) && IsFoundByName(assembly, type, f));

        static bool CanBeWritten(CodeAssembly home, FieldDefinitionHandle handle)
            => home.Metadata.GetFieldDefinition(handle) is var field && PropertyOf(home.Metadata.GetString(field.Name)) is { } property ? HasMethod(home, home.Metadata.GetTypeDefinition(field.GetDeclaringType()), "set_" + property, 1, handle)
                : (field.Attributes & (FieldAttributes.InitOnly | FieldAttributes.Static)) == 0 && (field.Attributes & FieldAttributes.FieldAccessMask) is FieldAttributes.Public or FieldAttributes.Assembly or FieldAttributes.FamORAssem;

        static bool HasMethod(CodeAssembly home, TypeDefinition type, string name, int parameters, FieldDefinitionHandle? kept = null)
            => type.GetMethods().Select(home.Metadata.GetMethodDefinition).Any(m => home.Metadata.StringComparer.Equals(m.Name, name) && TakesSoMany(home.Metadata.GetBlobReader(m.Signature), parameters) && IsSeen(m) && (kept is not { } field || OnlyKeeps(home, m, field)));

        // With `set => field = value + 1`, the property keeps something else than it is given, and with `set => _other = value` it keeps it somewhere else.
        static bool OnlyKeeps(CodeAssembly home, MethodDefinition setter, FieldDefinitionHandle field)
            => setter.RelativeVirtualAddress != 0 && CilCode.Read(home.BodyAt(setter.RelativeVirtualAddress).GetILReader(), "").Where(static i => i.Operation != ILOpCode.Nop).ToArray() is
                [{ Operation: ILOpCode.Ldarg_0 }, { Operation: ILOpCode.Ldarg_1 }, { Operation: ILOpCode.Stfld } store, { Operation: ILOpCode.Ret }] && CodeTypes.FieldOf(home, CilStack.TokenOf(store)) is var (owner, written) && owner == home && written == field;
    }

    /// <summary>Whether C# finds a field, or its property, when somebody writes its name behind an object of the class. It begins there, and a class can have a member with a name that one further up has, too.</summary>
    private static bool IsFoundByName(CodeAssembly assembly, TypeDefinitionHandle type, ModelField field)
    {
        string name = field.Home!.Metadata.GetString(field.Home.Metadata.GetFieldDefinition(field.Handle).Name);
        name = PropertyOf(name) ?? name;
        TypeDefinitionHandle home = field.Home.Metadata.GetFieldDefinition(field.Handle).GetDeclaringType();
        while (assembly != field.Home || type != home)
        {
            MetadataReader metadata = assembly.Metadata;
            TypeDefinition definition = metadata.GetTypeDefinition(type);
            if (definition.GetFields().Select(f => metadata.GetFieldDefinition(f).Name).Concat(definition.GetProperties().Select(p => metadata.GetPropertyDefinition(p).Name)).Concat(definition.GetMethods().Select(m => metadata.GetMethodDefinition(m).Name))
                .Concat(definition.GetEvents().Select(e => metadata.GetEventDefinition(e).Name)).Concat(definition.GetNestedTypes().Select(n => metadata.GetTypeDefinition(n).Name)).Any(n => metadata.StringComparer.Equals(n, name)) || definition.BaseType.IsNil) return false;
            (assembly, type) = CilMethod.DefinitionOf(CilMethod.TypeAt(assembly, definition.BaseType, CilContext.None), assembly);
        }
        return CallText.IsName(name);
    }

    private static string Number(UInt128 number, CilType? type)
    {
        CilType? plain = type is null ? null : CodeTypes.Underlying(type);
        string text = plain is not { Kind: CilTypeKind.Primitive } ? Long(number, type?.Text)
            : plain.Primitive switch
            {
                PrimitiveTypeCode.SByte => ((sbyte)(byte)number).ToString(CultureInfo.InvariantCulture),
                PrimitiveTypeCode.Int16 => ((short)(ushort)number).ToString(CultureInfo.InvariantCulture),
                PrimitiveTypeCode.Int32 => ((int)(uint)number) switch { int.MinValue => "int.MinValue", int.MaxValue => "int.MaxValue", var n => n.ToString(CultureInfo.InvariantCulture) },
                PrimitiveTypeCode.Int64 => ((long)(ulong)number) switch { long.MinValue => "long.MinValue", long.MaxValue => "long.MaxValue", var n => n.ToString(CultureInfo.InvariantCulture) },
                PrimitiveTypeCode.Char => $"(char){number.ToString(CultureInfo.InvariantCulture)}",
                _ => number.ToString(CultureInfo.InvariantCulture),
            };
        return plain is not null && type!.Kind != CilTypeKind.Primitive && plain.Kind == CilTypeKind.Primitive ? WithType(text, TypeOf(type)) : text;
    }

    /// <summary>A number of 128 bits. C# has no way to write one that is too large for a <c>long</c> and a <c>ulong</c>.</summary>
    private static string Long(UInt128 number, string? type)
    {
        string text = type == "System.Int128" ? ((Int128)number).ToString(CultureInfo.InvariantCulture) : number.ToString(CultureInfo.InvariantCulture);
        bool isWritten = number <= ulong.MaxValue || (type == "System.Int128" && (Int128)number < 0 && (Int128)number >= long.MinValue);
        return isWritten || type is null ? text : Parsed(type, text);
    }

    private static string Parsed(string type, string digits) => $"{type}.Parse(\"{digits}\")";
}
