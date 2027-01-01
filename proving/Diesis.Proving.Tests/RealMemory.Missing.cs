// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Proving.Tests;

/// <summary>What the runs need when a model was made without the file of a library that .NET has: there, a type and its members have names and no numbers, and a struct is one number.</summary>
internal sealed partial class RealMemory
{
    private const BindingFlags Every = BindingFlags.Static | BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;

    private static TypeDefinitionHandle DefinitionIn(CodeAssembly missing, Type type)
        => missing.TryFindType(type.FullName!.Replace('+', '.'), out TypeDefinitionHandle found) ? found : throw new NotSupportedException($"the type {type}, which the program does not name");

    /// <summary>The number of the first cell that a model knows of an object.</summary>
    private ulong BeginOf(object one) => one is Array or string or Statics or Delegate || one.GetType().IsValueType ? 0 : library.MemoryLayouts.OfObject(TypeOf(one.GetType())).Begin;

    /// <summary>The fields that the program names.</summary>
    private static IEnumerable<(FieldDefinitionHandle Handle, FieldInfo Field)> NamedFields(CodeAssembly missing, Type type, bool isStatic)
    {
        Type declared = type.IsGenericType ? type.GetGenericTypeDefinition() : type;
        if (!missing.TryFindType(declared.FullName!.Replace('+', '.'), out TypeDefinitionHandle found)) yield break;
        foreach (FieldDefinitionHandle handle in missing.Metadata.GetTypeDefinition(found).GetFields())
            if (type.GetField(missing.Metadata.GetString(missing.Metadata.GetFieldDefinition(handle).Name), Every) is { } field && field.IsStatic == isStatic) yield return (handle, field);
    }

    /// <summary>A method of such a library, by its name and its types.</summary>
    private MethodBase MethodIn(Type type, CilMethod method)
    {
        MethodBase[] alike = [.. (method.IsConstructor ? type.GetConstructors(Every).AsEnumerable<MethodBase>() : type.GetMethods(Every)).Where(m => m.Name == method.Name && m.IsStatic == method.IsStatic
            && m.GetParameters().Length == method.Signature.ParameterTypes.Length && (m.IsGenericMethod ? m.GetGenericArguments().Length : 0) == method.TypeArguments.Count)];
        if (method.TypeArguments.Count > 0) alike = [.. alike.Select(m => ((MethodInfo)m).MakeGenericMethod([.. method.TypeArguments.Select(t => TypeOf(t) ?? throw new NotSupportedException($"the type {t.Text}"))]))];
        alike = [.. alike.Where(m => m.GetParameters().Zip(method.Signature.ParameterTypes).All(p => IsOne(p.First.ParameterType, p.Second)))];
        return alike is [var only] ? only : throw new NotSupportedException($"{alike.Length} methods for {method.Display}");

        bool IsOne(Type real, CilType type) => real.IsByRef ? type.IsPlace && IsOne(real.GetElementType()!, type.Element!) : !type.IsPlace && CodeLibrary.ByHome.Equals(TypeOf(real), MemoryLayouts.Unmarked(type));
    }

    /// <summary>The values of structs that are no enums, each with its number. The first one that is there, <c>default</c>, has the number 0.</summary>
    private readonly Dictionary<Type, List<object>> _ofMissing = [];

    /// <summary>The number that a model has for such a value.</summary>
    private byte[] NumberOfMissing(ref byte place, Type type)
    {
        if (type.IsEnum)
        {
            Span<byte> own = MemoryMarshal.CreateSpan(ref place, RuntimeHelpers.SizeOf(type.TypeHandle));
            Type under = Enum.GetUnderlyingType(type);
            long number = own.Length switch
            {
                1 => under == typeof(sbyte) ? (sbyte)own[0] : own[0],
                2 => under == typeof(short) ? MemoryMarshal.Read<short>(own) : MemoryMarshal.Read<ushort>(own),
                // On the stack it has a sign.
                4 => MemoryMarshal.Read<int>(own),
                _ => MemoryMarshal.Read<long>(own),
            };
            return BitConverter.GetBytes(number);
        }
        object value = RuntimeHelpers.Box(ref place, type.TypeHandle)!;
        if (!_ofMissing.TryGetValue(type, out List<object>? all)) _ofMissing.Add(type, all = [RuntimeHelpers.GetUninitializedObject(type)]);
        int at = all.FindIndex(v => AreSame(v, value, type));
        if (at < 0)
        {
            at = all.Count;
            all.Add(value);
        }
        return BitConverter.GetBytes((long)at);
    }

    /// <summary>Puts the value with a number to where it belongs.</summary>
    private void StoreMissing(byte[] number, ref byte place, Type type)
    {
        int size = RuntimeHelpers.SizeOf(type.TypeHandle);
        if (type.IsEnum)
        {
            Span<byte> there = MemoryMarshal.CreateSpan(ref place, size);
            if (!there.SequenceEqual(number.AsSpan(0, size))) number.AsSpan(0, size).CopyTo(there);
            return;
        }
        long at = BitConverter.ToInt64(number);
        if (!_ofMissing.TryGetValue(type, out List<object>? all)) _ofMissing.Add(type, all = [RuntimeHelpers.GetUninitializedObject(type)]);
        if (at < 0 || at >= all.Count) throw new NotSupportedException($"a value of {type} that nobody has made");
        // Through an array the collector knows what is written.
        Array one = Array.CreateInstance(type, 1);
        one.SetValue(all[(int)at], 0);
        foreach (FieldInfo field in type.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic))
        {
            ref byte from = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(one), OffsetOf(field)), to = ref Unsafe.Add(ref place, OffsetOf(field));
            if (!field.FieldType.IsValueType) Unsafe.As<byte, object?>(ref to) = Unsafe.As<byte, object?>(ref from);
            else if (field.FieldType.IsPrimitive) MemoryMarshal.CreateSpan(ref from, RuntimeHelpers.SizeOf(field.FieldType.TypeHandle)).CopyTo(MemoryMarshal.CreateSpan(ref to, RuntimeHelpers.SizeOf(field.FieldType.TypeHandle)));
            else throw new NotSupportedException($"the field {field} of {type}");
        }
    }

    private static bool AreSame(object? one, object? other, Type type)
        => !type.IsValueType ? ReferenceEquals(one, other) : type.IsPrimitive || type.IsEnum ? one!.Equals(other)
            : type.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic).All(f => AreSame(f.GetValue(one), f.GetValue(other), f.FieldType));
}
