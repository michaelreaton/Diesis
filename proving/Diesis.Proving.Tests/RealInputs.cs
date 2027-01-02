// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Proving.Tests;

/// <summary>
/// Makes what a method can be given: any objects whose fields have values of their types. No program may ever make such ones, and the model speaks about them too, but for fields of which the code says what can stand there. Some are
/// given twice, so that two names lead to one thing.
/// </summary>
/// <param name="random">Where the choices come from.</param>
/// <param name="loaded">The assembly of the method.</param>
internal sealed class RealInputs(Random random, Assembly loaded)
{
    private readonly Dictionary<Type, List<object>> _there = [];
    private readonly Dictionary<Type, Type[]> _below = [];

    /// <summary>Objects and structs that a program has made, by their types. Half of the inputs are taken from here where there are some.</summary>
    public Dictionary<Type, List<object>> Found { get; } = [];

    /// <summary>The types of which there can be objects behind an interface or an abstract class, and whose lambdas a delegate can have.</summary>
    public IReadOnlyList<Type> Types { get; init; } = loaded.GetTypes();

    /// <summary>Half of the numbers lie below this one. With objects of a program it is about as much as their arrays are long, so that a number leads to something.</summary>
    public int Below { get; init; } = 6;

    /// <summary>The code, for the fields of which it says what can stand there. A model says nothing of an object that has anything else there.</summary>
    public CodeLibrary? Library { get; init; }

    /// <summary>No object from before is given to the next call. Those of a program stay.</summary>
    public void Forget()
    {
        _there.Clear();
        _pinned.Clear();
    }

    /// <summary>Something for a parameter of a type.</summary>
    public object? For(Type type)
    {
        if (type.IsByRef)
        {
            Type of = type.GetElementType()!;
            // Two parameters may lead to one place. No reference leads into an array of a derived class.
            Type exact = of.MakeArrayType();
            Array places = random.Next(3) == 0 && _there.TryGetValue(exact, out List<object>? known) && known.Find(a => a.GetType() == exact && ((Array)a).Length > 0) is Array old ? old : Elements(of, random.Next(1, 4), isExactly: true);
            List<object> all = _there.TryGetValue(exact, out List<object>? before) ? before : _there[exact] = [];
            if (!all.Contains(places)) all.Add(places);
            return new RealPlace(places, random.Next(places.Length));
        }
        if (type.IsPointer) return random.Next(8) == 0 ? null : Pinned(RealCall.BehindPointer(type));
        if (RealCall.IsSpan(type))
        {
            if (random.Next(10) == 0) return new RealSpan(null, 0, 0);
            Type exact = type.GetGenericArguments()[0].MakeArrayType();
            Array all = (Array)Object(exact, 0)!;
            // .NET makes no span of an array of a derived class.
            if (all.GetType() != exact) all = Elements(exact.GetElementType()!, random.Next(6), isExactly: true);
            int start = random.Next(all.Length + 1);
            return new RealSpan(all, start, random.Next(3) == 0 ? all.Length - start : random.Next(all.Length - start + 1));
        }
        return Value(type, 0);
    }

    /// <summary>A place in an array that stays where it is. There are more numbers than elsewhere, since who takes a pointer often goes through them in steps.</summary>
    private RealPlace Pinned(Type of)
    {
        if (_pinned.TryGetValue(of, out Array? known) && random.Next(3) == 0) return new RealPlace(known, random.Next(known.Length));
        int count = random.Next(2) == 0 ? random.Next(1, 4) : random.Next(1, 40);
        Array places;
        try
        {
            places = (Array)s_allocate.MakeGenericMethod(of).Invoke(null, [count, true])!;
        }
        catch (TypeLoadException)
        {
            throw new NotSupportedException($"{of}, which is too large for an array");
        }
        for (int i = 0; i < places.Length; i++) places.SetValue(Value(of, 1), i);
        _pinned[of] = places;
        return new RealPlace(places, random.Next(3) == 0 ? random.Next(places.Length) : 0);
    }

    private static readonly MethodInfo s_allocate = typeof(GC).GetMethod(nameof(GC.AllocateArray))!;

    private readonly Dictionary<Type, Array> _pinned = [];

    /// <summary>An object of which no constructor has run. If its class has a finalizer, that one never runs: it would be the first to find out.</summary>
    public static object Unfinished(Type type)
    {
        object made = Unwritten(type);
        if (type.GetMethod("Finalize", BindingFlags.Instance | BindingFlags.NonPublic, [])?.DeclaringType is { } own && own != typeof(object)) lock (s_kept) s_kept.Add(made);
        return made;
    }

    private static readonly List<object> s_kept = [];

    private object? Value(Type type, int depth)
    {
        if (type.IsPointer || type.IsFunctionPointer) return null;
        if (type.IsEnum) return Enum.ToObject(type, random.Next(8) == 0 ? random.Next(256) : random.Next(Math.Max(2, type.GetEnumValues().Length + 1)));
        if (type.IsPrimitive) return Number(type);
        if (!type.IsValueType) return random.Next(8) == 0 ? null : Object(type, depth);
        // A handle is an address, and no number may be taken for one.
        if (type == typeof(DependentHandle)) return random.Next(3) == 0 ? default(DependentHandle) : new DependentHandle(Value(typeof(object), depth + 1), Value(typeof(object), depth + 1));
        if (type == typeof(GCHandle)) return default(GCHandle);
        // That of a type, or the one that stands for none.
        if (type == typeof(RuntimeTypeHandle)) return random.Next(3) switch { 0 => default(RuntimeTypeHandle), 1 => typeof(string).TypeHandle, _ => typeof(int[]).TypeHandle };
        // Its fields are not free: .NET has one way only for each number.
        if (type == typeof(BigInteger))
        {
            byte[] bytes = new byte[random.Next(3) switch { 0 => 1, 1 => 5, _ => random.Next(33) }];
            random.NextBytes(bytes);
            return new BigInteger(bytes);
        }
        if (Date(type) is { } date) return date;
        if (type.IsByRefLike) throw new NotSupportedException($"a value of the type {type}");
        if (Nullable.GetUnderlyingType(type) is { } content) return random.Next(3) == 0 ? null : Value(content, depth);
        if (Found.TryGetValue(type, out List<object>? found) && random.Next(3) != 0) return found[random.Next(found.Count)];
        object made = Unwritten(type);
        Fill(made, depth);
        return made;
    }

    /// <summary>A point in time. Its constructors refuse most numbers, and .NET relies on that when it writes one. Null for another type.</summary>
    private object? Date(Type type)
    {
        if (type != typeof(DateTime) && type != typeof(DateOnly) && type != typeof(TimeOnly) && type != typeof(DateTimeOffset)) return null;
        long ticks = random.Next(8) switch { 0 => 0, 1 => DateTime.MaxValue.Ticks, 2 => random.NextInt64(3_652_059) * TimeSpan.TicksPerDay, 3 => random.NextInt64(315_537_897_600) * TimeSpan.TicksPerSecond, _ => random.NextInt64(DateTime.MaxValue.Ticks + 1) };
        var time = new DateTime(ticks, (DateTimeKind)random.Next(3));
        if (type == typeof(DateTime)) return time;
        if (type == typeof(DateOnly)) return DateOnly.FromDateTime(time);
        if (type == typeof(TimeOnly)) return TimeOnly.FromDateTime(time);
        long least = Math.Max(-840, -(ticks / TimeSpan.TicksPerMinute)), most = Math.Min(840, (DateTime.MaxValue.Ticks - ticks) / TimeSpan.TicksPerMinute);
        return new DateTimeOffset(ticks, TimeSpan.Zero).ToOffset(TimeSpan.FromMinutes(random.Next(3) == 0 ? 0 : random.NextInt64(least, most + 1)));
    }

    /// <summary>An object before its constructor has run. .NET runs the static constructor of the type first, and that can fail outside of the program that it was written for.</summary>
    private static object Unwritten(Type type)
    {
        try
        {
            return RuntimeHelpers.GetUninitializedObject(type);
        }
        catch (TypeInitializationException)
        {
            throw new NotSupportedException($"{type}, whose static constructor does not come to its end");
        }
    }

    private void Fill(object made, int depth)
    {
        for (Type? type = made.GetType(); type is not null; type = type.BaseType)
            foreach (FieldInfo field in type.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly))
                if (!field.FieldType.IsPointer && !field.FieldType.IsFunctionPointer && !IsOfRuntime(field)) Set(field, made, InField(field, depth + 1));
    }

    private object? InField(FieldInfo field, int depth)
    {
        if (WhatIsIn(field) is not { } known) return Value(field.FieldType, depth);
        if (known.Classes.Length == 0 || random.Next(8) == 0) return null;
        Type one = known.Classes[random.Next(known.Classes.Length)];
        // There is no array of a class below in it, and no delegate of another method.
        if (one.IsSZArray) return Elements(one.GetElementType()!, depth > 5 ? 0 : random.Next(6), depth, isExactly: true);
        if (known.Codes.Length > 0 && one.IsAssignableTo(typeof(Delegate)))
        {
            MethodInfo runs = known.Codes[random.Next(known.Codes.Length)];
            object? on = runs.IsStatic ? null : Object(runs.DeclaringType!, depth + 1);
            return on is null && !runs.IsStatic ? null : runs.CreateDelegate(one, on);
        }
        return one == typeof(object) ? new object() : one.IsValueType ? Value(one, depth) : Object(one, depth);
    }

    private sealed record KnownContent(Type[] Classes, MethodInfo[] Codes);

    private readonly Dictionary<FieldInfo, KnownContent?> _classes = [];
    private RealMemory? _world;

    /// <summary>The classes of the objects that the code puts into a field, and the methods of its delegates. Null when it can be any.</summary>
    private KnownContent? WhatIsIn(FieldInfo field)
    {
        if (Library is null || field.FieldType.IsValueType) return null;
        if (_classes.TryGetValue(field, out KnownContent? known)) return known;
        try
        {
            Type owner = field.DeclaringType!;
            CilType type = (_world ??= new RealMemory(Library, loaded)).TypeOf(owner);
            FieldInfo declared = owner.IsGenericType ? owner.GetGenericTypeDefinition().GetField(field.Name, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly)! : field;
            CodeAssembly home = CilMethod.DefinitionOf(type, Library.Load("System.Private.CoreLib")).Assembly;
            ClassesGiven.Answer answer = Library.ClassesGiven.In(home, (FieldDefinitionHandle)MetadataTokens.EntityHandle(declared.MetadataToken), type.Arguments);
            if (answer.IsKnown) known = new KnownContent([.. answer.Classes.Select(c => RealMemory.TypeNamed(loaded, Library.NameOf(c)!)).OfType<Type>()], [.. answer.Codes.Select(c => (MethodInfo)_world.MethodOf(c, []))]);
        }
        catch (NotSupportedException)
        {
            // The code has no name for it, and no model speaks about it.
        }
        _classes.Add(field, known);
        return known;
    }

    /// <summary>Where an exception was thrown stands there as addresses, and the runtime trusts them.</summary>
    private static bool IsOfRuntime(FieldInfo field) => field.DeclaringType == typeof(Exception) && field.Name is "_stackTrace" or "_xptrs" or "_ipForWatsonBuckets";

    /// <summary>The first field that is written lets .NET run the static constructor of its type.</summary>
    private static void Set(FieldInfo field, object of, object? to)
    {
        try
        {
            field.SetValue(of, to);
        }
        catch (TargetInvocationException problem) when (problem.InnerException is TypeInitializationException)
        {
            throw new NotSupportedException($"{field.DeclaringType}, whose static constructor does not come to its end");
        }
    }

    private object? Object(Type type, int depth)
    {
        if (type.IsAssignableTo(typeof(MulticastDelegate)) && type.IsSealed) return depth > 5 ? null : Calls(type, depth);
        if (type == typeof(Type)) return OneType(depth);
        if (type.IsAssignableTo(typeof(Delegate)) || type.IsAssignableTo(typeof(MemberInfo)) || type == typeof(Array) || type.Namespace is { } space && (space.StartsWith("System.Threading", StringComparison.Ordinal) || space.StartsWith("System.IO", StringComparison.Ordinal) || space.StartsWith("System.Reflection", StringComparison.Ordinal))) return null;
        if (Found.TryGetValue(type, out List<object>? found) && random.Next(4) != 0) return found[random.Next(found.Count)];
        // .NET alone can make one that works.
        if (RealCultures.Make(type, random) is { } ofCulture) return ofCulture;
        List<object> there = _there.TryGetValue(type, out List<object>? known) ? known : _there[type] = [];
        // Once more what is there already.
        if (there.Count > 0 && (depth > 4 || random.Next(3) == 0)) return there[random.Next(there.Count)];
        if (type == typeof(string)) return Keep(new string([.. Enumerable.Range(0, random.Next(5)).Select(_ => (char)(random.Next(6) == 0 ? random.Next(0x10000) : 'a' + random.Next(3)))]));
        if (type.IsArray) return type.IsSZArray ? depth > 5 ? Array.CreateInstance(type.GetElementType()!, 0) : Elements(AlikeTo(type.GetElementType()!), random.Next(6), depth) : type.GetArrayRank() > 1 ? OfDimensions(type, depth) : null;
        if (depth > 5) return null;
        if (type == typeof(object)) return random.Next(3) switch { 0 => Number(typeof(int)), 1 => Object(typeof(string), depth + 1), _ => Object(typeof(int[]), depth + 1) };
        if (type == typeof(Array)) return Object(random.Next(5) switch { 0 => typeof(int[]), 1 => typeof(object[]), 2 => typeof(string[]), 3 => typeof(object[,]), _ => typeof(long[,]) }, depth);
        if (type.IsAbstract || type.IsInterface)
        {
            if (!_below.TryGetValue(type, out Type[]? below))
                _below.Add(type, below = [.. Types.Where(t => t is { IsAbstract: false, IsValueType: false, ContainsGenericParameters: false } && t.IsAssignableTo(type)), .. GenericBelow(type)]);
            return below.Length == 0 ? null : Object(below[random.Next(below.Length)], depth);
        }
        object made = Unfinished(type);
        there.Add(made);
        Fill(made, depth);
        return made;

        object Keep(object one)
        {
            there.Add(one);
            return one;
        }
    }

    /// <summary>A type of .NET, or an object of a class below <c>Type</c>, which answers in its own way.</summary>
    private Type? OneType(int depth)
    {
        Type[] own = [.. Types.Where(static t => t is { IsAbstract: false, ContainsGenericParameters: false } && t.IsAssignableTo(typeof(Type)))];
        int which = random.Next(10);
        if (which > 1 || own.Length == 0 || depth > 4) return which switch { 0 => new TypeDelegator(typeof(int)), 1 => new TypeDelegator(typeof(string)), 2 => typeof(string), 3 => typeof(DayOfWeek), 4 => typeof(List<int>), 5 => typeof(IDisposable), 6 => typeof(int[]), _ => typeof(int) };
        object made = Unfinished(own[random.Next(own.Length)]);
        Fill(made, depth);
        return (Type)made;
    }

    /// <summary>The generic classes of the assembly with the type arguments of a generic interface or class, and the usual ones of .NET, where they are below it.</summary>
    private IEnumerable<Type> GenericBelow(Type type)
    {
        if (!type.IsGenericType) yield break;
        Type[] arguments = type.GetGenericArguments();
        // A `string[]` is an `IList<object>` as well, and a `uint[]` is an `IList<int>`.
        if (arguments is [var element])
            foreach (Type one in (Type[])[element, .. element == typeof(object) ? [typeof(string)] : element == typeof(int) ? [typeof(uint)] : element == typeof(byte) ? (Type[])[typeof(sbyte)] : []])
                if (one.MakeArrayType() is var array && array.IsAssignableTo(type)) yield return array;
        foreach (Type one in Types.Append(typeof(List<>)).Where(t => t is { IsAbstract: false, IsValueType: false, IsGenericTypeDefinition: true } && t.GetGenericArguments().Length == arguments.Length))
        {
            Type? made = null;
            try
            {
                made = one.MakeGenericType(arguments);
            }
            catch (ArgumentException)
            {
                // Its type parameters ask for something else.
            }
            if (made is not null && made.IsAssignableTo(type)) yield return made;
        }
    }

    /// <summary>To .NET a <c>uint[]</c> is an <c>int[]</c> as well, and now and then one stands there.</summary>
    private Type AlikeTo(Type element) => random.Next(6) != 0 ? element
        : element == typeof(int) ? typeof(uint) : element == typeof(uint) ? typeof(int) : element == typeof(byte) ? typeof(sbyte) : element == typeof(long) ? typeof(ulong) : element;

    private readonly Dictionary<Type, MethodInfo[]> _calls = [];

    /// <summary>A new delegate, one that is there already, or one that calls all that two others call.</summary>
    private Delegate? Calls(Type type, int depth)
    {
        List<object> there = _there.TryGetValue(type, out List<object>? known) ? known : _there[type] = [];
        Delegate? made = random.Next(4) switch
        {
            0 when there.Count > 0 => (Delegate)there[random.Next(there.Count)],
            1 when there.Count > 0 => Delegate.Combine((Delegate)there[random.Next(there.Count)], Call(type, depth)),
            _ => Call(type, depth),
        };
        if (made is not null) there.Add(made);
        return made;
    }

    /// <summary>A delegate of one of the lambdas of the assembly.</summary>
    private Delegate? Call(Type type, int depth)
    {
        if (!_calls.TryGetValue(type, out MethodInfo[]? all))
        {
            MethodInfo invoke = type.GetMethod("Invoke")!;
            Type[] wanted = [invoke.ReturnType, .. invoke.GetParameters().Select(static p => p.ParameterType)];
            all = [.. Types.Where(static t => t is { IsValueType: false, ContainsGenericParameters: false } && t.Name.StartsWith('<'))
                .SelectMany(static t => t.GetMethods(BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly))
                .Where(m => !m.ContainsGenericParameters && m.Name.Contains("b__", StringComparison.Ordinal) && wanted.SequenceEqual([m.ReturnType, .. m.GetParameters().Select(static p => p.ParameterType)]))];
            _calls.Add(type, all);
        }
        if (all.Length == 0) return null;
        MethodInfo method = all[random.Next(all.Length)];
        object? on = method.IsStatic ? null : Object(method.DeclaringType!, depth + 1);
        return on is null && !method.IsStatic ? null : method.CreateDelegate(type, on);
    }

    private Array Elements(Type element, int length, int depth = 0, bool isExactly = false)
    {
        // An array of a derived class can stand where one of its base class is asked for.
        Type of = !isExactly && !element.IsValueType && random.Next(6) == 0 ? BelowIn(element) : element;
        Array made = Array.CreateInstance(of, length);
        for (int i = 0; i < length; i++) made.SetValue(Value(of, depth + 1), i);
        Type type = element.MakeArrayType();
        if (!_there.TryGetValue(type, out List<object>? there)) _there.Add(type, there = []);
        there.Add(made);
        return made;
    }

    /// <summary>An array with several dimensions. Some do not begin at 0.</summary>
    private Array OfDimensions(Type type, int depth)
    {
        int rank = type.GetArrayRank();
        int[] counts = [.. Enumerable.Range(0, rank).Select(_ => depth > 5 ? 0 : random.Next(4))], first = [.. Enumerable.Range(0, rank).Select(_ => random.Next(4) == 0 ? random.Next(-2, 3) : 0)];
        Array made = Array.CreateInstance(type.GetElementType()!, counts, first);
        for (int i = 0; i < made.Length; i++)
        {
            var at = new int[rank];
            for (int d = rank - 1, rest = i; d >= 0; rest /= counts[d--]) at[d] = first[d] + (rest % counts[d]);
            made.SetValue(Value(type.GetElementType()!, depth + 1), at);
        }
        if (!_there.TryGetValue(type, out List<object>? there)) _there.Add(type, there = []);
        there.Add(made);
        return made;
    }

    private Type BelowIn(Type element)
    {
        if (element == typeof(object)) return random.Next(2) == 0 ? typeof(string) : typeof(int[]);
        Type[] below = [.. Types.Where(t => t is { IsValueType: false, ContainsGenericParameters: false } && t != element && t.IsAssignableTo(element))];
        return below.Length == 0 ? element : below[random.Next(below.Length)];
    }

    private object Number(Type type)
    {
        ulong bits = random.Next(12) switch
        {
            0 => 0, 1 => 1, 2 => ulong.MaxValue, 3 => 1UL << random.Next(64), 4 => (1UL << random.Next(64)) - 1, 5 => (ulong)random.NextInt64(long.MinValue, long.MaxValue), 6 => (ulong)random.Next(256),
            _ => (ulong)random.Next(random.Next(2) == 0 ? 6 : Below),
        };
        return Type.GetTypeCode(type) switch
        {
            TypeCode.Boolean => (bits & 1) != 0, TypeCode.Char => (char)bits, TypeCode.SByte => (sbyte)bits, TypeCode.Byte => (byte)bits, TypeCode.Int16 => (short)bits, TypeCode.UInt16 => (ushort)bits,
            TypeCode.Int32 => (int)bits, TypeCode.UInt32 => (uint)bits, TypeCode.Int64 => (long)bits, TypeCode.UInt64 => bits,
            TypeCode.Single => random.Next(4) == 0 ? BitConverter.UInt32BitsToSingle((uint)bits) : (float)(random.Next(40) - 20) / 4, TypeCode.Double => random.Next(4) == 0 ? BitConverter.UInt64BitsToDouble(bits) : (double)(random.Next(40) - 20) / 4,
            _ => type == typeof(nint) ? (object)(nint)bits : (nuint)bits,
        };
    }

    /// <summary>Takes the objects and structs that a program has made, from some of them on: at most so many of each type.</summary>
    public void Take(IEnumerable<object> from, int most)
    {
        var seen = new HashSet<object>(from, ReferenceEqualityComparer.Instance);
        var open = new Queue<object>(seen);
        while (open.TryDequeue(out object? one))
        {
            Type type = one.GetType();
            if (type.IsPointer || type == typeof(Pointer)) continue;
            if (!Found.TryGetValue(type, out List<object>? there)) Found.Add(type, there = []);
            if (there.Count < most) there.Add(one);
            else if (type.IsValueType) continue;
            if (one is string or Delegate or MemberInfo or System.Threading.Thread || type.IsPrimitive || type.IsEnum) continue;
            if (one is Array array)
            {
                Type element = array.GetType().GetElementType()!;
                if (element.IsPrimitive || element.IsPointer) continue;
                int step = Math.Max(1, array.Length / 2000);
                for (int i = 0; i < array.Length; i += step) Go(array.GetValue(i));
                continue;
            }
            for (Type? at = type; at is not null; at = at.BaseType)
                foreach (FieldInfo field in at.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly))
                    if (!field.FieldType.IsPointer && !field.FieldType.IsPrimitive) Go(field.GetValue(one));
        }

        void Go(object? next)
        {
            if (next is not null && (next.GetType().IsValueType || seen.Add(next))) open.Enqueue(next);
        }
    }
}
