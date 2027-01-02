// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using System.Text.RegularExpressions;

namespace Diesis.Proving.Tests;

/// <summary>An object of .NET in a cell that was read just now, or null.</summary>
internal sealed record RealReference(object? Object);

/// <summary>The objects of .NET as the memory of a model has them. They are read when the model asks for them, so it has to run before the method does.</summary>
/// <param name="library">Where the code is.</param>
/// <param name="loaded">The assembly whose methods run.</param>
/// <param name="seed">Which bytes stand where nobody has written.</param>
internal sealed partial class RealMemory(CodeLibrary library, Assembly loaded, int seed = 0) : IRunWorld
{
    private readonly Dictionary<object, ulong> _numbers = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<ulong, object> _objects = [];

    /// <summary>The static fields of a type are an object of the model, and of .NET none.</summary>
    private sealed record Statics(Type Type, bool IsOfThread);

    private readonly Dictionary<string, ulong> _statics = [];

    public ulong NumberOf(object? one)
    {
        if (one is null) return 0;
        if (_numbers.TryGetValue(one, out ulong number)) return number;
        _numbers.Add(one, number = (ulong)_numbers.Count + 1);
        _objects.Add(number, one);
        return number;
    }

    public bool TryFind(ulong number, out object? one) => _objects.TryGetValue(number, out one);

    public bool TryFind(object one, out ulong number) => _numbers.TryGetValue(one, out number);

    public RunObject? Load(ulong number)
    {
        return _objects.TryGetValue(number, out object? one) ? Load(one) : null;
    }

    private RunObject Load(object one)
    {
        (string type, uint length, object?[] cells) = Read(one);
        return new RunObject(type, length, [.. cells.Select(c => c is RealReference to ? NumberOf(to.Object) : c)]) { Dimensions = DimensionsOf(one), Begin = BeginOf(one) };
    }

    public RunObject NewArray(ulong type, uint length) => Load(Array.CreateInstance((Type)_objects[type], (int)length));

    /// <summary>For an array with several dimensions, how many elements each has, and its first index.</summary>
    public static (uint Count, uint First)[] DimensionsOf(object one)
        => one is Array { Rank: > 1 } array ? [.. Enumerable.Range(0, array.Rank).Select(d => ((uint)array.GetLength(d), (uint)array.GetLowerBound(d)))] : [];

    public ulong StaticsOf(string type)
    {
        if (_statics.TryGetValue(type, out ulong known)) return known;
        string name = type.EndsWith(" (of a thread)", StringComparison.Ordinal) ? type[..^" (of a thread)".Length] : type;
        Type found = TypeNamed(name) ?? throw new NotSupportedException($"the static fields of {type}");
        try
        {
            RuntimeHelpers.RunClassConstructor(found.TypeHandle);
        }
        catch (TypeInitializationException)
        {
            throw new NotSupportedException($"{type}, whose static constructor does not come to its end");
        }
        ulong number = NumberOf(new Statics(found, name != type));
        _statics.Add(type, number);
        return number;
    }

    /// <summary>What to call an object that was there before, where a difference is told.</summary>
    public static string NameOf(ulong number, object one) => one is Statics of ? $"the static fields of {of.Type}{(of.IsOfThread ? " (of a thread)" : "")}" : $"object {number}";

    /// <summary>The object with the static fields of a type, or null when this run cannot have it.</summary>
    public ulong? NumberOfStatics(string type)
    {
        try
        {
            return StaticsOf(type);
        }
        catch (NotSupportedException)
        {
            return null;
        }
    }

    public ulong OnceSet(string type, ulong cell) => Load(StaticsOf(type))!.Cells[(int)cell] is ulong number ? number : throw new InvalidOperationException($"no object in the cell {cell} of the static fields of {type}");

    public ulong Literal(string assembly, string text) => NumberOf(string.Intern(text));

    private readonly Dictionary<string, ulong> _data = [];

    /// <summary>Tables in a file are no objects of .NET. Their numbers lie below those of new objects.</summary>
    public ulong DataOf(string name)
    {
        if (!_data.TryGetValue(name, out ulong number)) _data.Add(name, number = RunMemory.FirstNew / 2 + (ulong)_data.Count);
        return number;
    }

    public int BytesOf(string type) => TypeNamed(type) is { } one ? RuntimeHelpers.SizeOf(one.TypeHandle) : throw new NotSupportedException($"how many bytes {type} takes");

    public bool IsBelow(string type, string above)
    {
        // Reflection makes no type of a pointer to a method. Beside all else it is a pointer as any other.
        const string Pointer = "delegate*";
        bool isBesideOther = type.Contains(Pointer, StringComparison.Ordinal) != above.Contains(Pointer, StringComparison.Ordinal);
        if (Named(type) is not { } one || Named(above) is not { } other) throw new NotSupportedException($"whether {type} is {above}");
        // A model that asks this has the condition that there is no such object.
        if (other.IsInterface && !other.IsAssignableFrom(one) && one.IsAssignableTo(typeof(IDynamicInterfaceCastable))) throw new NotSupportedException("an object that says itself which interfaces it has");
        return other.IsAssignableFrom(one);

        Type? Named(string name) => TypeNamed(isBesideOther ? Regex.Replace(name, @"delegate\*(?: \w+)?<[^<>]*>", "void*") : name);
    }

    // ---- what only the system knows -------------------------------------------------------

    /// <summary>What to say to the first questions. Behind them each question has its usual answer.</summary>
    public IReadOnlyList<bool> Answers { get; init; } = [];

    /// <summary>What was said to the questions that .NET may have answered in the other way.</summary>
    public List<bool> Said { get; } = [];

    private readonly Dictionary<(string Question, ulong Time), bool> _said = [];

    public bool Says(string question, ulong time)
    {
        if (question.Contains("room on the stack", StringComparison.Ordinal)) return true;
        if (question == "whether the processor adds to a product before it is rounded") return System.Runtime.Intrinsics.X86.Fma.IsSupported || System.Runtime.Intrinsics.Arm.AdvSimd.IsSupported;
        if (question.StartsWith("whether nothing is there: ", StringComparison.Ordinal) && OfSystem(question, time) is { } of) return of == 0;
        if (_said.TryGetValue((question, time), out bool answer)) return answer;
        answer = Said.Count < Answers.Count && Answers[Said.Count];
        Said.Add(answer);
        _said.Add((question, time), answer);
        return answer;
    }

    public bool HasInstructions(string group)
    {
        if (group == "Vector") return System.Numerics.Vector.IsHardwareAccelerated;
        bool isOfVectors = group.StartsWith("Vector", StringComparison.Ordinal);
        Type type = typeof(object).Assembly.GetType($"System.Runtime.Intrinsics.{(isOfVectors ? group : "X86." + group.Replace('.', '+'))}") ?? throw new NotSupportedException($"instructions with the name {group}");
        return (bool)type.GetProperty(isOfVectors ? "IsHardwareAccelerated" : "IsSupported")!.GetValue(null)!;
    }

    /// <summary>Whether the model has asked for a number that only the system knows, such as the time.</summary>
    public bool HasGivenNumbers { get; private set; }

    /// <summary>
    /// Another number for each seed, so that nobody compares what depends on it. The seeds below 0 give the numbers at the limits, and the time that it is, which can lead another way. The seed 0 gives the time as well: a method that throws at each time that there will ever be does that in one run of its model, too.
    /// </summary>
    public ulong Answer(string question, ulong time)
    {
        if (OfSystem(question, time) is { } of) return (ulong)of;
        HasGivenNumbers = true;
        if (_answers.TryGetValue((question, time), out ulong answer)) return answer;
        // Methods calculate with what lies between two of them, so that has to be another number for each seed, too.
        // Two of them have all numbers in opposite orders. Otherwise each could have the first one above the second one by chance, and the highest byte of the difference would be one that all agree on.
        ulong any = seed == 2 ? (ulong.MaxValue >> 8) - (Mix(Mix((time * 4) + 1) + 1) >> 8) : Mixed(time, 1) >> 8;
        // The bits of a real number: those of a large or a small one, above and below zero.
        if (question == "what .NET leaves to the processor") any = Mixed(time, 1);
        // An array of any length has no room in a run.
        if (question.StartsWith("how long ", StringComparison.Ordinal)) any %= 100;
        answer = seed switch { -1 => 0, -2 => 1, -3 when any >= 100 => ulong.MaxValue, <= 0 => (TimeOf(question) ?? any) - (ulong)seed, _ => any };
        _answers.Add((question, time), answer);
        return answer;
    }

    private readonly Dictionary<(string Question, ulong Time), ulong> _answers = [];

    private static ulong? TimeOf(string clock) => clock switch
    {
        "the time in milliseconds" => (ulong)Environment.TickCount64,
        "the time in ticks" => (ulong)(DateTime.UtcNow - DateTime.UnixEpoch).Ticks,
        "the time of the clock that never goes back" => (ulong)Stopwatch.GetTimestamp(),
        _ => null,
    };

    /// <summary>A number for a time and a seed, which says nothing about the one for another time or another seed.</summary>
    private ulong Mixed(ulong time, ulong kind) => Mix(Mix(time * 4 + kind) + (ulong)seed);

    private static ulong Mix(ulong bits)
    {
        bits *= 0x9E3779B97F4A7C15;
        bits = (bits ^ bits >> 30) * 0xBF58476D1CE4E5B9;
        bits = (bits ^ bits >> 27) * 0x94D049BB133111EB;
        return bits ^ bits >> 31;
    }

    /// <summary>
    /// The address that an array of numbers has now. Who looks at what is done with it gives an array that stays where it is. Of other objects, and of the variables of a method, nobody knows it: in one run all of them are low, in another one
    /// high and in the opposite order, and their lowest bits are others, so that whatever hangs on it is not the same in both. In the first of these the parts of one object lie as far apart as they do in .NET: one can begin where another one ends.
    /// </summary>
    public ulong AddressOf(ulong number, ulong cell)
    {
        object? one = _objects.GetValueOrDefault(number);
        if (cell != 0 || one is not Array array || !LayoutOf(array.GetType().GetElementType()!).IsBytes)
        {
            ulong somewhere = Mix(number * 31 + cell) >> 32 & ~63UL;
            if (seed == 1 && one is not null && HasDistance(one, cell)) return (1UL << 55) + (Mix(number) >> 32 << 20) + (ulong)DistanceOf(number, cell, 0, typeof(void))!.Value;
            return seed switch { 1 => (1UL << 55) + somewhere, 2 => (1UL << 33) - somewhere + 24, _ => Mixed(number * 31 + cell, 3) >> 9 & ~63UL };
        }
        return (ulong)Marshal.UnsafeAddrOfPinnedArrayElement(array, 0);
    }

    private bool HasDistance(object one, ulong cell) => one is Array || (one is not (string or Statics or Delegate) && library.MemoryLayouts.OfObject(TypeOf(one.GetType())) is var layout && cell >= layout.Begin && cell - layout.Begin < (ulong)layout.Cells.Length);

    public ulong TypeOf(string type) => NumberOf(TypeNamed(type) ?? throw new NotSupportedException($"the type {type}"));

    public bool TypeSays(ulong type, string question, ulong other) => question switch
    {
        "ContainsGCPointers" => !CanBePinned((Type)_objects[type]),
        "HasSameNumbersAs" => CanBeTakenOutAs((Type)_objects[type], (Type)_objects[other]),
        "CannotBeElement" => CannotBeElement((Type)_objects[type]),
        "CanBeCastInto" => CanBeCopiedInto((Type)_objects[type], (Type)_objects[other]),
        _ when question.StartsWith("HasNo", StringComparison.Ordinal) => TypeText(type, question["HasNo".Length..]) is null,
        _ => (bool)(other == 0 ? typeof(Type).GetProperty(question)!.GetValue(_objects[type]) : typeof(Type).GetMethod(question, [typeof(Type)])!.Invoke(_objects[type], [_objects[other]]))!,
    };

    /// <summary>Whether a value of a type comes out of an object of another one. .NET has no method that says it, so this tries.</summary>
    private static bool CanBeTakenOutAs(Type type, Type of)
        => of.IsValueType && (bool)typeof(RealMemory).GetMethod(nameof(Unboxes), BindingFlags.NonPublic | BindingFlags.Static)!.MakeGenericMethod(type).Invoke(null, [RealInputs.Unfinished(of)])!;

    private static bool Unboxes<T>(object value)
    {
        try
        {
            _ = (T)value;
            return true;
        }
        catch (InvalidCastException)
        {
            return false;
        }
    }

    /// <summary>Whether .NET copies from an array of one type to one of another at all. It says so also when there is nothing to copy.</summary>
    private static bool CanBeCopiedInto(Type from, Type to)
    {
        try
        {
            Array.Copy(Array.CreateInstance(from.GetElementType()!, 0), Array.CreateInstance(to.GetElementType()!, 0), 0);
            return true;
        }
        catch (ArrayTypeMismatchException)
        {
            return false;
        }
    }

    /// <summary>.NET says it only when somebody tries.</summary>
    private static bool CanBePinned(Type type)
    {
        object one = type == typeof(string) ? "" : type.IsArray ? Array.CreateInstance(type.GetElementType()!, new int[type.GetArrayRank()]) : RealInputs.Unfinished(type);
        try
        {
            GCHandle.Alloc(one, GCHandleType.Pinned).Free();
            return true;
        }
        catch (ArgumentException)
        {
            return false;
        }
    }

    private static bool CannotBeElement(Type type)
    {
        try
        {
            return Array.CreateInstance(type, 0) is null;
        }
        catch (NotSupportedException)
        {
            return true;
        }
    }

    public string CodeFor(string type, string method)
    {
        if (library.TypeNamed(type) is not { } of || library.MethodNamed(method) is not { } called) throw new NotSupportedException($"the method that {type} has for {method}");
        bool isOfInterface = CodeTypes.IsInterface(called.Assembly, called.DeclaringType);
        // What an array has for the interfaces of collections, .NET keeps in a class of its own.
        if (of.Kind == CilTypeKind.Array && isOfInterface) throw new NotSupportedException($"the method that {type} has for {method}");
        (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(of.Kind == CilTypeKind.Array ? TypeOf(typeof(Array)) : of, called.Assembly);
        CilMethod? runs = CodeTypes.IsStruct(of) ? CilMethod.InsteadOf(called, of) : isOfInterface ? CilMethod.InsteadOf(assembly, handle, of.Arguments, called) : VirtualMethods.On(assembly, handle, of.Arguments, called);
        return runs is not null && library.NameOf(runs) is { } name ? name : throw new NotSupportedException($"the method that {type} has for {method}");
    }

    public ulong TypeGives(ulong type, string question)
        => question == "GetTypeCode" ? (ulong)Type.GetTypeCode((Type)_objects[type]) : NumberOf(typeof(Type).GetProperty(question) is { } property ? property.GetValue(_objects[type]) : typeof(Type).GetMethod(question, [])!.Invoke(_objects[type], null));

    public int IdentityHash(ulong number)
        => number == 0 ? 0 : _objects.TryGetValue(number, out object? one) && one is not Statics ? RuntimeHelpers.GetHashCode(one) : throw new NotSupportedException("the hash code of an object that the model has made");

    public int HashOfDelegate(ulong number) => _objects.TryGetValue(number, out object? one) && one is Delegate calls ? calls.GetHashCode() : throw new NotSupportedException("the hash code of a delegate that the model has made");

    /// <remarks>One run finds only zeros there and another one only ones. So a single bit that hangs on it is not the same in all of them by chance.</remarks>
    public byte Leftover(ulong question)
    {
        // The numbers of these questions count the changes since the call.
        ulong time = question >> 20;
        if (InSystem(time) is { } call && time - call.Memory.Asked < (ulong)call.Written!.Count) return call.Written[(int)(time - call.Memory.Asked)][(int)(question & 0xfffff)];
        return seed switch { 1 => 0, 2 => 0xff, _ => (byte)Mixed(question, 2) };
    }

    public ulong LeftObject(ulong question)
    {
        ulong time = question >> 20;
        if (InSystem(time) is { } call && call.Addresses.TryGetValue(((int)(time - call.Memory.Asked), (int)(question & 0xfffff)), out nint address)) return NumberOfAddress(address);
        return Leftover(question) % 2 == 0 ? 0UL : RunMemory.NoObject;
    }

    private readonly Dictionary<ulong, (object? Target, object? Dependent)> _handles = [];

    /// <summary>Notes what a handle has when it is seen for the first time, and that is before the method runs.</summary>
    private void Note(DependentHandle handle)
    {
        if (handle.IsAllocated) _handles.TryAdd((ulong)Unsafe.As<DependentHandle, nint>(ref handle), handle.TargetAndDependent);
    }

    public (ulong Target, ulong Dependent)? HandleOf(ulong number) => _handles.TryGetValue(number, out (object? Target, object? Dependent) known) ? (NumberOf(known.Target), NumberOf(known.Dependent)) : null;

    // ---- types ----------------------------------------------------------------------------

    private static readonly ConditionalWeakTable<Assembly, Dictionary<string, Type>> s_named = [];

    /// <summary>A type by the name that a model has for it.</summary>
    private Type? TypeNamed(string name) => TypeNamed(loaded, name, n => library.TypeNamed(n) is { } known ? TypeOf(known) : null);

    /// <summary>The type of .NET for one that the code has. Null when its assembly is not loaded. An assembly can be loaded more than once, and then it is the one that runs here.</summary>
    private Type? TypeOf(CilType type)
    {
        switch (type.Kind)
        {
            case CilTypeKind.Array: return TypeOf(type.Element!)?.MakeArrayType();
            case CilTypeKind.Generic:
                Type?[] arguments = [.. type.Arguments.Select(TypeOf)];
                return arguments.Contains(null) ? null : TypeOf(type.Element!)?.MakeGenericType(arguments!);
            case CilTypeKind.Named:
                (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
                if (assembly.IsMissing) return TypeNamed(loaded, assembly.NameOf(handle));
                return NearestTo(loaded).FirstOrDefault(a => !a.IsDynamic && a.ManifestModule.ModuleVersionId == assembly.ModuleId)?.ManifestModule.ResolveType(MetadataTokens.GetToken(handle));
            default: return TypeNamed(typeof(object).Assembly, type.Text);
        }
    }

    /// <summary>All assemblies that are loaded. A library can be there more than once, and the one that belongs to the assembly comes first.</summary>
    private static IEnumerable<Assembly> NearestTo(Assembly loaded) => [loaded, .. AssemblyLoadContext.GetLoadContext(loaded)?.Assemblies ?? [], .. AppDomain.CurrentDomain.GetAssemblies()];

    /// <summary>What a type of .NET is called in a memory.</summary>
    private string NameOf(Type type) => type.IsPointer ? NameOf(type.GetElementType()!) + "*" : type.IsSZArray ? NameOf(type.GetElementType()!) + "[]" : library.NameOf(TypeOf(type)) ?? throw new NotSupportedException($"a name for {type}");

    /// <summary>The types that C# has a word for.</summary>
    private static Type? OfCSharp(string name) => name switch
    {
        "string" => typeof(string), "object" => typeof(object), "bool" => typeof(bool), "char" => typeof(char), "byte" => typeof(byte), "sbyte" => typeof(sbyte), "short" => typeof(short), "ushort" => typeof(ushort),
        "void" => typeof(void), "int" => typeof(int), "uint" => typeof(uint), "long" => typeof(long), "ulong" => typeof(ulong), "float" => typeof(float), "double" => typeof(double), "nint" => typeof(nint), "nuint" => typeof(nuint),
        _ => null,
    };

    /// <summary>The same, for an assembly in whose code the name stands.</summary>
    /// <param name="loaded">The assembly.</param>
    /// <param name="name">The name.</param>
    /// <param name="known">The types that somebody has given a name. Two assemblies can have types that are written alike, and then one of them has another name.</param>
    public static Type? TypeNamed(Assembly loaded, string name, Func<string, Type?>? known = null)
    {
        if (known?.Invoke(name) is { } there) return there;
        // An assembly can have a type with the name `int`, and the word of C# is meant here.
        if (OfCSharp(name) is { } word) return word;
        if (name.EndsWith("[]", StringComparison.Ordinal)) return TypeNamed(loaded, name[..^2], known)?.MakeArrayType();
        if (name.EndsWith(",]", StringComparison.Ordinal) && name.LastIndexOf('[') is var begin) return TypeNamed(loaded, name[..begin], known)?.MakeArrayType(name.Length - begin - 1);
        if (name.EndsWith('*')) return TypeNamed(loaded, name[..^1], known)?.MakePointerType();
        if (name.EndsWith('>') && Opening(name) is > 0 and var at)
        {
            var parts = new List<Type?>();
            int depth = 0, from = at + 1;
            for (int i = at + 1; i < name.Length; i++)
            {
                if (name[i] == '<') depth++;
                if (depth == 0 && name[i] is ',' or '>')
                {
                    parts.Add(TypeNamed(loaded, name[from..i].Trim(), known));
                    from = i + 1;
                }
                else if (name[i] == '>') depth--;
            }
            return parts.Contains(null) ? null : (TypeNamed(loaded, $"{name[..at]}`{parts.Count}") ?? TypeNamed(loaded, name[..at]))?.MakeGenericType([.. parts!]);
        }
        foreach (Assembly assembly in NearestTo(loaded).Prepend(typeof(object).Assembly).Prepend(loaded))
        {
            Dictionary<string, Type> named = s_named.GetValue(assembly, static a => TypesOf(a).DistinctBy(static t => t.FullName!.Replace('+', '.')).ToDictionary(static t => t.FullName!.Replace('+', '.')));
            if (named.TryGetValue(name, out Type? found)) return found;
        }
        return null;

        static IEnumerable<Type> TypesOf(Assembly assembly)
        {
            try
            {
                return assembly.GetTypes();
            }
            catch (ReflectionTypeLoadException problem)
            {
                return problem.Types.OfType<Type>();
            }
        }
    }

    /// <summary>Where the last type arguments of a name begin. What the compiler makes for a lambda has such marks in its own name.</summary>
    private static int Opening(string name)
    {
        int depth = 0, at = name.Length - 1;
        for (; at > 0; at--)
        {
            if (name[at] == '>') depth++;
            if (name[at] == '<' && --depth == 0) break;
        }
        return at;
    }

    private readonly Dictionary<Type, CilType> _types = [];

    /// <summary>A type of .NET as the code has it.</summary>
    public CilType TypeOf(Type type)
    {
        if (_types.TryGetValue(type, out CilType? known)) return known;
        CodeAssembly core = library.Load("System.Private.CoreLib");
        CilType found;
        if (type.IsSZArray) found = core.Types.GetSZArrayType(TypeOf(type.GetElementType()!));
        else if (type.IsArray && type.GetArrayRank() > 1) found = core.Types.GetArrayType(TypeOf(type.GetElementType()!), new ArrayShape(type.GetArrayRank(), [], []));
        else if (type == typeof(object)) found = core.Types.GetPrimitiveType(PrimitiveTypeCode.Object);
        else if (type == typeof(string)) found = core.Types.GetPrimitiveType(PrimitiveTypeCode.String);
        else if (type == typeof(void)) found = core.Types.GetPrimitiveType(PrimitiveTypeCode.Void);
        else if (type.IsPointer) found = core.Types.GetPointerType(TypeOf(type.GetElementType()!));
        else if (type.IsPrimitive) found = core.Types.GetPrimitiveType(Enum.Parse<PrimitiveTypeCode>(type.Name));
        else if (type.IsGenericType) found = core.Types.GetGenericInstantiation(Definition(type.GetGenericTypeDefinition()), [.. type.GetGenericArguments().Select(TypeOf)]);
        else if (type.IsArray || type.IsByRef || type.IsGenericParameter || type.IsFunctionPointer) throw new NotSupportedException($"the type {type}");
        else found = CodeTypes.AsInSignature(Definition(type));
        _types.Add(type, found);
        return found;

        CilType Definition(Type of)
        {
            CodeAssembly assembly = library.Load(of.Assembly.GetName().Name!);
            if (assembly.IsMissing) return assembly.Types.GetTypeFromDefinition(assembly.Metadata, DefinitionIn(assembly, of), of.IsValueType ? (byte)0x11 : (byte)0x12);
            if (assembly.ModuleId != of.Module.ModuleVersionId) throw new NotSupportedException($"another build of {assembly.Name}");
            return assembly.Types.GetTypeFromDefinition(assembly.Metadata, (TypeDefinitionHandle)MetadataTokens.EntityHandle(of.MetadataToken), of.IsValueType ? (byte)0x11 : (byte)0x12);
        }
    }

    private readonly Dictionary<(Type, bool), Dictionary<(CodeAssembly, FieldDefinitionHandle), FieldInfo>> _fields = [];

    /// <summary>The fields of an object or a struct, or the static ones of a type.</summary>
    private Dictionary<(CodeAssembly, FieldDefinitionHandle), FieldInfo> FieldsOf(Type type, bool isStatic)
    {
        if (_fields.TryGetValue((type, isStatic), out Dictionary<(CodeAssembly, FieldDefinitionHandle), FieldInfo>? known)) return known;
        known = [];
        for (Type? one = type; one is not null; one = isStatic ? null : one.BaseType)
        {
            CodeAssembly assembly = library.Load(one.Assembly.GetName().Name!);
            if (assembly.IsMissing)
            {
                foreach ((FieldDefinitionHandle handle, FieldInfo named) in NamedFields(assembly, one, isStatic))
                {
                    known.Add((assembly, handle), named);
                    if (!isStatic) s_makers.TryAdd(named, type);
                }
                continue;
            }
            foreach (FieldInfo field in one.GetFields((isStatic ? BindingFlags.Static : BindingFlags.Instance) | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly))
            {
                known.Add((assembly, (FieldDefinitionHandle)MetadataTokens.EntityHandle(field.MetadataToken)), field);
                if (!isStatic) s_makers.TryAdd(field, type);
            }
        }
        _fields.Add((type, isStatic), known);
        return known;
    }

    // ---- what stands in an object ---------------------------------------------------------

    private sealed class Raw
    {
        public byte First;
    }

    /// <summary>Is given a place in memory.</summary>
    private delegate void Visitor(ref byte place);

    private delegate nint Distance(object boxed);

    private static readonly ConcurrentDictionary<FieldInfo, nint> s_offsets = [];
    private static readonly ConcurrentDictionary<FieldInfo, Action<Visitor>> s_statics = [];

    /// <summary>For each field a class of which there can be an object, since the one that has it may be abstract.</summary>
    private static readonly ConcurrentDictionary<FieldInfo, Type> s_makers = [];

    /// <summary>How many bytes a field stands behind the first one of an object or a struct. .NET itself says it.</summary>
    private static nint OffsetOf(FieldInfo field)
    {
        if (s_offsets.TryGetValue(field, out nint known)) return known;
        var made = new DynamicMethod("offset", typeof(nint), [typeof(object)], typeof(RealMemory).Module, skipVisibility: true);
        ILGenerator code = made.GetILGenerator();
        // A struct is asked for in an array, since a value with a question mark is another thing as an object.
        Type of = field.DeclaringType!;
        if (of.IsValueType)
        {
            Element();
            Element();
        }
        else
        {
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldflda, typeof(Raw).GetField(nameof(Raw.First))!);
            code.Emit(OpCodes.Ldarg_0);
        }
        code.Emit(OpCodes.Ldflda, field);
        code.Emit(OpCodes.Call, typeof(Unsafe).GetMethod(nameof(Unsafe.ByteOffset))!.MakeGenericMethod(typeof(byte)));
        code.Emit(OpCodes.Ret);
        object one = of.IsValueType ? Array.CreateInstance(of, 1) : RealInputs.Unfinished(s_makers[field]);
        nint offset = made.CreateDelegate<Distance>()(one);
        return s_offsets[field] = offset;

        void Element()
        {
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Castclass, of.MakeArrayType());
            code.Emit(OpCodes.Ldc_I4_0);
            code.Emit(OpCodes.Ldelema, of);
        }
    }

    private static void Visit(FieldInfo field, Visitor visitor)
    {
        if (!s_statics.TryGetValue(field, out Action<Visitor>? visit))
        {
            var made = new DynamicMethod("place", null, [typeof(Visitor)], typeof(RealMemory).Module, skipVisibility: true);
            ILGenerator code = made.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldsflda, field);
            code.Emit(OpCodes.Callvirt, typeof(Visitor).GetMethod("Invoke")!);
            code.Emit(OpCodes.Ret);
            s_statics[field] = visit = made.CreateDelegate<Action<Visitor>>();
        }
        visit(visitor);
    }

    /// <summary>The type of an object, how long it is, and what stands in its cells now.</summary>
    public (string Type, uint Length, object?[] Cells) Read(object one)
    {
        switch (one)
        {
            case Statics of:
            {
                MemoryLayout layout = library.MemoryLayouts.OfStatics(TypeOf(of.Type));
                var cells = new object?[layout.Cells.Length];
                foreach (((CodeAssembly, FieldDefinitionHandle) handle, MemoryField field) in layout.Fields)
                {
                    FieldInfo own = FieldsOf(of.Type, isStatic: true)[handle];
                    // Each thread has some of them for itself, and those stand in another object.
                    if (own.IsDefined(typeof(ThreadStaticAttribute)) != of.IsOfThread) continue;
                    // A model leaves out how .NET searches for its own texts, and so what that search notes here for itself.
                    if (of.Type.FullName == "System.SR" && !own.IsInitOnly) continue;
                    Visit(own, (ref byte place) => Fill(cells, field.Cell, field.Layout, ref place, own.FieldType));
                }
                return ("static fields", 0, cells);
            }
            case Delegate called:
            {
                if (!called.HasSingleTarget)
                {
                    Delegate[] calls = called.GetInvocationList();
                    return (NameOf(called.GetType()), (uint)calls.Length, [new RealReference(called.Target), new RunCode(""), .. calls.Select(static c => (object?)new RealReference(c))]);
                }
                // One that was made while the program runs is none that a model knows, and neither is one that has to be given its object. For a static method the object is the first argument.
                bool isKnown = called.Method.DeclaringType is not null && (called.Method.IsStatic || called.Target is not null);
                return (NameOf(called.GetType()), 0, isKnown ? [new RealReference(called.Target), new RunCode(NameOf(called.Method))] : [null, null]);
            }
            case string text:
            {
                var bytes = new byte[2 * (text.Length + 1)];
                MemoryMarshal.AsBytes(text.AsSpan()).CopyTo(bytes);
                return ("string", (uint)text.Length, [bytes]);
            }
            case Array array:
            {
                Type element = array.GetType().GetElementType()!;
                MemoryLayout layout = library.MemoryLayouts.Of(TypeOf(element));
                string name = NameOf(array.GetType());
                ref byte first = ref MemoryMarshal.GetArrayDataReference(array);
                if (layout.IsBytes) return (name, (uint)array.Length, [MemoryMarshal.CreateSpan(ref first, array.Length * SizeOf(element, layout)).ToArray()]);
                var cells = new object?[array.Length * layout.Cells.Length];
                for (int i = 0; i < array.Length; i++) Fill(cells, i * layout.Cells.Length, layout, ref Unsafe.Add(ref first, i * RuntimeHelpers.SizeOf(element.TypeHandle)), element);
                return (name, (uint)array.Length, cells);
            }
            default:
            {
                Type type = one.GetType();
                CilType of = TypeOf(type);
                ref byte first = ref Unsafe.As<Raw>(one).First;
                if (type.IsValueType)
                {
                    MemoryLayout layout = library.MemoryLayouts.Of(of);
                    var cells = new object?[layout.Cells.Length];
                    Fill(cells, 0, layout, ref first, type);
                    return (NameOf(type), 0, cells);
                }
                MemoryLayout own = library.MemoryLayouts.OfObject(of);
                var all = new object?[own.Cells.Length];
                FillFields(all, 0, own, ref first, type);
                return (NameOf(type), 0, all);
            }
        }
    }

    /// <summary>What a method is called in a model.</summary>
    private string NameOf(MethodInfo method)
    {
        CodeAssembly assembly = library.Load(method.DeclaringType!.Assembly.GetName().Name!);
        return library.NameOf(new CilMethod(assembly, (MethodDefinitionHandle)MetadataTokens.EntityHandle(method.MetadataToken), new CilContext([.. method.DeclaringType.GetGenericArguments().Select(TypeOf)], [.. method.GetGenericArguments().Select(TypeOf)])))
            ?? throw new NotSupportedException($"a name for {method}");
    }

    private static int SizeOf(Type type, MemoryLayout layout)
        => RuntimeHelpers.SizeOf(type.TypeHandle) == layout.Size ? layout.Size : throw new InvalidOperationException($"{type} has {RuntimeHelpers.SizeOf(type.TypeHandle)} bytes, and its layout {layout.Size}.");

    private void FillFields(object?[] cells, int first, MemoryLayout layout, ref byte place, Type type)
    {
        Dictionary<(CodeAssembly, FieldDefinitionHandle), FieldInfo> fields = FieldsOf(type, isStatic: false);
        foreach (((CodeAssembly, FieldDefinitionHandle) handle, MemoryField field) in layout.Fields)
        {
            int each = field.Layout.Cells.Length, size = RuntimeHelpers.SizeOf(fields[handle].FieldType.TypeHandle);
            // The only field of a buffer is there many times.
            int times = type.IsDefined(typeof(InlineArrayAttribute)) ? layout.Cells.Length / each : 1;
            // Fields over each other have one cell together.
            if (field.Offset != 0 || layout.Cells[field.Cell] != field.Layout.Cells[0])
            {
                cells[first + field.Cell] = MemoryMarshal.CreateSpan(ref Unsafe.Add(ref place, OffsetOf(fields[handle]) - field.Offset), layout.Cells[field.Cell]).ToArray();
                continue;
            }
            for (int i = 0; i < times; i++) Fill(cells, first + field.Cell + (i * each), field.Layout, ref Unsafe.Add(ref place, OffsetOf(fields[handle]) + (i * size)), fields[handle].FieldType);
        }
    }

    /// <summary>Writes a value into the cells that it has.</summary>
    private void Fill(object?[] cells, int first, MemoryLayout layout, ref byte place, Type type)
    {
        if (layout.IsObject) cells[first] = new RealReference(Unsafe.As<byte, object?>(ref place));
        else if (layout.IsUnknown) cells[first] = NumberOfMissing(ref place, type);
        else if (layout.IsBytes)
        {
            cells[first] = MemoryMarshal.CreateSpan(ref place, SizeOf(type, layout)).ToArray();
            if (type == typeof(DependentHandle)) Note(Unsafe.As<byte, DependentHandle>(ref place));
        }
        else if (layout.IsPlace) cells[first] = PlaceOf(Unsafe.As<byte, nint>(ref place), type);
        else FillFields(cells, first, layout, ref place, type);
    }

    /// <summary>How many bytes a place of a model stands behind the first one of its object. Null for one of static fields.</summary>
    /// <param name="number">The object.</param>
    /// <param name="cell">The cell of the model.</param>
    /// <param name="offset">So many bytes behind the beginning of the cell.</param>
    /// <param name="to">What the place leads to. A model knows a struct by its first cell, but .NET can have the field of this cell further behind, since it puts the objects of a struct first.</param>
    public nint? DistanceOf(ulong number, ulong cell, ulong offset, Type to)
    {
        object one = _objects[number];
        if (one is Statics) return null;
        Type type = one.GetType();
        if (one is not Array array) return one is string ? (nint)offset + TextStart : Within(library.MemoryLayouts.OfObject(TypeOf(type)), type, (int)(cell - BeginOf(one)), to) + (nint)offset;
        Type element = type.GetElementType()!;
        MemoryLayout layout = LayoutOf(element);
        nint start = Unsafe.ByteOffset(ref Unsafe.As<Raw>(array).First, ref MemoryMarshal.GetArrayDataReference(array));
        if (layout.IsBytes) return start + (nint)offset;
        (ulong number, ulong rest) at = (cell / (ulong)layout.Cells.Length, cell % (ulong)layout.Cells.Length);
        return start + ((nint)at.number * RuntimeHelpers.SizeOf(element.TypeHandle)) + (at.rest == 0 && element == to ? 0 : Within(layout, element, (int)at.rest, to)) + (nint)offset;
    }

    /// <summary>The first character of a text stands behind its length.</summary>
    private const int TextStart = 4;

    private nint Within(MemoryLayout layout, Type type, int cell, Type to)
    {
        if (layout.Fields.Count == 0) return 0;
        // All elements of an [InlineArray] are one field.
        int each = layout.Times is { } times ? layout.Cells.Length / times : 0, before = each > 0 ? cell / each : 0;
        cell -= before * each;
        (KeyValuePair<(CodeAssembly, FieldDefinitionHandle), MemoryField> found, FieldInfo field) = layout.Fields.Where(f => f.Value.Cell <= cell && cell < f.Value.Cell + f.Value.Layout.Cells.Length).Select(f => (f, FieldsOf(type, isStatic: false)[f.Key])).First();
        bool isThere = found.Value.Layout.Cells.Length == 1 || (cell == found.Value.Cell && field.FieldType == to);
        return OffsetOf(field) - found.Value.Offset + (before == 0 ? 0 : before * RuntimeHelpers.SizeOf(field.FieldType.TypeHandle)) + (isThere ? 0 : Within(found.Value.Layout, field.FieldType, cell - found.Value.Cell, to));
    }

    /// <summary>The same for a place of .NET.</summary>
    public static nint DistanceTo(object one, ref byte place) => Unsafe.ByteOffset(ref Unsafe.As<Raw>(one).First, ref place);

    /// <summary>The place so many bytes behind the beginning of an object.</summary>
    public static ref byte At(object one, nint distance) => ref Unsafe.AddByteOffset(ref Unsafe.As<Raw>(one).First, distance);

    /// <summary>The cells of a value.</summary>
    public object?[] CellsOf(object? value, Type type)
    {
        // An array has a value with a question mark as it is, and an object has it not.
        Array one = Array.CreateInstance(type, 1);
        one.SetValue(value, 0);
        return Read(one).Cells;
    }

    /// <summary>The parts of a value as a model has them, with an object as a <see cref="RealReference"/>.</summary>
    public object[] PartsOf(object? value, Type type)
    {
        object?[] cells = CellsOf(value, type);
        return [.. LayoutOf(type).Leaves.Select(leaf => cells[leaf.Cell] is byte[] bytes ? PartOf(bytes, leaf) : cells[leaf.Cell]!)];
    }

    private static object PartOf(byte[] bytes, MemoryLeaf leaf)
    {
        UInt128 number = 0;
        for (int i = leaf.Bytes - 1; i >= 0; i--) number = number << 8 | bytes[leaf.Offset + i];
        if (leaf.Kind != LeafKind.Real) return number;
        return leaf.Width == 32 ? (object)BitConverter.UInt32BitsToSingle((uint)number) : BitConverter.UInt64BitsToDouble((ulong)number);
    }

    public MemoryLayout LayoutOf(Type type) => library.MemoryLayouts.Of(TypeOf(type));
}
