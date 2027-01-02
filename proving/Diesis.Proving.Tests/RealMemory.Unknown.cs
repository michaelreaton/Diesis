// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Proving.Tests;

/// <summary>Runs the calls that no model knows, in the middle of the run of a model: the objects of .NET are made to what the model says they are, the call runs, and the model goes on with what it has left behind.</summary>
internal sealed partial class RealMemory
{
    /// <summary>Which methods may run. Without it none does, and a run ends at a call that nobody knows.</summary>
    public Func<MethodBase, bool>? MayRun { get; init; }

    /// <summary>Who decides each of these calls, when a run is to show that it is so.</summary>
    public IReadOnlyDictionary<MemoryCallStep, Decider>? Deciders { get; init; }

    /// <summary>The objects that the method is given where its parameter is of a class that is sealed. Whoever calls it has written the code of none of them, except when it is a delegate.</summary>
    public HashSet<ulong> GivenAsSealed { get; } = [];

    /// <summary>What has run.</summary>
    public List<string> Ran { get; } = [];

    /// <summary>Whether something was given away of which the model does not say what stands in it.</summary>
    public bool HasGivenUnknown { get; private set; }

    /// <summary>Variables of a method to which a call has a reference. They are an array while it runs.</summary>
    /// <param name="Object">The object with the variables.</param>
    /// <param name="Array">The array.</param>
    /// <param name="Type">The type of its elements.</param>
    /// <param name="Layout">How one of them stands in cells.</param>
    private sealed record Shown(ulong Object, Array Array, Type Type, MemoryLayout Layout)
    {
        /// <summary>Where the elements stand in the object: those that the call is given, and as many of those behind them as code can reach from there.</summary>
        public List<(int Cell, int Offset)> Elements { get; init; } = [];

        /// <summary>How many of them the call is given.</summary>
        public int Given { get; set; }

        /// <summary>Whether an element stands partly where one of another type does.</summary>
        public bool Meets((int Cell, int Offset) own, (int Cell, int Offset) other, MemoryLayout layout)
            => own.Cell < other.Cell + CellsOf(layout) && other.Cell < own.Cell + CellsOf(Layout) && (!Layout.IsBytes || !layout.IsBytes || (own.Offset < other.Offset + layout.Size && other.Offset < own.Offset + Layout.Size));
    }

    private static int CellsOf(MemoryLayout layout) => layout.IsBytes ? 1 : layout.Cells.Length;

    public RunEnd Unknown(MemoryCallStep call, RunMemory memory, object[] given, IReadOnlyList<ulong>? written)
    {
        string name = call.Unknown!;
        if (name.StartsWith("what ", StringComparison.Ordinal)) throw new NotSupportedException($"Nobody knows {name}.");
        if (WhatIsWrongWith(call, given) is { } wrong) throw new InvalidOperationException($"{wrong}: {name}");
        if (MayRun is null) throw new NotSupportedException($"Nobody knows what {name} does.");
        // A model for any class gives the names of the types that it does not know itself.
        string[] types = [.. given.TakeWhile(static g => g is string).Cast<string>()];
        // A method of a struct whose file is not there.
        Type? on = name.StartsWith("virtual ", StringComparison.Ordinal) && types.Length == AnyClass.ParametersOf(call.Method).Count + 1 ? Named(types[0]) : null;
        MethodBase method = on is not null ? MethodOf(call.Method, types[1..]) : name.StartsWith("static virtual ", StringComparison.Ordinal) ? StaticMethodOf(Named(types[0]), (MethodInfo)MethodOf(call.Method, types[1..])) : MethodOf(call.Method, types);
        if (!MayRun(method)) throw new NotSupportedException($"{name} is not run");
        Ran.Add(name);
        return Do(new RealCall(method, name.StartsWith("new ", StringComparison.Ordinal), name.StartsWith("virtual ", StringComparison.Ordinal) && !method.IsStatic, on), memory, given[types.Length..], written);
    }

    /// <summary>Why it cannot be true what is said of who decides a call, when the run has come to it. Null when it can.</summary>
    private string? WhatIsWrongWith(MemoryCallStep call, object[] given)
    {
        if (Deciders is null) return null;
        Decider who = Deciders.GetValueOrDefault(call);
        if (who == Decider.Nobody) return "a run comes to a call to which no way leads";
        // An object that the method has made itself has such a number, and one that another method has made has none.
        if (who != Decider.Caller || !call.Unknown!.StartsWith("virtual ", StringComparison.Ordinal) || given.SkipWhile(static g => g is string).FirstOrDefault() is not UInt128 on) return null;
        if (on >= RunMemory.FirstNew) return "the caller decides a call on an object that the method has made";
        return GivenAsSealed.Contains((ulong)on) ? "the caller decides a call on an object of a class from which nobody can derive another one" : null;
    }

    /// <summary>What a type has for a static method of an interface.</summary>
    private static MethodInfo StaticMethodOf(Type type, MethodInfo asked)
    {
        if (asked.IsGenericMethod || type.IsInterface) throw new NotSupportedException($"what {type} has for {asked}");
        InterfaceMapping all = type.GetInterfaceMap(asked.DeclaringType!);
        return Array.IndexOf(all.InterfaceMethods, asked) is >= 0 and int at && all.TargetMethods[at] is { } found ? found : throw new NotSupportedException($"what {type} has for {asked}");
    }

    /// <summary>Runs a method in the middle of the run of a model.</summary>
    /// <param name="call">The method.</param>
    /// <param name="memory">What the model says of all objects at this time.</param>
    /// <param name="given">What the method is given, in the parts that a model has.</param>
    /// <param name="written">The texts that it may write to. Null for any.</param>
    public RunEnd Do(RealCall call, RunMemory memory, object[] given, IReadOnlyList<ulong>? written = null)
    {
        if (call.Returns.IsByRef || RealCall.IsSpan(call.Returns)) throw new NotSupportedException("a place that a call gives of which nobody knows what it does");
        if (call.Given.Append(call.Returns).FirstOrDefault(static t => t.IsPointer) is { } pointer) throw new NotSupportedException($"a value of the type {pointer}");
        ulong[] known = [.. memory.Known];
        // Of another object the model may have the number alone, and ask only behind the call what stood in it before.
        LookAt(memory, [.. _objects.Keys], MostLookedAt);
        foreach (ulong number in known) if (memory.Find(number)!.Type is not ("variables" or "a table in a file")) Make(number, memory);
        foreach (ulong number in known) if (_objects.TryGetValue(number, out object? one)) Write(one, memory.Find(number)!, isNew: number >= RunMemory.FirstNew);
        var shown = new List<Shown>();
        var values = new object?[call.Given.Length];
        int at = 0;
        for (int i = 0; i < values.Length; i++)
        {
            Type type = call.Given[i];
            int count = type.IsByRef ? 3 : RealCall.IsSpan(type) ? 4 : LayoutOf(type).Leaves.Length;
            object[] parts = given[at..(at + count)];
            at += count;
            values[i] = type.IsByRef ? PlaceAt(parts, type.GetElementType()!, 1, memory, shown)
                : RealCall.IsSpan(type) ? (uint)(UInt128)parts[3] == 0 ? new RealSpan(null, 0, 0) : PlaceAt(parts, type.GetGenericArguments()[0], (int)(uint)(UInt128)parts[3], memory, shown)
                : ValueOf(type, parts);
        }
        if (at != given.Length) throw new InvalidOperationException($"{given.Length} parts are given, and {at} are wanted.");
        (object? result, Exception? thrown) = call.Run(values);
        if (thrown is OutOfMemoryException or InsufficientExecutionStackException) throw new NotSupportedException(thrown.GetType().Name);
        var contents = new Dictionary<ulong, RunObject>();
        foreach (ulong number in memory.Known.ToArray())
        {
            RunObject before = memory.Find(number)!;
            if (!_objects.ContainsKey(number)) continue;
            RunObject after = Load(number)!;
            if (before.Type is "string" && written is not null && !written.Contains(number) && !((byte[])before.Cells[0]!).AsSpan().SequenceEqual((byte[])after.Cells[0]!)) throw new InvalidOperationException($"{call} has changed a text.");
            contents.Add(number, before.Type == RunMemory.TextBeingMade ? new RunObject(before.Type, after.Length, after.Cells) : after);
        }
        foreach (Shown one in shown)
        {
            RunObject holder = contents.TryGetValue(one.Object, out RunObject? changed) ? changed : new RunObject("variables", 0, [.. memory.Find(one.Object)!.Cells.Select(static c => c is byte[] bytes ? bytes.Clone() : c)]);
            contents[one.Object] = holder;
            object?[] cells = [.. Read(one.Array).Cells.Select(c => c is RealReference to ? NumberOf(to.Object) : c)];
            for (int i = 0; i < one.Elements.Count; i++)
            {
                (int cell, int offset) = one.Elements[i];
                if (one.Layout.IsBytes && cells[0] is byte[] bytes && holder.Cells[cell] is byte[] there) bytes.AsSpan(i * one.Layout.Size, one.Layout.Size).CopyTo(there.AsSpan(offset));
                else if (one.Layout.IsBytes) holder.Cells[cell] = cells[0];
                else cells.AsSpan(i * one.Layout.Cells.Length, one.Layout.Cells.Length).CopyTo(holder.Cells.AsSpan(cell));
            }
        }
        RunMemory left = memory.AfterUnknown(contents);
        if (thrown is not null) return new RunEnd((UInt128)NumberOf(thrown), true, left);
        if (call.Returns == typeof(void)) return new RunEnd(null, false, left);
        object[] returned = [.. PartsOf(result, call.Returns).Select(p => p is RealReference to ? (UInt128)NumberOf(to.Object) : p)];
        return new RunEnd(returned.Length == 1 ? returned[0] : returned, false, left);
    }

    private const int MostLookedAt = 2000;

    /// <summary>Reads what stands in some objects, and in all that can be found from there, so that the memory has it also when the objects change.</summary>
    /// <param name="memory">The memory that is to have it.</param>
    /// <param name="roots">The numbers of the objects. A zero is none.</param>
    /// <param name="most">How many objects are read at most.</param>
    /// <returns>The objects that were found.</returns>
    public static IReadOnlyCollection<ulong> LookAt(RunMemory memory, IEnumerable<ulong> roots, int most)
    {
        var open = new Queue<ulong>(roots.Where(static n => n != 0).Distinct());
        var seen = new HashSet<ulong>(open);
        for (int i = 0; i < most && open.TryDequeue(out ulong next); i++)
        {
            RunObject? found;
            try
            {
                found = memory.Find(next);
            }
            catch (Exception problem) when (problem is NotSupportedException or NotModeledException)
            {
                // The model may not need it.
                continue;
            }
            foreach (ulong number in (found?.Cells ?? []).OfType<ulong>()) if (number != 0 && seen.Add(number)) open.Enqueue(number);
        }
        return seen;
    }

    private HashSet<int>? _ofRuntime;

    /// <summary>Whether the runtime itself writes a cell of an object: what an exception has of the stack is another thing at each run.</summary>
    public bool IsWrittenByRuntime(object one, int cell)
        => one is Exception && (_ofRuntime ??= [.. library.MemoryLayouts.OfObject(TypeOf(typeof(Exception))).Fields.Values.Where(static f => f.Name is "_stackTrace" or "_watsonBuckets" or "_stackTraceString" or "_remoteStackTraceString" or "_dynamicMethods"
            or "_ipForWatsonBuckets" or "_xptrs" or "_xcode").SelectMany(static f => Enumerable.Range(f.Cell, f.Layout.Cells.Length))]).Contains(cell);

    /// <summary>A method of .NET for one of the code.</summary>
    /// <param name="method">The method.</param>
    /// <param name="types">The names of what stands for the type parameters that any class can stand for.</param>
    public MethodBase MethodOf(CilMethod method, string[] types)
    {
        string[] parameters = [.. AnyClass.ParametersOf(method).Select(static p => p.Text)];
        if (parameters.Length != types.Length) throw new InvalidOperationException($"{method.Display} has {parameters.Length} type parameters, and {types.Length} names are given.");
        if (method.Assembly.IsMissing) return parameters.Length > 0 ? throw new NotSupportedException($"{method.Display} for any class") : MethodIn(TypeFor(MemoryCode.TypeOf(method), [], []), method);
        Assembly assembly = NearestTo(loaded).FirstOrDefault(a => !a.IsDynamic && a.ManifestModule.ModuleVersionId == method.Assembly.ModuleId) ?? Assembly.Load(method.Assembly.Name);
        if (assembly.ManifestModule.ModuleVersionId != method.Assembly.ModuleId) throw new NotSupportedException($"another build of {method.Assembly.Name}");
        MethodBase found = assembly.ManifestModule.ResolveMethod(MetadataTokens.GetToken(method.Handle))!;
        if (method.Context.OfType.Count > 0) found = MethodBase.GetMethodFromHandle(found.MethodHandle, TypeFor(MemoryCode.TypeOf(method), parameters, types).TypeHandle)!;
        // In a generic type .NET gives the method with its own type parameters put in.
        return method.TypeArguments.Count > 0 ? ((MethodInfo)found).GetGenericMethodDefinition().MakeGenericMethod([.. method.TypeArguments.Select(t => TypeFor(t, parameters, types))]) : found;
    }

    /// <summary>A type of .NET for one of the code.</summary>
    /// <param name="type">The type.</param>
    /// <param name="parameters">The type parameters that can stand in it, as <see cref="AnyClass"/> writes them.</param>
    /// <param name="types">The names of what stands for them.</param>
    public Type TypeFor(CilType type, string[] parameters, string[] types)
    {
        string name = library.NameOf(type) ?? throw new NotSupportedException($"a name for {type.Text}");
        return Named(parameters.Length == 0 ? name : string.Concat(AnyClass.PartsOf(name).Select(p => p.IsParameter ? types[Array.IndexOf(parameters, p.Text)] : p.Text)));
    }

    private Type Named(string name) => TypeNamed(name) ?? throw new NotSupportedException($"the type {name}");

    private static readonly ConditionalWeakTable<Assembly, Dictionary<string, MethodInfo>> s_methods = [];

    /// <summary>The method that a delegate of the model calls.</summary>
    private MethodInfo MethodNamed(string name)
    {
        if (!s_methods.TryGetValue(loaded, out Dictionary<string, MethodInfo>? all))
        {
            all = [];
            foreach (Type type in loaded.GetTypes().Where(static t => !t.ContainsGenericParameters))
                foreach (MethodInfo method in type.GetMethods(BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly).Where(static m => !m.ContainsGenericParameters))
                {
                    try
                    {
                        all.TryAdd(NameOf(method), method);
                    }
                    catch (Exception problem) when (problem is NotSupportedException or NotModeledException)
                    {
                        // Nobody asks for it by this name.
                    }
                }
            s_methods.Add(loaded, all);
        }
        return all.TryGetValue(name, out MethodInfo? found) ? found : throw new NotSupportedException($"a delegate of {name}");
    }

    /// <summary>The object of .NET with a number. What only the model has made is made here, still empty.</summary>
    private object? Make(ulong number, RunMemory memory)
    {
        if (number == 0) return null;
        if (_objects.TryGetValue(number, out object? known)) return known;
        RunObject of = memory.Find(number) ?? throw new InvalidOperationException($"There is no object {number}.");
        object made;
        Type type = Named(of.Type is RunMemory.UnknownText or RunMemory.TextBeingMade ? "string" : of.Type);
        if (of.Type == RunMemory.UnknownText) throw new NotSupportedException("a text of .NET is given away");
        if (type == typeof(string)) made = new string('\0', (int)of.Length);
        else if (type.IsArray) made = Array.CreateInstance(type.GetElementType()!, (int)of.Length);
        else if (type.IsAssignableTo(typeof(Delegate)))
        {
            if (of.Length > 0) made = Delegate.Combine([.. of.Cells.Skip(2).Select(c => (Delegate)Make((ulong)c!, memory)!)])!;
            else if (of.Cells is [ulong target, RunCode code])
            {
                MethodInfo method = MethodNamed(code.Method);
                made = method.IsStatic ? method.CreateDelegate(type) : method.CreateDelegate(type, Make(target, memory));
            }
            else throw new NotSupportedException($"what a {type} calls");
        }
        else if (type.IsAbstract) throw new NotSupportedException($"an object of the abstract {type}");
        else made = RealInputs.Unfinished(type);
        if (!_numbers.TryAdd(made, number)) throw new NotSupportedException($"an object of its own of the type {type} without anything in it");
        _objects.Add(number, made);
        return made;
    }

    /// <summary>Makes an object of .NET to what the model says of it.</summary>
    private void Write(object one, RunObject of, bool isNew)
    {
        switch (one)
        {
            case Statics statics:
                foreach (((CodeAssembly, System.Reflection.Metadata.FieldDefinitionHandle) handle, MemoryField field) in library.MemoryLayouts.OfStatics(TypeOf(statics.Type)).Fields)
                {
                    FieldInfo own = FieldsOf(statics.Type, isStatic: true)[handle];
                    if (own.IsDefined(typeof(ThreadStaticAttribute)) == statics.IsOfThread) Visit(own, (ref byte place) => Store(of.Cells, field.Cell, field.Layout, ref place, own.FieldType));
                }
                break;
            case Delegate:
                break;
            case string text:
                if (isNew) ((byte[])of.Cells[0]!).AsSpan(0, 2 * text.Length).CopyTo(MemoryMarshal.AsBytes(MemoryMarshal.AsMemory(text.AsMemory()).Span));
                break;
            case Array array:
            {
                Type element = array.GetType().GetElementType()!;
                WriteElements(array, of.Cells, 0, LayoutOf(element), element);
                break;
            }
            default:
            {
                Type type = one.GetType();
                ref byte first = ref Unsafe.As<Raw>(one).First;
                if (type.IsValueType) Store(of.Cells, 0, LayoutOf(type), ref first, type);
                else StoreFields(of.Cells, 0, library.MemoryLayouts.OfObject(TypeOf(type)), ref first, type);
                break;
            }
        }
    }

    private void WriteElements(Array array, object?[] cells, int first, MemoryLayout layout, Type element)
    {
        ref byte start = ref MemoryMarshal.GetArrayDataReference(array);
        if (!layout.IsBytes)
        {
            for (int i = 0; i < array.Length; i++) Store(cells, first + (i * layout.Cells.Length), layout, ref Unsafe.Add(ref start, i * RuntimeHelpers.SizeOf(element.TypeHandle)), element);
        }
        else if (cells[first] is byte[] bytes) bytes.AsSpan(0, array.Length * SizeOf(element, layout)).CopyTo(MemoryMarshal.CreateSpan(ref start, array.Length * SizeOf(element, layout)));
        else HasGivenUnknown = true;
    }

    /// <summary>Writes what stands in the cells of a value to where the value is. A place that has it already is left alone, since nobody may write to some.</summary>
    private void Store(object?[] cells, int first, MemoryLayout layout, ref byte place, Type type)
    {
        if (layout.IsObject)
        {
            if (cells[first] is not ulong number) HasGivenUnknown = true;
            else if (number != 0 && !_objects.ContainsKey(number)) throw new InvalidOperationException($"The object {number} is given away, and nobody has made it.");
            else if (number == 0 ? Unsafe.As<byte, object?>(ref place) is not null : !ReferenceEquals(Unsafe.As<byte, object?>(ref place), _objects[number])) Unsafe.As<byte, object?>(ref place) = number == 0 ? null : _objects[number];
        }
        else if (layout.IsUnknown)
        {
            if (cells[first] is byte[] number) StoreMissing(number, ref place, type);
            else HasGivenUnknown = true;
        }
        else if (layout.IsBytes)
        {
            if (cells[first] is not byte[] bytes) HasGivenUnknown = true;
            else if (MemoryMarshal.CreateSpan(ref place, SizeOf(type, layout)) is var there && !there.SequenceEqual(bytes)) bytes.CopyTo(there);
        }
        else if (layout.IsPlace)
        {
            if (cells[first] is not RunPlace to) HasGivenUnknown = true;
            else if (!to.Equals(PlaceOf(Unsafe.As<byte, nint>(ref place), type))) Unsafe.As<byte, nint>(ref place) = AddressOf(to, type);
        }
        else StoreFields(cells, first, layout, ref place, type);
    }

    /// <summary>An object that stays where it is as long as somebody can have its address.</summary>
    private sealed class Pinned(object one)
    {
        private GCHandle _handle = GCHandle.Alloc(one, GCHandleType.Pinned);

        public nint First => _handle.AddrOfPinnedObject();

        ~Pinned() => _handle.Free();
    }

    private readonly Dictionary<ulong, Pinned> _pinned = [];

    /// <summary>The address of a place in a text or in an array of numbers, for a field that has one.</summary>
    private nint AddressOf(RunPlace to, Type type)
    {
        if (to.Object == 0) return 0;
        if (!type.IsPointer || to.Cell != 0 || !_objects.TryGetValue(to.Object, out object? one) || !(one is string || (one is Array array && LayoutOf(array.GetType().GetElementType()!).IsBytes))) throw new NotSupportedException($"a value of the type {type}");
        if (!_pinned.TryGetValue(to.Object, out Pinned? pinned)) _pinned.Add(to.Object, pinned = new Pinned(one));
        return pinned.First + (nint)to.Offset;
    }

    /// <summary>Where an address leads that stands in a field. Only those are known that a model has put there.</summary>
    private RunPlace PlaceOf(nint address, Type type)
    {
        if (type.IsPointer && address == 0) return default;
        foreach ((ulong number, Pinned pinned) in _pinned)
        {
            long size = _objects[number] is Array array ? array.LongLength * SizeOf(array.GetType().GetElementType()!, LayoutOf(array.GetType().GetElementType()!)) : 2L * ((string)_objects[number]).Length;
            if (type.IsPointer && address >= pinned.First && address <= pinned.First + size) return new RunPlace(number, 0, (ulong)(address - pinned.First));
        }
        throw new NotSupportedException($"a value of the type {type}");
    }

    private void StoreFields(object?[] cells, int first, MemoryLayout layout, ref byte place, Type type)
    {
        Dictionary<(CodeAssembly, System.Reflection.Metadata.FieldDefinitionHandle), FieldInfo> fields = FieldsOf(type, isStatic: false);
        foreach (((CodeAssembly, System.Reflection.Metadata.FieldDefinitionHandle) handle, MemoryField field) in layout.Fields)
        {
            int each = field.Layout.Cells.Length, size = RuntimeHelpers.SizeOf(fields[handle].FieldType.TypeHandle);
            int times = type.IsDefined(typeof(InlineArrayAttribute)) ? layout.Cells.Length / each : 1;
            // Of fields over each other each one has a part of their cell.
            if (field.Offset != 0 || layout.Cells[field.Cell] != field.Layout.Cells[0])
            {
                object? part = cells[first + field.Cell] is byte[] all ? all[field.Offset..(field.Offset + field.Layout.Size)] : null;
                Store([part], 0, field.Layout, ref Unsafe.Add(ref place, OffsetOf(fields[handle])), fields[handle].FieldType);
                continue;
            }
            for (int i = 0; i < times; i++) Store(cells, first + field.Cell + (i * each), field.Layout, ref Unsafe.Add(ref place, OffsetOf(fields[handle]) + (i * size)), fields[handle].FieldType);
        }
    }

    /// <summary>A value of .NET from the parts that a model has of it.</summary>
    private object? ValueOf(Type type, object[] parts)
    {
        MemoryLayout layout = LayoutOf(type);
        object?[] cells = [.. layout.Cells.Select(static c => c >= 0 ? new byte[c] : c == MemoryLayout.ObjectCell ? (object?)0UL : throw new NotSupportedException("a place inside a value"))];
        for (int i = 0; i < parts.Length; i++)
        {
            MemoryLeaf leaf = layout.Leaves[i];
            if (leaf.Kind == LeafKind.Object)
            {
                cells[leaf.Cell] = (ulong)(UInt128)parts[i];
                continue;
            }
            UInt128 number = parts[i] switch { UInt128 bits => bits, float real => BitConverter.SingleToUInt32Bits(real), double real => BitConverter.DoubleToUInt64Bits(real), bool yes => yes ? (UInt128)1 : 0, var other => throw new InvalidOperationException($"{other} is no part of a value.") };
            for (int b = 0; b < leaf.Bytes; b++) ((byte[])cells[leaf.Cell]!)[leaf.Offset + b] = (byte)(number >> (8 * b));
        }
        Array one = Array.CreateInstance(type, 1);
        Store(cells, 0, layout, ref MemoryMarshal.GetArrayDataReference(one), type);
        return one.GetValue(0);
    }

    /// <summary>A place, or several one after the other. Variables of a method are given as an array of their own, and what the call leaves in it goes back to them.</summary>
    private object PlaceAt(object[] parts, Type type, int count, RunMemory memory, List<Shown> shown)
    {
        (ulong number, ulong cell, ulong offset) = ((ulong)(UInt128)parts[0], (ulong)(UInt128)parts[1], (ulong)(UInt128)parts[2]);
        if (number == 0) throw new NotSupportedException("a reference that leads nowhere");
        if (_objects.TryGetValue(number, out object? one)) return new RealSpot(one, DistanceOf(number, cell, offset, type) ?? throw new NotSupportedException("a reference to a static field"), count);
        if (memory.Find(number) is not { Type: "variables" } holder) throw new NotSupportedException("a reference to what is no object of .NET");
        MemoryLayout layout = LayoutOf(type);
        var wanted = new List<(int Cell, int Offset)>();
        for (int i = 0; i < count; i++) wanted.Add(layout.IsBytes ? ((int)cell, (int)offset + (i * layout.Size)) : ((int)cell + (i * layout.Cells.Length), 0));
        foreach (Shown other in shown.Where(s => s.Object == number))
        {
            // Two references can lead to one variable, or the second one to what stands behind the first.
            if (other.Type == type && other.Elements.IndexOf(wanted[0]) is >= 0 and int at && other.Elements.Skip(at).Take(count).SequenceEqual(wanted))
            {
                other.Given = Math.Max(other.Given, at + count);
                return new RealSpan(other.Array, at, count);
            }
            int met = other.Elements.FindIndex(e => wanted.Exists(w => other.Meets(e, w, layout)));
            if (met < 0) continue;
            // Each is an array of its own, and one variable cannot be in two of them.
            if (met < other.Given) throw new NotSupportedException("two references to one variable of a method");
            other.Elements.RemoveRange(met, other.Elements.Count - met);
        }
        // From a part of a struct, code can go on to the next one.
        while (wanted.Count < count + 16 && Behind(wanted[^1]) is { } next && !shown.Any(s => s.Object == number && s.Elements.Exists(e => s.Meets(e, next, layout)))) wanted.Add(next);
        Array array = Array.CreateInstance(type, wanted.Count);
        if (!layout.IsBytes) WriteElements(array, holder.Cells[(int)cell..((int)cell + (count * layout.Cells.Length))], 0, layout, type);
        else if (wanted.Exists(w => holder.Cells[w.Cell] is not byte[])) HasGivenUnknown = true;
        else WriteElements(array, [wanted.SelectMany(w => ((byte[])holder.Cells[w.Cell]!)[w.Offset..(w.Offset + SizeOf(type, layout))]).ToArray()], 0, layout, type);
        shown.Add(new Shown(number, array, type, layout) { Elements = wanted, Given = count });
        return new RealSpan(array, 0, count);

        (int, int)? Behind((int Cell, int Offset) last)
            => !layout.IsBytes || layout.Size == 0 || holder.Cells[last.Cell] is not byte[] own ? null
                : last.Offset + (2 * layout.Size) <= own.Length ? (last.Cell, last.Offset + layout.Size)
                : last.Offset + layout.Size == own.Length && last.Cell + 1 < holder.Cells.Length && holder.Cells[last.Cell + 1] is byte[] next && next.Length >= layout.Size ? (last.Cell + 1, 0) : null;
    }
}
