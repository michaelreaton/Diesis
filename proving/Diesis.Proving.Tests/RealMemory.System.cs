// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text;

namespace Diesis.Proving.Tests;

/// <summary>
/// Asks the system itself what it answers, in the middle of the run of a model. The model of a method of .NET that reads a file has to do then what the method does: with the same bytes, up to the functions of the system.
/// </summary>
/// <remarks>A function that writes somewhere else than <see cref="Surroundings"/> says it gives its bytes to nobody here, and the run is not the same.</remarks>
internal sealed partial class RealMemory
{
    /// <summary>Whether the system is asked. It does then what the code says, so this is for methods that are known.</summary>
    public bool AsksSystem { get; init; }

    private const string NameInDirectory = "DirectoryEntry.GetName", Functions = "SystemNative_", OfCultures = "GlobalizationNative_";

    /// <summary>A call of a function, from its name to the end of what it writes.</summary>
    private sealed class SystemCall(string function)
    {
        public string Function { get; } = function;

        public List<ulong> Given { get; } = [];

        /// <summary>The memory in which the function is called.</summary>
        public RunMemory Memory { get; set; } = null!;

        /// <summary>What it has written, for each address that is not null. Null before it was called.</summary>
        public List<byte[]>? Written { get; set; }

        /// <summary>The addresses among that, by the number of what it has written and the cell there.</summary>
        public Dictionary<(int Written, int Cell), nint> Addresses { get; } = [];

        public long Result { get; set; }
    }

    /// <summary>All calls of this run, and between them one without a name for each other call that has told what it is about.</summary>
    private readonly List<SystemCall> _ofSystem = [];

    private int _error;

    private static readonly nint s_system = LibraryOfDotnet("libSystem.Native");

    /// <summary>The functions for cultures. They ask the ICU of the machine, which a program without cultures has not loaded.</summary>
    private static readonly Lazy<nint> s_cultures = new(static () =>
    {
        nint library = LibraryOfDotnet("libSystem.Globalization.Native");
        unsafe
        {
            if (((delegate* unmanaged<int>)NativeLibrary.GetExport(library, "GlobalizationNative_LoadICU"))() == 0) throw new NotSupportedException("a machine without ICU");
        }
        return library;
    });

    private static nint LibraryOfDotnet(string name) => NativeLibrary.Load(Path.Combine(Path.GetDirectoryName(typeof(object).Assembly.Location)!, name + (OperatingSystem.IsMacOS() ? ".dylib" : ".so")));

    public void Told(object what, RunMemory memory)
    {
        if (!AsksSystem) return;
        SystemCall? last = _ofSystem.LastOrDefault();
        if (what is string name)
        {
            // A model asks for an answer when it needs it. The system does everything in its order.
            if (last is not null) Run(last);
            _ofSystem.Add(new SystemCall(name.StartsWith(Functions, StringComparison.Ordinal) || name.StartsWith(OfCultures, StringComparison.Ordinal) || name.Contains(NameInDirectory, StringComparison.Ordinal) ? name : ""));
        }
        else if (last is { Written: null } && what is UInt128 number) last.Given.Add((ulong)number);
        else return;
        _ofSystem[^1].Memory = memory;
    }

    /// <summary>The call that the model has asked for at a time, after it has run. Null when it was none of the system.</summary>
    private SystemCall? InSystem(ulong time)
    {
        if (_ofSystem.FindLast(c => c.Memory.Asked <= time) is not { Function: not "" } call) return null;
        Run(call);
        return call;
    }

    /// <summary>What the system says to a question about its functions. Null for any other question.</summary>
    private long? OfSystem(string question, ulong time)
    {
        if (InSystem(time) is not { } call) return null;
        bool isName = call.Function.Contains(NameInDirectory, StringComparison.Ordinal);
        if (question == "how long the text is") return isName ? call.Result : call.Written![0].AsSpan().IndexOf((byte)0);
        return !isName && question.EndsWith(Surroundings.OfFunction(call.Function)!.Asks, StringComparison.Ordinal) ? call.Result : null;
    }

    /// <summary>The bytes of a cell behind a place, or null for a null address. .NET gives the address 1 for a text without characters, and nobody may read there.</summary>
    private byte[]? BytesAt(RunMemory memory, ulong on, ulong cell, ulong offset)
        => on == 0 ? null : _data.TryGetValue("the address 1", out ulong one) && one == on ? [] : memory.Find(on) is { } there && there.Cells[there.Place(cell)] is byte[] all ? all[(int)offset..]
            : throw new NotSupportedException("an address of which the run knows nothing");

    /// <summary>The cells of a struct with an address in it, where one stands at a place. Each one of them has 16 bytes in <see cref="SystemCall.Written"/>.</summary>
    private static object[]? StructAt(RunMemory memory, ulong on, ulong cell, int size)
    {
        if (on == 0 || memory.Find(on) is not { } there || there.Cells[there.Place(cell)] is not RunPlace) return null;
        var cells = new List<object>();
        for (int i = there.Place(cell); size > 0; i++)
        {
            size -= there.Cells[i] switch { RunPlace => 8, byte[] { Length: <= 16 } bytes => bytes.Length, _ => throw new NotSupportedException("a struct that the system writes with an object in it") };
            cells.Add(there.Cells[i]!);
        }
        return size == 0 ? [.. cells] : throw new NotSupportedException("a struct that the system writes with unused bytes in it");
    }

    /// <summary>An address of the system as the number of an object. No object has it.</summary>
    private ulong NumberOfAddress(nint address)
    {
        if (address == 0) return 0;
        int at = _addresses.IndexOf(address);
        if (at < 0)
        {
            at = _addresses.Count;
            _addresses.Add(address);
        }
        return RunMemory.NoObject + 1 + (ulong)at;
    }

    private readonly List<nint> _addresses = [];

    private unsafe void Run(SystemCall call)
    {
        if (call.Function == "" || call.Written is not null) return;
        call.Written = [];
        if (call.Function.Contains(NameInDirectory, StringComparison.Ordinal))
        {
            ReadName(call);
            return;
        }
        if (call.Function == "SystemNative_GetErrNo")
        {
            call.Result = _error;
            return;
        }
        Surroundings.Entry entry = Surroundings.OfFunction(call.Function)!;
        // In the order of the parameters, an address is three numbers, and every other parameter is one.
        string[] kinds = Parameters(call.Function), uses = entry.Pointers.Split(' ', StringSplitOptions.RemoveEmptyEntries);
        if (kinds.Length > 8) throw new NotSupportedException($"{call.Function} has too many parameters");
        var given = new nint[8];
        var places = new (byte[]? Bytes, string Use, int Size, object[]? Cells)[kinds.Length];
        for (int i = 0, at = 0, next = 0; i < kinds.Length; i++)
        {
            if (kinds[i] == "")
            {
                given[i] = (nint)call.Given[at++];
                continue;
            }
            // The system may look at what stands behind a text that is not given by its length.
            int size = int.Parse(kinds[i], System.Globalization.CultureInfo.InvariantCulture);
            object[]? cells = uses[next] == "one" ? StructAt(call.Memory, call.Given[at], call.Given[at + 1], size) : null;
            if ((cells is null ? BytesAt(call.Memory, call.Given[at], call.Given[at + 1], call.Given[at + 2]) : new byte[size + 16]) is { } bytes)
            {
                given[i] = (nint)NativeMemory.AllocZeroed((nuint)bytes.Length + 16);
                bytes.CopyTo(new Span<byte>((void*)given[i], bytes.Length));
                places[i] = (bytes, uses[next], size, cells);
            }
            next++;
            at += 3;
        }
        nint library = call.Function.StartsWith(OfCultures, StringComparison.Ordinal) ? s_cultures.Value : s_system;
        var function = (delegate* unmanaged<nint, nint, nint, nint, nint, nint, nint, nint, nint>)NativeLibrary.GetExport(library, call.Function);
        Marshal.SetLastSystemError(0);
        nint result = function(given[0], given[1], given[2], given[3], given[4], given[5], given[6], given[7]);
        _error = Marshal.GetLastSystemError();
        call.Result = result;
        for (int i = 0; i < kinds.Length; i++)
        {
            if (places[i] is not { Bytes: { } before, Use: var use, Size: var size, Cells: var cells }) continue;
            var after = new Span<byte>((void*)given[i], before.Length);
            long most = use switch { "reads" => 0, "one" => size, "two" => 2 * size, _ => size * (long)(uint)given[int.Parse(use.AsSpan("into:".Length), System.Globalization.CultureInfo.InvariantCulture)] };
            if (!after[(int)most..].SequenceEqual(before.AsSpan((int)most))) throw new InvalidOperationException($"{call.Function} has written more than {use} at its parameter {i}.");
            if (cells is not null) call.Written!.Add(InCells(after[..size], cells, call));
            else if (use != "reads") call.Written!.Add(after[..(int)most].ToArray());
            NativeMemory.Free((void*)given[i]);
        }
    }

    private static byte[] InCells(ReadOnlySpan<byte> bytes, object[] cells, SystemCall call)
    {
        var all = new byte[16 * cells.Length];
        for (int i = 0, at = 0; i < cells.Length; i++)
        {
            int length = cells[i] is byte[] has ? has.Length : 8;
            if (cells[i] is RunPlace) call.Addresses.Add((call.Written!.Count, i), (nint)BitConverter.ToInt64(bytes[at..]));
            else bytes.Slice(at, length).CopyTo(all.AsSpan(16 * i));
            at += length;
        }
        return all;
    }

    /// <summary>The system has the name of a file at an address of its own, and .NET makes a text of it.</summary>
    private unsafe void ReadName(SystemCall call)
    {
        // The struct and the span: two places and a length. In the struct stand the address and how many bytes are there, or -1 when a zero ends them.
        object[] entry = StructAt(call.Memory, call.Given[0], call.Given[1], 16) ?? throw new NotSupportedException("a name that the system has not given");
        if (entry is not [RunPlace { Object: > RunMemory.NoObject and var number }, byte[] { Length: >= 4 } length, ..]) throw new NotSupportedException("a name that the system has not given");
        (nint address, int bytes) = (_addresses[(int)(number - RunMemory.NoObject - 1)], BitConverter.ToInt32(length));
        string name = bytes < 0 ? Marshal.PtrToStringUTF8(address)! : Marshal.PtrToStringUTF8(address, bytes);
        call.Written!.Add([.. Encoding.Unicode.GetBytes(name), .. new byte[2 * (int)call.Given[6] - 2 * name.Length]]);
        call.Result = name.Length;
    }

    /// <summary>The parameters of a function: how many bytes stand at an address, and nothing for a number.</summary>
    private string[] Parameters(string function)
    {
        if (_functions is null)
        {
            _functions = [];
            foreach (Type type in typeof(object).Assembly.GetTypes().Where(static t => t.FullName!.StartsWith("Interop", StringComparison.Ordinal)))
                foreach (System.Reflection.MethodInfo method in type.GetMethods(System.Reflection.BindingFlags.Static | System.Reflection.BindingFlags.Public | System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.DeclaredOnly))
                    if (method.GetCustomAttributes(typeof(DllImportAttribute), false) is [DllImportAttribute { EntryPoint: { } name }])
                        _functions[name] = [.. method.GetParameters().Select(static p => p.ParameterType.IsPointer ? (p.ParameterType.GetElementType()! is var of && of == typeof(void) ? 1 : RuntimeHelpers.SizeOf(of.TypeHandle)).ToString(System.Globalization.CultureInfo.InvariantCulture) : "")];
        }
        return _functions.GetValueOrDefault(function) ?? throw new NotSupportedException($"no function {function}");
    }

    private Dictionary<string, string[]>? _functions;
}
