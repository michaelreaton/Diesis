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

/// <summary>
/// The static fields that are read before the static constructor of their class has filled them. While one runs, .NET lets all code go on that it calls, and that sees the fields as they are: with
/// <c>static readonly Shop First = new Shop(); static readonly int[] Rates = [7, 19];</c> the constructor of the first shop finds no rates.
/// </summary>
internal sealed partial class NullsInOldCode
{
    /// <summary>
    /// What can run because of a method, or because of something else with a number: a method has the number of its row, and behind them come the types of which there is an object, and the names of virtual methods.
    /// </summary>
    private readonly Dictionary<int, int[]> _next = [];
    private readonly Dictionary<string, int> _numberOfName = [];
    private readonly Dictionary<MethodDefinitionHandle, FieldDefinitionHandle[]> _staticsIn = [];

    /// <summary>For each static constructor, the places where other code runs: what runs there, and the fields that are empty then.</summary>
    private readonly Dictionary<MethodDefinitionHandle, List<(int[] Next, ImmutableHashSet<FieldDefinitionHandle> Empty)>> _early = [];

    /// <summary>Notes what a method reads and calls.</summary>
    private void NoteSteps(MethodDefinitionHandle handle, List<CilInstruction> code)
    {
        if (_staticsIn.ContainsKey(handle)) return;
        HashSet<FieldDefinitionHandle>? read = null;
        var next = new HashSet<int>();
        foreach (CilInstruction instruction in code)
        {
            if (instruction.Operation is ILOpCode.Ldsfld or ILOpCode.Ldsflda && FieldAt(instruction).Own is { } field) (read ??= []).Add(field);
            AddNext(instruction, next);
        }
        _staticsIn.Add(handle, read is null ? [] : [.. read]);
        MethodDefinition method = _metadata.GetMethodDefinition(handle);
        TypeDefinitionHandle type = method.GetDeclaringType();
        AddBegin(type, next);
        // When there is an object, code of another assembly can call what it has for a base class or an interface.
        if (CilMethod.IsNamedByTheRuntime(method) && (method.Attributes & MethodAttributes.Static) == 0) next.Add(NumberOf(type));
        if (next.Count > 0) _next.Add(MetadataTokens.GetRowNumber(handle), [.. next]);
    }

    /// <summary>The number of a type of which there is an object.</summary>
    private int NumberOf(TypeDefinitionHandle type)
    {
        int number = _metadata.MethodDefinitions.Count + MetadataTokens.GetRowNumber(type);
        if (!_next.ContainsKey(number)) _next.Add(number, [.. _metadata.GetTypeDefinition(type).GetMethods().Where(m => (_metadata.GetMethodDefinition(m).Attributes & MethodAttributes.Virtual) != 0).Select(static m => MetadataTokens.GetRowNumber(m))]);
        return number;
    }

    /// <summary>The number of all virtual methods with a name.</summary>
    private int NumberOf(string name)
    {
        if (_numberOfName.Count == 0)
        {
            int number = _metadata.MethodDefinitions.Count + _metadata.TypeDefinitions.Count;
            foreach (IGrouping<string, MethodDefinitionHandle> methods in _metadata.MethodDefinitions.Where(m => (_metadata.GetMethodDefinition(m).Attributes & MethodAttributes.Virtual) != 0).GroupBy(LastNameOf))
            {
                _numberOfName.Add(methods.Key, ++number);
                _next.Add(number, [.. methods.Select(static m => MetadataTokens.GetRowNumber(m))]);
            }
        }
        return _numberOfName[name];
    }

    /// <summary>The name of a method. One that stands for that of an interface has the name of the interface in front.</summary>
    private string LastNameOf(MethodDefinitionHandle method) => _metadata.GetString(_metadata.GetMethodDefinition(method).Name) is var name ? name[(name.LastIndexOf('.') + 1)..] : "";

    /// <summary>What can run because of an instruction.</summary>
    private void AddNext(CilInstruction instruction, HashSet<int> next)
    {
        switch (instruction.Operation)
        {
            case ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld when FieldAt(instruction).Own is { } field:
                AddBegin(_metadata.GetFieldDefinition(field).GetDeclaringType(), next);
                return;
            case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldftn or ILOpCode.Ldvirtftn:
                if (MethodAt(instruction).Own is { } own)
                    next.Add((_metadata.GetMethodDefinition(own).Attributes & MethodAttributes.Virtual) == 0 ? MetadataTokens.GetRowNumber(own) : NumberOf(LastNameOf(own)));
                else if (CilStack.TokenOf(instruction) is var token && OwnTypeOf(token) is { } type)
                    next.UnionWith(_metadata.GetTypeDefinition(type).GetMethods().Where(m => _metadata.GetString(_metadata.GetMethodDefinition(m).Name) == NameOf(token)).Select(static m => MetadataTokens.GetRowNumber(m)));
                return;
        }
    }

    /// <summary>The static constructor of a type, which runs before anything else of it.</summary>
    private void AddBegin(TypeDefinitionHandle type, HashSet<int> next)
    {
        if (!_begins.TryGetValue(type, out int? number))
        {
            foreach (MethodDefinitionHandle method in _metadata.GetTypeDefinition(type).GetMethods()) if (_metadata.StringComparer.Equals(_metadata.GetMethodDefinition(method).Name, ".cctor")) number = MetadataTokens.GetRowNumber(method);
            _begins.Add(type, number);
        }
        if (number is { } there) next.Add(there);
    }

    private readonly Dictionary<TypeDefinitionHandle, int?> _begins = [];

    /// <summary>Finds the fields that are read too early, when all methods have been looked at.</summary>
    private void FindReadTooEarly()
    {
        if (_early.Count == 0) return;
        Dictionary<TypeDefinitionHandle, int> types = _early.Keys.Select((constructor, i) => (Type: _metadata.GetMethodDefinition(constructor).GetDeclaringType(), i)).ToDictionary(static t => t.Type, static t => t.i);
        // For everything that can run, one bit for each of these types: whether a static field of it can be read then. Mostly nothing of the type is.
        var reads = new ulong[_metadata.MethodDefinitions.Count + _metadata.TypeDefinitions.Count + _numberOfName.Count + 1][];
        foreach ((MethodDefinitionHandle method, FieldDefinitionHandle[] fields) in _staticsIn)
        {
            foreach (FieldDefinitionHandle field in fields)
            {
                TypeDefinitionHandle type = _metadata.GetFieldDefinition(field).GetDeclaringType();
                // The constructor itself does not run a second time.
                if (!types.TryGetValue(type, out int bit) || (_early.ContainsKey(method) && _metadata.GetMethodDefinition(method).GetDeclaringType() == type)) continue;
                (reads[MetadataTokens.GetRowNumber(method)] ??= new ulong[(types.Count + 63) / 64])[bit / 64] |= 1UL << (bit % 64);
            }
        }
        for (bool hasMore = true; hasMore;)
        {
            hasMore = false;
            foreach ((int number, int[] others) in _next)
            {
                ulong[]? known = reads[number];
                foreach (int other in others)
                {
                    if (other == number || reads[other] is not { } more) continue;
                    known ??= reads[number] = new ulong[more.Length];
                    for (int i = 0; i < more.Length; i++)
                    {
                        hasMore |= (more[i] & ~known[i]) != 0;
                        known[i] |= more[i];
                    }
                }
            }
        }
        foreach ((MethodDefinitionHandle constructor, List<(int[] Next, ImmutableHashSet<FieldDefinitionHandle> Empty)> places) in _early)
        {
            int bit = types[_metadata.GetMethodDefinition(constructor).GetDeclaringType()];
            var seen = new HashSet<int>();
            ImmutableHashSet<FieldDefinitionHandle>? before = null;
            foreach ((int[] next, ImmutableHashSet<FieldDefinitionHandle> empty) in places.Where(p => p.Next.Any(n => reads[n] is { } some && (some[bit / 64] & (1UL << (bit % 64))) != 0)))
            {
                // One field after the other is filled. So what an earlier step can run has been looked at with more empty ones.
                if (before is null || !empty.IsSubsetOf(before)) seen = [MetadataTokens.GetRowNumber(constructor)];
                before = empty;
                FindRead(next, empty, seen);
            }
        }
    }

    /// <summary>Finds those of some static fields that are read when some methods run.</summary>
    /// <param name="methods">What runs.</param>
    /// <param name="fields">The fields.</param>
    /// <param name="seen">What has been looked at.</param>
    private void FindRead(int[] methods, ImmutableHashSet<FieldDefinitionHandle> fields, HashSet<int> seen)
    {
        var open = new Stack<int>(methods.Where(seen.Add));
        while (open.TryPop(out int number))
        {
            if (number <= _metadata.MethodDefinitions.Count && _staticsIn.TryGetValue(MetadataTokens.MethodDefinitionHandle(number), out FieldDefinitionHandle[]? read)) foreach (FieldDefinitionHandle field in read) if (fields.Contains(field)) Find(field);
            foreach (int next in _next.GetValueOrDefault(number, [])) if (seen.Add(next)) open.Push(next);
        }
    }

    private sealed partial class Walk
    {
        private readonly List<(int[] Next, ImmutableHashSet<FieldDefinitionHandle> Empty)> _early = [];

        /// <summary>In a static constructor, other code runs, and can read static fields that are empty still.</summary>
        private void NoteEmpty(CilInstruction instruction, State state)
        {
            if (!_isStatic || _toWrite is null || instruction.Operation is not (ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldftn or ILOpCode.Ldvirtftn)) return;
            ImmutableHashSet<FieldDefinitionHandle> empty = _toWrite.Except(state.Written);
            if (empty.Count == 0) return;
            var next = new HashSet<int>();
            nulls.AddNext(instruction, next);
            if (next.Count > 0) _early.Add(([.. next], empty));
        }
    }
}
