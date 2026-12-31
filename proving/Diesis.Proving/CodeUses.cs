// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// With which types an assembly itself uses its generic methods and classes, and which methods it gives to delegates. It is found by following the code from the methods without type parameters, so a use that only another assembly
/// has is not in it.
/// </summary>
internal sealed class CodeUses
{
    /// <summary>A generic method can call itself with a longer type each time.</summary>
    private const int MostMethods = 50_000, LongestType = 400;

    private readonly CodeAssembly _assembly;
    private readonly bool _isForAnyClass;
    private readonly Dictionary<string, CilType> _made = [];
    private readonly Dictionary<string, List<CilMethod>> _delegates = [];
    private readonly HashSet<CilMethod> _seen = [];
    private readonly Stack<CilMethod> _open = [];

    /// <param name="assembly">The assembly.</param>
    /// <param name="forAnyClass">Whether to follow the generic methods themselves, with parameters for which any class can stand, and not those without type parameters. See <see cref="AnyClass"/>.</param>
    public CodeUses(CodeAssembly assembly, bool forAnyClass)
    {
        _assembly = assembly;
        _isForAnyClass = forAnyClass;
        foreach (TypeDefinitionHandle type in assembly.Metadata.TypeDefinitions)
            foreach (CilMethod method in ReadableOf(assembly, type))
            {
                if (!forAnyClass && !method.IsOpen) Reach(method);
                if (forAnyClass && method.IsOpen && AnyClass.ParametersIn(method).All(p => AnyClass.CanBeClass(assembly, p.Parameter))) Reach(AnyClass.Of(method, [.. AnyClass.ParametersIn(method).Select(static _ => (CilType?)null)]));
            }
        while (_open.TryPop(out CilMethod? next)) Follow(next);
    }

    /// <summary>The generic classes and structs of the assembly of which its code makes objects, with their type arguments.</summary>
    public IEnumerable<CilType> Made => _made.Values;

    /// <summary>The methods that the code gives to delegates of a type.</summary>
    public IReadOnlyList<CilMethod> GivenTo(CilType @delegate) => _delegates.TryGetValue(@delegate.Text, out List<CilMethod>? found) ? found : [];

    /// <summary>For each generic method of the assembly, itself or by its type, the method with the types that are used.</summary>
    public ILookup<MethodDefinitionHandle, CilMethod> Generic => field ??= _seen.Where(static m => m.TypeArguments.Count > 0 || m.Context.OfType.Count > 0).ToLookup(static m => m.Handle);

    /// <summary>The methods of a type but those whose parameters or result nobody can read. They say nothing about the other ones, and whoever makes a model of them says what is wrong there.</summary>
    private static IEnumerable<CilMethod> ReadableOf(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        foreach (MethodDefinitionHandle handle in assembly.Metadata.GetTypeDefinition(type).GetMethods())
        {
            CilMethod method;
            try
            {
                method = assembly.Declared(handle);
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                continue;
            }
            yield return method;
        }
    }

    private void Reach(CilMethod method)
    {
        if (_isForAnyClass)
        {
            if (method.Assembly != _assembly || method.IsOpen || GrowingTypes.IsTooLong(method)) return;
            method = AnyClass.Shared(method).Method;
        }
        if (method.Assembly == _assembly && !method.IsOpen && _seen.Count < MostMethods && _seen.Add(method) && method.Address != 0) _open.Push(method);
    }

    /// <summary>Whether a type has a type parameter in it for which nothing stands.</summary>
    private static bool IsOpen(CilType type) => (type.Kind == CilTypeKind.Other && type.Text.StartsWith('!')) || (type.Element is { } element && IsOpen(element)) || type.Arguments.Any(IsOpen);

    private void Make(CilType type)
    {
        if (type.Kind != CilTypeKind.Generic || type.Text.Length > LongestType || IsOpen(type) || !_made.TryAdd(type.Text, type)) return;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, _assembly);
        if (assembly != _assembly)
        {
            _made.Remove(type.Text);
            return;
        }
        // An object is asked for its methods through an interface as well.
        foreach (CilMethod method in ReadableOf(assembly, handle)) Reach(new CilMethod(assembly, method.Handle, new CilContext(type.Arguments, [])));
    }

    private void Follow(CilMethod method)
    {
        List<CilInstruction> code;
        try
        {
            code = CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            return;
        }
        CilMethod? given = null;
        CilType? of = null;
        foreach (CilInstruction instruction in code)
        {
            CilMethod? before = given;
            CilType? behind = of;
            given = null;
            of = null;
            try
            {
                switch (instruction.Operation)
                {
                    case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Newobj:
                    {
                        CilMethod called = CilMethod.Resolve(method.Assembly, CilStack.TokenOf(instruction), method.Context);
                        // Of an interface that a struct has, the method of the struct runs.
                        if (behind is not null && !IsOpen(behind) && CodeTypes.IsStruct(behind) && CilMethod.InsteadOf(called, behind) is { } runs) Reach(runs);
                        Reach(called);
                        if (instruction.Operation == ILOpCode.Ldftn) given = called;
                        if (instruction.Operation != ILOpCode.Newobj) break;
                        CilType made = MemoryCode.TypeOf(called);
                        Make(made);
                        if (before is null || IsOpen(made) || !CodeTypes.IsDelegate(called.Assembly, called.DeclaringType)) break;
                        if (!_delegates.TryGetValue(made.Text, out List<CilMethod>? methods)) _delegates.Add(made.Text, methods = []);
                        if (!methods.Contains(before)) methods.Add(before);
                        break;
                    }
                    case ILOpCode.Constrained:
                        of = CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, CilStack.TokenOf(instruction), method.Context));
                        break;
                    case ILOpCode.Box or ILOpCode.Initobj:
                        Make(CodeTypes.AsInSignature(CilMethod.TypeAt(method.Assembly, CilStack.TokenOf(instruction), method.Context)));
                        break;
                    default:
                        break;
                }
            }
            catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
            {
                // Whoever makes a model of this method says what is wrong there.
            }
        }
    }
}
