// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

internal sealed partial class CodeAssembly
{
    private static readonly ImmutableHashSet<string> s_marksOfIterators =
        ["System.Runtime.CompilerServices.IteratorStateMachineAttribute", "System.Runtime.CompilerServices.AsyncIteratorStateMachineAttribute"];

    /// <summary>For each class that the compiler has made of a method with <c>yield</c>: that method. Its code runs when somebody asks an object of the class to move on.</summary>
    public IReadOnlyDictionary<TypeDefinitionHandle, MethodDefinitionHandle> Iterators => field ??= FindIterators();

    private Dictionary<TypeDefinitionHandle, MethodDefinitionHandle> FindIterators()
    {
        var found = new Dictionary<TypeDefinitionHandle, MethodDefinitionHandle>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            MethodDefinition method = Metadata.GetMethodDefinition(handle);
            if (method.RelativeVirtualAddress == 0 || !method.GetCustomAttributes().Any(a => s_marksOfIterators.Contains(AttributeName(a)))) continue;
            // All that is left of the method is that it makes such an object.
            foreach (CilInstruction instruction in CilCode.Read(BodyAt(method.RelativeVirtualAddress).GetILReader(), ""))
            {
                if (instruction.Operation != ILOpCode.Newobj) continue;
                EntityHandle constructor = CilStack.TokenOf(instruction);
                EntityHandle type = constructor.Kind switch
                {
                    HandleKind.MethodDefinition => Metadata.GetMethodDefinition((MethodDefinitionHandle)constructor).GetDeclaringType(),
                    HandleKind.MemberReference => ReplacedTest.GenericOf(this, Metadata.GetMemberReference((MemberReferenceHandle)constructor).Parent),
                    _ => default,
                };
                if (type.Kind == HandleKind.TypeDefinition && HasHiddenName((TypeDefinitionHandle)type)) found.TryAdd((TypeDefinitionHandle)type, handle);
            }
        }
        return found;
    }

    /// <summary>
    /// The methods that a person has written where a class of the compiler has one. That is the method itself when it is in no such class. The body of an iterator belongs to the method with <c>yield</c>, and that of a local one to the
    /// method around it. What else such a class has, for a list in brackets for example, belongs to nobody.
    /// </summary>
    public IEnumerable<CilMethod> Written(CilMethod method)
    {
        if (!IsMadeByCompiler(method.DeclaringType) || !HasHiddenName(method.DeclaringType)) return [method];
        if (!Iterators.TryGetValue(method.DeclaringType, out MethodDefinitionHandle around)) return [];
        MethodDefinition declared = Metadata.GetMethodDefinition(around);
        string name = Metadata.GetString(declared.Name);
        int end = name.StartsWith('<') ? name.LastIndexOf('>') : -1;
        if (end > 0)
        {
            TypeDefinitionHandle type = declared.GetDeclaringType();
            while (HasHiddenName(type) && !Metadata.GetTypeDefinition(type).GetDeclaringType().IsNil) type = Metadata.GetTypeDefinition(type).GetDeclaringType();
            // Two methods with one name cannot be told apart by it, so both count.
            return Metadata.GetTypeDefinition(type).GetMethods().Where(m => Metadata.StringComparer.Equals(Metadata.GetMethodDefinition(m).Name, name[1..end])).Select(m => new CilMethod(this, m));
        }
        // The class has the type parameters of the type around it, and then those of the method.
        int ofType = Metadata.GetTypeDefinition(declared.GetDeclaringType()).GetGenericParameters().Count;
        IReadOnlyList<CilType> all = method.Context.OfType;
        return [new CilMethod(this, around, all.Count == ofType + declared.GetGenericParameters().Count && all.Count > 0 ? new CilContext([.. all.Take(ofType)], [.. all.Skip(ofType)]) : CilContext.None)];
    }

    /// <summary>The names of the libraries in the same folder. A program can load one that no other names.</summary>
    public IReadOnlyList<string> Beside => field ??= FindBeside();

    private string[] FindBeside()
    {
        try
        {
            return System.IO.Path.GetDirectoryName(System.IO.Path.GetFullPath(Path)) is { } folder ? [.. Directory.EnumerateFiles(folder, "*.dll").Select(static f => System.IO.Path.GetFileNameWithoutExtension(f)).Order(StringComparer.Ordinal)] : [];
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or ArgumentException)
        {
            return [];
        }
    }
}
