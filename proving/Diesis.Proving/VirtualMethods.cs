// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Which method a virtual call runs on an object whose class is known. It is found as the runtime finds it: from the root down, each class adds places for its new virtual methods and
/// puts others into places that are there. A method with a name that is there already is a new one, or takes the place of the nearest above with the same types. The types are compared as the class is
/// written, with its type parameters open, see <see cref="DeclaredSignature"/>.
/// </summary>
internal static class VirtualMethods
{
    private const string Preserves = "System.Runtime.CompilerServices.PreserveBaseOverridesAttribute";

    /// <summary>A place for a method that classes further down can fill in their own way.</summary>
    private sealed class Slot
    {
        public CilMethod Method = null!;
    }

    /// <summary>A method of one of the classes, and the place that it has.</summary>
    /// <param name="At">How many classes are above that one.</param>
    /// <param name="Method">The method.</param>
    /// <param name="Slot">Its place. More than one method can have it.</param>
    private readonly record struct Entry(int At, CilMethod Method, Slot Slot);

    /// <summary>The method that runs.</summary>
    /// <param name="assembly">Where the class of the object is defined.</param>
    /// <param name="type">Which one it is there.</param>
    /// <param name="arguments">What stands for the type parameters of the class.</param>
    /// <param name="called">The method that the call names. It has to be virtual.</param>
    /// <returns>Null when the class has no such method, or when it is one of a class that nobody knows, see <see cref="FromTheRoot"/>.</returns>
    /// <exception cref="NotModeledException">The code does something that the compiler of C# never writes.</exception>
    public static CilMethod? On(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType> arguments, CilMethod called)
    {
        var above = new List<Entry>();
        List<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType> Arguments)> classes = FromTheRoot(assembly, type, arguments);
        for (int at = 0; at < classes.Count; at++)
        {
            (CodeAssembly home, TypeDefinitionHandle of, IReadOnlyList<CilType> with) = classes[at];
            var own = new List<Entry>();
            var context = new CilContext(with, []);
            foreach (MethodDefinitionHandle handle in home.Metadata.GetTypeDefinition(of).GetMethods())
            {
                MethodDefinition definition = home.Metadata.GetMethodDefinition(handle);
                if ((definition.Attributes & (MethodAttributes.Virtual | MethodAttributes.Static)) != MethodAttributes.Virtual || !home.Metadata.StringComparer.Equals(definition.Name, called.Name)) continue;
                var method = new CilMethod(home, handle, context);
                Slot slot = (definition.Attributes & MethodAttributes.NewSlot) != 0 ? new Slot() : Above(home, of, handle) ?? new Slot();
                slot.Method = method;
                own.Add(new Entry(at, method, slot));
            }
            // A method that names the one whose place it takes, as one does that gives a more exact type back.
            foreach (MethodImplementationHandle handle in home.Metadata.GetTypeDefinition(of).GetMethodImplementations())
            {
                MethodImplementation filled = home.Metadata.GetMethodImplementation(handle);
                if (!home.Metadata.StringComparer.Equals(NameOf(home.Metadata, filled.MethodDeclaration), called.Name)) continue;
                CilMethod declared = CilMethod.Resolve(home, filled.MethodDeclaration, context);
                if (CodeTypes.IsInterface(declared.Assembly, declared.DeclaringType)) continue;
                int from = own.FindIndex(m => filled.MethodBody.Kind == HandleKind.MethodDefinition && m.Method.Handle == (MethodDefinitionHandle)filled.MethodBody);
                Slot? slot = SlotOf(declared.Assembly, declared.Handle);
                if (from < 0 || slot is null) throw new NotModeledException($"the method {called.Name} that takes the place of one with another name");
                CilMethod body = own[from].Method;
                slot.Method = body;
                // Who takes the place of this method further down takes the other place as well.
                if (home.HasAttribute(home.Metadata.GetMethodDefinition(body.Handle).GetCustomAttributes(), Preserves)) Join(own[from].Slot, slot);
            }
            above.InsertRange(0, own);

            void Join(Slot one, Slot into)
            {
                for (int i = 0; i < above.Count; i++) if (above[i].Slot == one) above[i] = above[i] with { Slot = into };
                for (int i = 0; i < own.Count; i++) if (own[i].Slot == one) own[i] = own[i] with { Slot = into };
            }
        }
        Entry[] named = [.. above.Where(m => m.Method.Assembly == called.Assembly && m.Method.Handle == called.Handle
            && CilContext.TextOf(m.Method.Context.OfType) == CilContext.TextOf(called.Context.OfType))];
        return named is [var one] ? new CilMethod(one.Slot.Method.Assembly, one.Slot.Method.Handle, one.Slot.Method.Context with { OfMethod = called.TypeArguments }) : null;

        Slot? SlotOf(CodeAssembly home, MethodDefinitionHandle method) => above.FirstOrDefault(m => m.Method.Assembly == home && m.Method.Handle == method).Slot;

        // The place of the nearest method above that has the same name and types. Both are read with the type parameters of the lower class open: where it says F(T), a method F(int) above is another one.
        Slot? Above(CodeAssembly home, TypeDefinitionHandle of, MethodDefinitionHandle handle)
        {
            CilMethod method = home.Declared(handle);
            List<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType> Arguments)> written = FromTheRoot(home, of, []);
            for (int i = written.Count - 2; i >= 0; i--)
            {
                var context = new CilContext(written[i].Arguments, []);
                CilMethod[] same = [.. CilMethod.OfType(written[i].Assembly, written[i].Type, method.Name).Select(m => new CilMethod(m.Assembly, m.Handle, context))
                    .Where(m => DeclaredSignature.IsSame(m.Signature, method.Signature))];
                if (same.Length == 0) continue;
                if (same.Length > 1) throw new NotModeledException($"two methods {method.Name} with the same types");
                // One that only its own class can call is not in the way, but one that hides the place from the class is.
                if (!same[0].IsVirtual && same[0].IsPrivate) continue;
                if (!same[0].IsVirtual) throw new NotModeledException($"the method {method.Name} that is not virtual and stands between");
                // A class cannot take the place of one that it cannot see.
                if (same[0].Assembly != home && !same[0].IsForDerivedClasses) throw new NotModeledException($"the method {method.Name} that another assembly cannot see");
                return SlotOf(same[0].Assembly, same[0].Handle);
            }
            return null;
        }
    }

    private static StringHandle NameOf(MetadataReader metadata, EntityHandle method) => method.Kind switch
    {
        HandleKind.MethodDefinition => metadata.GetMethodDefinition((MethodDefinitionHandle)method).Name,
        HandleKind.MemberReference => metadata.GetMemberReference((MemberReferenceHandle)method).Name,
        _ => throw new NotModeledException("a damaged token"),
    };

    /// <summary>A class and all that it is derived from, <c>object</c> first. When the file with one of them is not there, that one is the first: what is above it nobody knows.</summary>
    internal static List<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType> Arguments)> FromTheRoot(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType> arguments)
    {
        var all = new List<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType> Arguments)>();
        // What is above its class is not known, and a struct does not say either which methods it has itself.
        if (assembly.IsMissing && CodeTypes.IsStruct(assembly, type)) throw new NotModeledException($"the methods of {assembly.NameOf(type)}, whose file is not there");
        for (;;)
        {
            all.Insert(0, (assembly, type, arguments));
            EntityHandle below = assembly.Metadata.GetTypeDefinition(type).BaseType;
            if (below.IsNil) return all;
            CilType declared = CilMethod.TypeAt(assembly, below, new CilContext(arguments, []));
            if (MissingLibrary.IsNobody(declared)) return all;
            CilType named = declared.Kind == CilTypeKind.Generic ? declared.Element! : declared;
            // The root is a type that a signature writes in its own way.
            if (named.Is(PrimitiveTypeCode.Object)) (assembly, type) = assembly.Library.Load("System.Private.CoreLib") is var core && core.TryFindType("System.Object", out TypeDefinitionHandle root) ? (core, root) : throw new NotModeledException("a damaged token");
            else (assembly, type) = named.Kind == CilTypeKind.Named ? named.Assembly!.Resolve(named.Handle) : throw new NotModeledException("a damaged token");
            arguments = declared.Arguments;
            // Only a damaged file has more.
            if (all.Count > 1000) throw new NotModeledException("a class that is derived from itself");
        }
    }
}
