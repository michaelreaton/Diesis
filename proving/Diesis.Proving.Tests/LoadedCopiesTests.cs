// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Runtime.Loader;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>That nobody unloads a copy of an assembly, and why, is said at <see cref="LoadedCopies"/>.</summary>
[Collection(CompilationGroup.Name)]
public class LoadedCopiesTests
{
    /// <summary>A place for copies can be collected where it is kept too. Then nobody unloads it.</summary>
    [Theory]
    [InlineData("Diesis.Proving", "Copy..ctor")]
    [InlineData("Diesis.Proving.Tests", "LoadedCopies.New")]
    public void No_copy_of_an_assembly_is_unloaded(string assembly, string kept)
        => Assert.Equal([kept], WaysToUnload(Path.Combine(AppContext.BaseDirectory, assembly + ".dll")).Where(static way => !IsWritten(way.Type)).Select(static way => way.Type + "." + way.Method));

    [Fact]
    public void Each_way_to_unload_a_copy_is_seen()
        => Assert.Equal([".ctor", "Hands", "Maybe", "Unloads", "Yes"], WaysToUnload(typeof(Ways).Assembly.Location).Where(static way => IsWritten(way.Type)).Select(static way => way.Method).Order(StringComparer.Ordinal));

    /// <summary>The copy of an old test stays, and .NET compiles what is called in it, also when the file has code that was compiled before.</summary>
    [Fact]
    public void The_copy_in_which_an_old_test_ran_is_kept()
    {
        int before = Copies().Length;
        Assert.Equal(ClaimStatus.Proved, WatchedTestTests.Run("SignThroughHelpers").Status);
        for (int i = 0; i < 3; i++)
        {
            GC.Collect();
            GC.WaitForPendingFinalizers();
        }
        AssemblyLoadContext[] after = Copies();
        Assert.Equal(before + 1, after.Length);
        Assert.All(after, static copy => Assert.True(copy.IsCollectible));

        static AssemblyLoadContext[] Copies() => [.. AssemblyLoadContext.All.Where(static c => c.Name == "The old test")];
    }

    private static bool IsWritten(string type) => type is nameof(Ways) or nameof(Ways.GoesByItself);

    /// <summary>What no other method here may do. Nobody calls these.</summary>
    internal static class Ways
    {
        public static void Unloads(AssemblyLoadContext context) => context.Unload();
        public static Action Hands(AssemblyLoadContext context) => context.Unload;
        public static AssemblyLoadContext Yes() => new("a copy", isCollectible: true);
        public static AssemblyLoadContext Maybe(bool isCollectible) => new("a copy", isCollectible);
        public static AssemblyLoadContext No() => new("a copy");

        internal sealed class GoesByItself() : AssemblyLoadContext(isCollectible: true);
    }

    /// <summary>The methods of an assembly that unload one, or that make a place from which .NET unloads it by itself when nobody uses it any more.</summary>
    private static List<(string Type, string Method)> WaysToUnload(string path)
    {
        using var file = new PEReader(File.OpenRead(path));
        MetadataReader reader = file.GetMetadataReader();
        var found = new List<(string Type, string Method)>();
        foreach (MethodDefinition method in reader.MethodDefinitions.Select(reader.GetMethodDefinition))
        {
            if (method.RelativeVirtualAddress == 0) continue;
            string type = reader.GetString(reader.GetTypeDefinition(method.GetDeclaringType()).Name), name = reader.GetString(method.Name);
            List<CilInstruction> code = CilCode.Read(file.GetMethodBody(method.RelativeVirtualAddress).GetILReader(), name);
            for (int i = 0; i < code.Count; i++)
            {
                if (code[i].Operation is not (ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Ldftn or ILOpCode.Ldvirtftn)) continue;
                EntityHandle named = MetadataTokens.EntityHandle((int)code[i].Operand);
                if (named.Kind != HandleKind.MemberReference) continue;
                MemberReference member = reader.GetMemberReference((MemberReferenceHandle)named);
                if (member.Parent.Kind != HandleKind.TypeReference) continue;
                if (reader.GetString(reader.GetTypeReference((TypeReferenceHandle)member.Parent).Name) != nameof(AssemblyLoadContext)) continue;

                // Of the constructors, only one that ends with a bool can make such a place. Without an argument C# writes a zero.
                bool isOne = reader.GetString(member.Name) switch
                {
                    nameof(AssemblyLoadContext.Unload) => true,
                    ".ctor" => reader.GetBlobBytes(member.Signature)[^1] == (byte)SignatureTypeCode.Boolean && code[i - 1].Operation != ILOpCode.Ldc_i4_0,
                    _ => false,
                };
                if (isOne) found.Add((type, name));
            }
        }
        return found;
    }
}
