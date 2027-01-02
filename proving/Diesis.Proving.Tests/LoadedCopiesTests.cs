// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Runs alone. It counts the places for copies of assemblies in this process, or sets a variable that every program gets that is started here.</summary>
[CollectionDefinition(Name, DisableParallelization = true)]
public sealed class WholeProcessGroup
{
    public const string Name = "the whole process (not parallel)";
}

/// <summary>That nobody unloads a copy of an assembly, and why, is said at <see cref="LoadedCopies"/>.</summary>
[Collection(WholeProcessGroup.Name)]
public class LoadedCopiesTests
{
    /// <summary>A place for copies can be collected where it is kept too. Then nobody unloads it. The package makes none.</summary>
    [Theory]
    [InlineData("Diesis.Proving")]
    [InlineData("Diesis.Proving.Tests", "LoadedCopies.New")]
    public void No_copy_of_an_assembly_is_unloaded(string assembly, params string[] kept)
        => Assert.Equal(kept, WaysToUnload(Path.Combine(AppContext.BaseDirectory, assembly + ".dll")).Where(static way => !IsWritten(way.Type)).Select(static way => way.Type + "." + way.Method));

    [Fact]
    public void Each_way_to_unload_a_copy_is_seen()
        => Assert.Equal([".ctor", "Hands", "Maybe", "Unloads", "When", "Yes"], WaysToUnload(typeof(Ways).Assembly.Location).Where(static way => IsWritten(way.Type)).Select(static way => way.Method).Order(StringComparer.Ordinal));

    /// <summary>An old test that runs once more has a process of its own. Nothing of it stays here.</summary>
    [Fact]
    public void No_copy_is_made_for_an_old_test()
    {
        AssemblyLoadContext[] before = [.. AssemblyLoadContext.All];
        Assert.Equal(ClaimStatus.Proved, WatchedTestTests.Run("SignThroughHelpers").Status);
        Assert.Empty(AssemblyLoadContext.All.Except(before));
    }

    /// <summary>A program that somebody else wants to have loaded everywhere would run before the old test, and nobody could tell what it has called.</summary>
    [Theory]
    [InlineData("DOTNET_STARTUP_HOOKS", "/there/is/no.dll")]
    [InlineData("DOTNET_ReadyToRun", "1")]
    [InlineData("DOTNET_TieredCompilation", "0")]
    public void A_setting_of_others_does_not_reach_an_old_test(string name, string value)
    {
        string? before = Environment.GetEnvironmentVariable(name);
        Environment.SetEnvironmentVariable(name, value);
        try
        {
            Assert.Equal(ClaimStatus.Proved, WatchedTestTests.Run("SignThroughHelpers").Status);
            Assert.Equal(["Diesis.Samples.Integers.Midpoint(int, int)"], CodeProofsTests.LeftOut(WatchedTestTests.Run("SignAndName")));
        }
        finally
        {
            Environment.SetEnvironmentVariable(name, before);
        }
    }

    [Fact]
    public void A_copy_that_a_test_has_made_is_kept()
    {
        string name = Guid.NewGuid().ToString();
        Make(name);
        Collect();
        Assert.True(Assert.Single(Named(name)).IsCollectible);

        // In a method of its own, so that no variable here holds it.
        [MethodImpl(MethodImplOptions.NoInlining)]
        static void Make(string name) => LoadedCopies.New(name);
    }

    private static AssemblyLoadContext[] Named(string name) => [.. AssemblyLoadContext.All.Where(c => c.Name == name)];

    private static void Collect()
    {
        for (int i = 0; i < 3; i++)
        {
            GC.Collect();
            GC.WaitForPendingFinalizers();
        }
    }

    private static bool IsWritten(string type) => type is nameof(Ways) or nameof(Ways.GoesByItself);

    /// <summary>What no other method here may do. Nobody calls these.</summary>
    internal static class Ways
    {
        public static void Unloads(AssemblyLoadContext context) => context.Unload();
        public static Action Hands(AssemblyLoadContext context) => context.Unload;
        public static AssemblyLoadContext Yes() => new("a copy", isCollectible: true);
        public static AssemblyLoadContext Maybe(bool isCollectible) => new("a copy", isCollectible);
        public static AssemblyLoadContext When(string? name) => new("a copy", name is not null && name.Length > 3);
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

                // Of the constructors, only one that ends with a bool can make such a place. Without an argument C# writes a zero, and nothing else leads to the call.
                bool isOne = reader.GetString(member.Name) switch
                {
                    nameof(AssemblyLoadContext.Unload) => true,
                    ".ctor" => reader.GetBlobBytes(member.Signature)[^1] == (byte)SignatureTypeCode.Boolean && (code[i - 1].Operation != ILOpCode.Ldc_i4_0 || code.Any(c => c.IsBranch && c.Operand == code[i].Offset)),
                    _ => false,
                };
                if (isOne) found.Add((type, name));
            }
        }
        return found;
    }
}
