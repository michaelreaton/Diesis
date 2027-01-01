// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>The list of what .NET asks outside of all code that can be read.</summary>
public class SurroundingsTests
{
    /// <summary>What only one of the two versions of .NET has.</summary>
    private static readonly string[]
        s_onlyIn10 = ["CloseHandle", "CreateEventExW", "Interop.Kernel32.GetMessage", "ReleaseMutex", "ResetEvent", "SetEvent", "SystemNative_TryGetUInt32OSThreadId"],
        s_onlyIn11 = ["SystemNative_GetSid", "SystemNative_LowLevelFutex_WakeByAddressSingle", "ThreadNative_ClearWaitSleepJoinState", "ThreadNative_SetWaitSleepJoinState"];

    /// <summary>A name that .NET does not have any more would say nothing, and nobody would see it.</summary>
    [Fact]
    public void Each_name_in_the_list_is_one_of_NET()
    {
        // .NET for another system asks other functions.
        if (!OperatingSystem.IsLinux()) return;
        (HashSet<string> functions, HashSet<string> methods) = NamesOfDotnet();
        string[] others = Environment.Version.Major >= 11 ? s_onlyIn10 : s_onlyIn11;
        string[] missing = [.. Surroundings.Functions.Where(n => !functions.Contains(n)), .. Surroundings.Methods.Concat(Surroundings.CallersByAddress).Where(n => !methods.Contains(n))];
        Assert.Equal(others.Order(StringComparer.Ordinal), missing.Order(StringComparer.Ordinal));
    }

    /// <summary>The functions without code by the names that they have outside, or else by their own, and the methods with code.</summary>
    private static (HashSet<string> Functions, HashSet<string> Methods) NamesOfDotnet()
    {
        (HashSet<string> functions, HashSet<string> methods) = ([], []);
        foreach (string file in Directory.EnumerateFiles(Path.GetDirectoryName(typeof(object).Assembly.Location)!, "System*.dll"))
        {
            using var reader = new PEReader(File.OpenRead(file));
            if (!reader.HasMetadata) continue;
            MetadataReader metadata = reader.GetMetadataReader();
            foreach (MethodDefinition method in metadata.MethodDefinitions.Select(metadata.GetMethodDefinition))
            {
                string name = $"{NameOf(metadata, method.GetDeclaringType())}.{metadata.GetString(method.Name)}";
                if (method.RelativeVirtualAddress != 0) methods.Add(name);
                else functions.Add(method.Attributes.HasFlag(MethodAttributes.PinvokeImpl) ? metadata.GetString(method.GetImport().Name) : name);
            }
        }
        return (functions, methods);
    }

    private static string NameOf(MetadataReader metadata, TypeDefinitionHandle handle)
    {
        TypeDefinition type = metadata.GetTypeDefinition(handle);
        string name = metadata.GetString(type.Name);
        return type.GetDeclaringType() is { IsNil: false } outer ? $"{NameOf(metadata, outer)}.{name}" : type.Namespace.IsNil ? name : $"{metadata.GetString(type.Namespace)}.{name}";
    }
}
