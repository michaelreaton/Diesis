// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Runtime.InteropServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>The list of what .NET asks outside of all code that can be read.</summary>
public class SurroundingsTests
{
    /// <summary>What only one of the two versions of .NET has.</summary>
    private static readonly string[] s_onlyIn10 =
        [
            "CloseHandle", "CreateEventExW", "Interop.Kernel32.GetMessage", "ReleaseMutex", "ResetEvent", "SetEvent", "SystemNative_Dup", "SystemNative_GetFileSystemType", "SystemNative_TryGetUInt32OSThreadId",
        ];

    private static readonly string[] s_onlyIn11 =
        [
            "SystemNative_FileSystemSupportsLocking", "SystemNative_FreeLibrary", "SystemNative_GetPlatformSIGSTOP", "SystemNative_GetProcAddress", "SystemNative_GetSid",
            "SystemNative_IsAtomicNonInheritablePipeCreationSupported", "SystemNative_LoadLibrary", "SystemNative_LowLevelCrossProcessMutex_Acquire", "SystemNative_LowLevelCrossProcessMutex_Destroy",
            "SystemNative_LowLevelCrossProcessMutex_GetOwnerProcessAndThreadId", "SystemNative_LowLevelCrossProcessMutex_Init", "SystemNative_LowLevelCrossProcessMutex_IsAbandoned",
            "SystemNative_LowLevelCrossProcessMutex_Release", "SystemNative_LowLevelCrossProcessMutex_SetAbandoned", "SystemNative_LowLevelCrossProcessMutex_SetOwnerProcessAndThreadId",
            "SystemNative_LowLevelCrossProcessMutex_Size", "SystemNative_LowLevelFutex_WaitOnAddress", "SystemNative_LowLevelFutex_WaitOnAddressTimeout", "SystemNative_LowLevelFutex_WakeByAddressSingle",
            "SystemNative_LowLevelMonitor_TimedWait", "SystemNative_MkDirAt", "SystemNative_OpenAt", "SystemNative_ReadFromNonblocking", "SystemNative_ReadV", "SystemNative_UnlinkAt", "SystemNative_WriteToNonblocking",
            "SystemNative_WriteV", "ThreadNative_ClearWaitSleepJoinState", "ThreadNative_SetWaitSleepJoinState",
        ];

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

    /// <summary>A function of the system says for each address what it does there. One too few would be an address that it writes to, and the model would not know it.</summary>
    [Fact]
    public void Each_address_that_a_function_is_given_has_a_word()
    {
        if (!OperatingSystem.IsLinux()) return;
        int count = 0;
        foreach (string file in Directory.EnumerateFiles(Path.GetDirectoryName(typeof(object).Assembly.Location)!, "System*.dll"))
        {
            using (var reader = new PEReader(File.OpenRead(file))) if (!reader.HasMetadata) continue;
            foreach (MethodInfo method in Assembly.Load(Path.GetFileNameWithoutExtension(file)).GetTypes().SelectMany(static t => t.GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly)))
            {
                if (method.GetCustomAttribute<DllImportAttribute>() is not { EntryPoint: { } name } || Surroundings.OfFunction(name) is not { Effect: Surroundings.Effect.Number or Surroundings.Effect.Nothing } entry) continue;
                string[] words = entry.Pointers.Split(' ', StringSplitOptions.RemoveEmptyEntries);
                ParameterInfo[] parameters = method.GetParameters();
                int addresses = parameters.Count(static p => p.ParameterType.IsPointer || p.ParameterType.IsFunctionPointer);
                // The list is for the newest version, and a function has got another parameter since the one before.
                Assert.True(Environment.Version.Major >= 11 ? words.Length == addresses : words.Length >= addresses, $"{name} has {addresses} addresses and {words.Length} words");
                Assert.All(words, w => Assert.True(w is "reads" or "one" or "two" or "calls" || parameters[int.Parse(w.AsSpan("into:".Length), CultureInfo.InvariantCulture)].ParameterType is { IsPointer: false } number && number == typeof(int) | number == typeof(uint), $"{name}: {w}"));
                count++;
            }
        }
        Assert.InRange(count, 200, int.MaxValue);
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
