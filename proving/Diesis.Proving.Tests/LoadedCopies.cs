// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Concurrent;
using System.Runtime.Loader;

namespace Diesis.Proving.Tests;

/// <summary>
/// Where the tests load an assembly once more. Such a copy stays until the process ends. .NET 10 and 11 can crash when one is unloaded while another test throws an exception in a copy of its own
/// (dotnet/runtime#140074). The whole run ends with it, and nothing says which test it was.
/// </summary>
internal static class LoadedCopies
{
    private static readonly ConcurrentBag<AssemblyLoadContext> s_kept = [];

    /// <summary>A place for copies. .NET compiles their methods when they are called, all at once and as well as it can, as it does in one that is unloaded later.</summary>
    public static AssemblyLoadContext New(string? name)
    {
        var context = new AssemblyLoadContext(name, isCollectible: true);
        s_kept.Add(context);
        return context;
    }
}
