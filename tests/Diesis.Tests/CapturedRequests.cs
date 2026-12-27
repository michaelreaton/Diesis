// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_GRAPH
namespace Diesis.Tests;

/// <summary>
/// The store has a method that finds or adds a captured key and another that only looks for it. The tests
/// name the one they want by an argument.
/// </summary>
internal static class CapturedRequests
{
    internal static int FindOrAddCaptured(this ValueStore store, uint expr, uint env, ulong support, bool create)
        => create ? store.FindOrAddCaptured(expr, env, support) : store.FindOrAddCapturedOneByOne(expr, env, support, create: false);
}
#endif
