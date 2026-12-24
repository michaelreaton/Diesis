// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.CompilerServices;

namespace Diesis;

/// <summary>
/// Inlining that pays in the Arena's native build only. The jit compiles the enlarged methods anew
/// in every run, which costs more than it gains on all but the largest files.
/// </summary>
internal static class NativeCode
{
#if DIESIS_NATIVE
    public const MethodImplOptions Inline = MethodImplOptions.AggressiveInlining;
    public const MethodImplOptions InlineOnlyThere = MethodImplOptions.AggressiveInlining;
#else
    public const MethodImplOptions Inline = 0;
    public const MethodImplOptions InlineOnlyThere = MethodImplOptions.NoInlining;
#endif
}
