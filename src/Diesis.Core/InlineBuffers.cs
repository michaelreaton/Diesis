// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.CompilerServices;

namespace Diesis;

// Fixed scratch buffers that live in the caller's frame, used where a method with a loop
// needs a short span. The JIT cannot enter a method at its quick tier when that method has
// both a loop and `stackalloc`: on-stack replacement does not support `localloc`, so the
// whole method is compiled with full optimization on its first call, and a short run pays
// for optimizing code it executes a few times. A local of one of these types is an ordinary
// frame slot. It is zeroed like `stackalloc` memory, because the compiler emits
// `.locals init` for every method here, and a slice of it has the same lifetime rules as a
// `stackalloc` span. Each use keeps the bound that guarded the `stackalloc` it replaces.

[InlineArray(4)]
internal struct Inline4<T>
{
    private T _first;
}

[InlineArray(16)]
internal struct Inline16<T>
{
    private T _first;
}

[InlineArray(32)]
internal struct Inline32<T>
{
    private T _first;
}

[InlineArray(64)]
internal struct Inline64<T>
{
    private T _first;
}

[InlineArray(128)]
internal struct Inline128<T>
{
    private T _first;
}
