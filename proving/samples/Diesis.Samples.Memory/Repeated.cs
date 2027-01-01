// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Samples.Memory;

/// <summary>Each of these calls the next one three times. They are all short enough to stand in the place of their calls, and the first one would have tens of thousands of instructions then.</summary>
internal static class Repeated
{
    public static int Counts(int n) => A(A(A(n)));
    private static int A(int n) => B(B(B(n)));
    private static int B(int n) => C(C(C(n)));
    private static int C(int n) => D(D(D(n)));
    private static int D(int n) => E(E(E(n)));
    private static int E(int n) => F(F(F(n)));
    private static int F(int n) => G(G(G(n)));
    private static int G(int n) => H(H(H(n)));
    private static int H(int n) => unchecked((n * 5) + 1);
}
