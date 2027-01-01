// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace System.Collections;

/// <summary>.NET has a hidden class with this name, and many libraries have a copy of it. This one also takes numbers that are no primes, as 25.</summary>
internal static class HashHelpers
{
    internal static int GetPrime(int min)
    {
        while (min % 2 == 0 || min % 3 == 0) min++;
        return min;
    }
}
