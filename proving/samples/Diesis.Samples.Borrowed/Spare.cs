// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Diesis.Samples.Elsewhere;

namespace Diesis.Samples.Borrowed;

/// <summary>The library that this one refers to has a hidden class with the same name, and the two do not do the same.</summary>
internal static class Spare
{
    internal static int After(int given)
    {
        while (given % 5 != 0) given++;
        return given;
    }

    internal static int OfBoth(int given) => (100 * After(given & 63)) + Tools.SpareAfter(given & 63);
}
