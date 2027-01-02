// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Samples.Borrowed;

/// <summary>The library that refers to this one has a hidden class with the same name, and it goes on to another number.</summary>
internal static class Spare
{
    internal static int After(int given)
    {
        while (given % 3 != 0) given++;
        return given;
    }
}
