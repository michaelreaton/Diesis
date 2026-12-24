// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System.Numerics;
using Xunit;

namespace Diesis.Tests;

public sealed class InternFingerprintTests
{
    [Fact]
    public void A_shared_fingerprint_does_not_merge_different_natural_numbers()
    {
        var store = new ValueStore();
        // The second word equals the running CRC, so the state after
        // both words is zero for each input. The low words differ.
        static ulong Literal(uint low)
        {
            uint seed = unchecked((uint)ValKind.LitNatSmall * 0x9E3779B1u);
            uint high = BitOperations.Crc32C(seed, low);
            Assert.Equal(0u, BitOperations.Crc32C(high, high));
            return ((ulong)high << 32) | low;
        }

        ulong first = Literal(1);
        ulong second = Literal(2);
        uint a = store.MkNatSmall(first);
        uint b = store.MkNatSmall(second);
        Assert.NotEqual(a, b);
        Assert.Equal(a, store.MkNatSmall(first));
        Assert.Equal(b, store.MkNatSmall(second));
    }
}
#endif
