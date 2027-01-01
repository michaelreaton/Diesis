// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.InteropServices;

namespace Diesis.Samples.Memory;

/// <summary>Handles of the runtime, and memory of the system, which no collector takes away.</summary>
internal static unsafe class Handles
{
    public static int Weak(Node it) { var weak = new WeakReference<Node>(it); return weak.TryGetTarget(out Node? there) && ReferenceEquals(there, it) ? 1 : 2; }

    public static object? WeakTarget(Node it) { var weak = new WeakReference(it); object? there = weak.Target; GC.KeepAlive(it); return there; }

    public static int WeakOther(Node it, Node other) { var weak = new WeakReference<Node>(it); weak.SetTarget(other); GC.KeepAlive(it); return weak.TryGetTarget(out Node? there) ? there.Number : -1; }

    public static bool WeakOfNothing() => new WeakReference(null).IsAlive;

    public static (bool, bool, object?) Strong(Node? it) { GCHandle handle = GCHandle.Alloc(it); bool isThere = handle.IsAllocated; object? target = handle.Target; handle.Free(); return (isThere, handle.IsAllocated, target); }

    public static object? OtherTarget(Node it, Node other) { GCHandle handle = GCHandle.Alloc(it); try { handle.Target = other; return handle.Target; } finally { handle.Free(); } }

    public static object? ByNumber(Node it) { GCHandle handle = GCHandle.Alloc(it); nint number = GCHandle.ToIntPtr(handle); object? there = GCHandle.FromIntPtr(number).Target; handle.Free(); return there; }

    public static int Freed() { GCHandle handle = default; try { handle.Free(); return 1; } catch (InvalidOperationException) { return -1; } }

    /// <summary>Only what has no references in it can stay at one place.</summary>
    public static int PinnedOf(bool isText) { object it = isText ? "ab" : new Node[1]; try { GCHandle handle = GCHandle.Alloc(it, GCHandleType.Pinned); handle.Free(); return 1; } catch (ArgumentException) { return -1; } }

    public static int OfHGlobal(int n, int value)
    {
        nint block = Marshal.AllocHGlobal(16);
        try { Marshal.WriteInt32(block, n & 12, value); return Marshal.ReadInt32(block, n & 12); }
        finally { Marshal.FreeHGlobal(block); }
    }

    public static long Summed(int n)
    {
        int count = n & 7;
        int* block = (int*)NativeMemory.Alloc((nuint)count, sizeof(int));
        for (int i = 0; i < count; i++) block[i] = i * n;
        long sum = 0;
        for (int i = 0; i < count; i++) sum += block[i];
        NativeMemory.Free(block);
        return sum;
    }

    public static int Zeros(int n)
    {
        byte* block = (byte*)NativeMemory.AllocZeroed(8);
        block[n & 7] = (byte)n;
        int first = block[0] + block[7];
        NativeMemory.Free(block);
        return first;
    }

    public static int Longer(int n)
    {
        int* block = (int*)NativeMemory.Alloc(4);
        *block = n;
        block = (int*)NativeMemory.Realloc(block, 8);
        block[1] = 1;
        int sum = block[0] + block[1];
        NativeMemory.Free(block);
        return sum;
    }

    public static bool Aligned(int n)
    {
        void* block = NativeMemory.AlignedAlloc(16, 64);
        *(int*)block = n;
        bool isSame = *(int*)block == n && ((nuint)block & 63) == 0;
        NativeMemory.AlignedFree(block);
        return isSame;
    }

    public static void FreeNothing() { NativeMemory.Free(null); Marshal.FreeHGlobal(0); }

    public static byte[] Filled(byte value) { void* block = NativeMemory.Alloc(3); NativeMemory.Fill(block, 3, value); byte[] all = new ReadOnlySpan<byte>(block, 3).ToArray(); NativeMemory.Free(block); return all; }
}
