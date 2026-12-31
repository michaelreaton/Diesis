// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

/// <summary>
/// Allocates large arrays and returns unused pages to the operating system.
/// </summary>
/// <remarks>
/// <para>
/// The node blocks and the intern table are read at random addresses — every hash-cons probe
/// reads a slot and then the node it names — and on a library they come to gigabytes. With 4 KB
/// pages nearly every such read also misses the translation cache. Linux backs memory with
/// 2 MB pages only where a program asks for them (<c>transparent_hugepage=madvise</c>, the
/// default on common distributions), and the garbage collector does not ask, so the array is
/// allocated on the pinned heap, where its address is fixed, and the 2 MB-aligned part of it is
/// advised with <c>madvise(MADV_HUGEPAGE)</c>. On the first 100,000 declarations of Mathlib
/// this took 9% off the checking time against pinned arrays without the advice.
/// </para>
/// <para>
/// Huge page advice preserves the contents of the managed array.
/// The range lies inside an array of <see cref="Allocate{T}(int)"/>. For the tables of a checker it goes
/// to the ends of the pages they begin and end in. Where the advice is unavailable — another operating
/// system, a C library without <c>madvise</c>, a kernel that refuses it — the arrays are
/// allocated as usual and nothing else differs.
/// </para>
/// </remarks>
internal static class LargePages
{
    private const long PageBytes = 2 * 1024 * 1024;
    private const int MadviseHugePage = 14;
    private const int MadviseDontNeed = 4;

    private static bool _unavailable = !OperatingSystem.IsLinux();

    [DllImport("libc", EntryPoint = "madvise")]
    private static extern int Madvise(nint address, nuint length, int advice);

    /// <summary>A zeroed array of the given length, advised for 2 MB pages when large enough.</summary>
    public static T[] Allocate<T>(int length) where T : unmanaged
        => Allocate<T>(length, zeroed: true);

    /// <summary>
    /// As <see cref="Allocate{T}(int)"/>, but the contents are unspecified: for a caller that
    /// writes every element before reading any.
    /// </summary>
    public static T[] AllocateUninitialized<T>(int length) where T : unmanaged
        => Allocate<T>(length, zeroed: false);

    private static T[] Allocate<T>(int length, bool zeroed) where T : unmanaged
    {
        long bytes = (long)length * Unsafe.SizeOf<T>();

        if (_unavailable || bytes < 2 * PageBytes)
            return zeroed ? new T[length] : GC.AllocateUninitializedArray<T>(length);

        T[] array = zeroed
            ? GC.AllocateArray<T>(length, pinned: true)
            : GC.AllocateUninitializedArray<T>(length, pinned: true);
        AdvisePinned(array, bytes);
        return array;
    }

    // The array is in the pinned heap and has more than two such pages.
    private static void AdvisePinned<T>(T[] array, long bytes) where T : unmanaged
    {
        long start = Marshal.UnsafeAddrOfPinnedArrayElement(array, 0);
        long from = (start + PageBytes - 1) & ~(PageBytes - 1);
        long to = (start + bytes) & ~(PageBytes - 1);
        try
        {
            if (Madvise((nint)from, (nuint)(to - from), MadviseHugePage) != 0) _unavailable = true;
        }
        catch (DllNotFoundException) { _unavailable = true; }
        catch (EntryPointNotFoundException) { _unavailable = true; }
    }

    /// <summary>A zeroed array of any length, for the tables and pools of a checker.</summary>
    /// <remarks>
    /// The collector allows its heap of large objects a budget that follows what survived there, and
    /// every array a worker made or grew was taken from it: all full collections of a run over
    /// Mathlib came from that. The loaded terms are in the pinned heap, so its budget is far larger,
    /// and these arrays hold no references and are given back by <see cref="Discard{T}"/>, so no
    /// collection is needed for them. Smaller ones stay in the young generation, where they are cheap.
    /// </remarks>
    internal static T[] NewArray<T>(int length) where T : unmanaged
    {
        if ((long)length * Unsafe.SizeOf<T>() < LargeObjectBytes) return new T[length];
        T[] array = GC.AllocateArray<T>(length, pinned: true);
        if (AdvisesTables) Advise(array);
        return array;
    }

    /// <summary>Whether <see cref="NewArray{T}"/> asks for 2 MB pages on this thread (<see cref="Advise{T}"/>).</summary>
    /// <remarks>
    /// <para>
    /// For the tables of a checker that will fill them over a large file. They are read at random
    /// places, and with small pages half of the misses of the translation cache came from them, and nearly
    /// every page took a fault of its own. A check of a small file touches little of such a table and would pay
    /// for clearing whole pages.
    /// </para>
    /// <para>
    /// It has to be asked as each table is made. The system gives a large page only where no small one is
    /// yet, and the next table begins with a header that is written at once.
    /// </para>
    /// </remarks>
    [field: ThreadStatic]
    internal static bool AdvisesTables { get; set; }

    /// <summary>Asks for 2 MB pages behind an array of <see cref="NewArray{T}"/> that nothing has touched yet.</summary>
    internal static void Advise<T>(T[] array) where T : unmanaged
    {
        // Every array of that size is pinned.
        long bytes = (long)array.Length * Unsafe.SizeOf<T>();
        if (_unavailable || bytes < LargeObjectBytes) return;
        // Tables lie side by side, so a page between two of them serves both. The advice changes nothing in a
        // page, whoever has it, and is refused only for what is no memory of the process.
        long start = Marshal.UnsafeAddrOfPinnedArrayElement(array, 0);
        long from = start & ~(PageBytes - 1);
        long to = (start + bytes + PageBytes - 1) & ~(PageBytes - 1);
        try
        {
            _ = Madvise((nint)from, (nuint)(to - from), MadviseHugePage);
        }
        catch (DllNotFoundException) { _unavailable = true; }
        catch (EntryPointNotFoundException) { _unavailable = true; }
    }

    /// <summary>As <c>Array.Resize</c>, for a stack or pool that may double while a declaration is deep.</summary>
    internal static void Resize<T>(ref T[] array, int length) where T : unmanaged
    {
        T[] next = NewArray<T>(length);
        Array.Copy(array, next, Math.Min(array.Length, length));
        array = next;
    }

    /// <summary>As <see cref="NewArray{T}"/>, for a caller that writes every element before reading it.</summary>
    internal static T[] NewUninitializedArray<T>(int length) where T : unmanaged
        => GC.AllocateUninitializedArray<T>(length, pinned: (long)length * Unsafe.SizeOf<T>() >= LargeObjectBytes);

    // One for the whole process. Never read or written, so no page of it is ever backed by memory.
    private static byte[]? _pinnedRoom;
    private const int PinnedRoomBytes = 512 * 1024 * 1024;
    // As many terms take that much themselves.
    internal const int TermsThatMakeRoom = PinnedRoomBytes / ExprArena.NodeBytes;

    /// <summary>
    /// Makes the collector allow the pinned heap of a run over a small file about what it allows it
    /// over a large one, by an array there that nothing touches.
    /// </summary>
    /// <remarks>
    /// What may be allocated before the next collection is a multiple of what the last one found
    /// alive. A large file has its terms there. With a small one little is alive, and a declaration
    /// that recurses deeply, whose pools double again and again, was stopped for collections that
    /// walk its whole stack. The room is a small part of the memory the process may use, and a
    /// process that can not have it does without.
    /// </remarks>
    internal static void EnsurePinnedRoom()
    {
        if (System.Threading.Volatile.Read(ref _pinnedRoom) is not null) return;
        long bytes = Math.Min(PinnedRoomBytes, GC.GetGCMemoryInfo().TotalAvailableMemoryBytes / 32);
        byte[] room;
        try { room = GC.AllocateUninitializedArray<byte>((int)bytes, pinned: true); }
        catch (OutOfMemoryException) { room = []; }
        // Where two threads get here together one of the two is dropped, untouched as well.
        System.Threading.Interlocked.CompareExchange(ref _pinnedRoom, room, null);
    }

    // From here on the collector takes an array into its heap of large objects.
    private const int LargeObjectBytes = 85_000;

    /// <summary>
    /// Returns to the system the memory behind an array nothing will read or write again,
    /// without waiting for a collection to find the array dead.
    /// </summary>
    /// <remarks>
    /// The contents are unspecified afterwards: on Linux the pages read as zero. The array
    /// stays an ordinary object, whose header and first partial page are never touched, and it
    /// is pinned while the pages go, so the collector cannot move another object under the
    /// range. Whoever calls this must hold the only use of the array, spans and references
    /// into it included. Where the advice is refused the array waits for a collection.
    /// </remarks>
    internal static void Discard<T>(T[] array) where T : unmanaged
        => DiscardRange(array, 0, array.Length, MinDeadBytes);

    /// <summary>As <see cref="Discard{T}"/>, for the whole pages inside a range of elements.</summary>
    internal static void DiscardRange<T>(T[] array, int start, int length) where T : unmanaged
        => DiscardRange(array, start, length, MinDiscardBytes);

    private static void DiscardRange<T>(T[] array, int start, int length, int minBytes) where T : unmanaged
    {
        ArgumentOutOfRangeException.ThrowIfNegative(start);
        ArgumentOutOfRangeException.ThrowIfNegative(length);
        ArgumentOutOfRangeException.ThrowIfGreaterThan((long)start + length, array.Length, nameof(length));
        if (!OperatingSystem.IsLinux() || (long)length * Unsafe.SizeOf<T>() < minBytes) return;

        using var pin = new PinnedGCHandle<T[]>(array);
        long page = Environment.SystemPageSize;
        long first = Marshal.UnsafeAddrOfPinnedArrayElement(array, 0);
        long from = (first + (long)start * Unsafe.SizeOf<T>() + page - 1) & ~(page - 1);
        long to = (first + ((long)start + length) * Unsafe.SizeOf<T>()) & ~(page - 1);
        if (to <= from) return;
        try
        {
            // A refusal leaves the pages to the collector, which is what happened before.
            _ = Madvise((nint)from, (nuint)(to - from), MadviseDontNeed);
        }
        catch (DllNotFoundException) { return; }
        catch (EntryPointNotFoundException) { return; }
    }

    /// <summary>
    /// Copies the first <paramref name="length"/> elements into a distinct target array.
    /// Releases each chunk of the source after copying it to limit peak memory.
    /// </summary>
    /// <remarks>The source range is unspecified afterwards, as <see cref="Discard{T}"/> says.</remarks>
    internal static void Move<T>(T[] source, T[] target, int targetStart, int length) where T : unmanaged
        => Move(source, 0, target, targetStart, length);

    /// <summary><see cref="Move{T}(T[], T[], int, int)"/> from a place in the source on.</summary>
    internal static void Move<T>(T[] source, int start, T[] target, int targetStart, int length) where T : unmanaged
    {
        // Check the entire move before discarding any part of the source.
        if (ReferenceEquals(source, target))
            throw new ArgumentException("The destination must be a different array.", nameof(target));
        ArgumentOutOfRangeException.ThrowIfNegative(targetStart);
        ArgumentOutOfRangeException.ThrowIfNegative(length);
        ArgumentOutOfRangeException.ThrowIfNegative(start);
        ArgumentOutOfRangeException.ThrowIfGreaterThan((long)start + length, source.Length, nameof(length));
        ArgumentOutOfRangeException.ThrowIfGreaterThan((long)targetStart + length, target.Length, nameof(length));
        int step = Math.Max(1, MoveBytes / Unsafe.SizeOf<T>());
        for (int done = 0; done < length;)
        {
            int part = Math.Min(step, length - done);
            Array.Copy(source, start + done, target, targetStart + done, part);
            DiscardRange(source, start + done, part);
            done += part;
        }
    }

    // Below this the call costs more than the memory is worth.
    internal const int MinDiscardBytes = 4 * 1024 * 1024;

    // An array nothing uses any more is in the large object heap from here on. Its pages would
    // otherwise stay until a full collection, and a run has only a few of those.
    internal const int MinDeadBytes = 128 * 1024;
    private const int MoveBytes = 32 * 1024 * 1024;
}

/// <summary>
/// Large arrays that a growing table has replaced, kept until no caller can still hold a
/// reference into one, and then given back to the system together.
/// </summary>
/// <remarks>
/// A span or reference taken before a table grew goes on reading the old array, and the value
/// kernel relies on that inside a declaration. So an array is only noted when it is replaced;
/// <see cref="Release"/> is for the places between declarations where none is in use.
/// </remarks>
internal sealed class RetiredArrays
{
    private readonly System.Collections.Generic.List<Retired> _arrays = [];

    internal int Count => _arrays.Count;

    internal void Add<T>(T[] array) where T : unmanaged
    {
        if ((long)array.Length * Unsafe.SizeOf<T>() >= LargePages.MinDeadBytes)
            _arrays.Add(new Retired<T>(array));
    }

    internal void Release()
    {
        if (_arrays.Count != 0) DiscardAll();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void DiscardAll()
    {
        foreach (Retired array in _arrays) array.Discard();
        _arrays.Clear();
    }

    private abstract class Retired
    {
        internal abstract void Discard();
    }

    private sealed class Retired<T>(T[] array) : Retired where T : unmanaged
    {
        internal override void Discard() => LargePages.Discard(array);
    }
}
