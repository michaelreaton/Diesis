using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

/// <summary>
/// Allocates the arena's large arrays where the kernel can back them with 2 MB pages.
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
/// It cannot change an answer. The array is a fresh, zeroed managed array like any other; the
/// advice tells the kernel how to back the pages and never touches their contents; and the
/// range advised lies inside the array. Where the advice is unavailable — another operating
/// system, a C library without <c>madvise</c>, a kernel that refuses it — the arrays are
/// allocated as usual and nothing else differs.
/// </para>
/// </remarks>
internal static class LargePages
{
    private const long PageBytes = 2 * 1024 * 1024;
    private const int MadviseHugePage = 14;

    private static bool _unavailable = !OperatingSystem.IsLinux();

    [DllImport("libc", EntryPoint = "madvise")]
    private static extern int Madvise(nint address, nuint length, int advice);

    /// <summary>A zeroed array of the given length, advised for 2 MB pages when large enough.</summary>
    public static T[] Allocate<T>(int length) where T : unmanaged
#if DIESIS_V5
        => Allocate<T>(length, zeroed: true);

    /// <summary>
    /// As <see cref="Allocate{T}(int)"/>, but the contents are unspecified: for a caller that
    /// writes every element before reading any.
    /// </summary>
    public static T[] AllocateUninitialized<T>(int length) where T : unmanaged
        => Allocate<T>(length, zeroed: false);

    private static T[] Allocate<T>(int length, bool zeroed) where T : unmanaged
#endif
    {
        long bytes = (long)length * Unsafe.SizeOf<T>();

#if DIESIS_V5
        if (_unavailable || bytes < 2 * PageBytes)
            return zeroed ? new T[length] : GC.AllocateUninitializedArray<T>(length);

        T[] array = zeroed
            ? GC.AllocateArray<T>(length, pinned: true)
            : GC.AllocateUninitializedArray<T>(length, pinned: true);
#else
        // Below two pages the aligned interior may be empty, and the pinned heap is not worth it.
        if (_unavailable || bytes < 2 * PageBytes) return new T[length];

        T[] array = GC.AllocateArray<T>(length, pinned: true);
#endif
        long start = Marshal.UnsafeAddrOfPinnedArrayElement(array, 0);
        long from = (start + PageBytes - 1) & ~(PageBytes - 1);
        long to = (start + bytes) & ~(PageBytes - 1);
        try
        {
            if (Madvise((nint)from, (nuint)(to - from), MadviseHugePage) != 0) _unavailable = true;
        }
        catch (DllNotFoundException) { _unavailable = true; }
        catch (EntryPointNotFoundException) { _unavailable = true; }

        return array;
    }
}
