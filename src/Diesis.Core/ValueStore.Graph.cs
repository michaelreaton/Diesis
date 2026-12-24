// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_GRAPH
using System;
#if DIESIS_V5
using System.Numerics;
#endif
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
#if DIESIS_V5
using System.Runtime.Intrinsics;
#endif

namespace Diesis;

internal sealed partial class ValueStore
{
    // An unreduced closure is a node of the source DAG paired with its captures.
    // The children are implicit: follow the source edges in that environment.
    // Forcing may erase arguments. It can fill ValuePlusOne, never CheckedType.
    internal struct Closure
    {
        internal uint Expr, Env, Sub;
        internal uint ValuePlusOne, CheckedType;
        internal int MaxOrder;
        internal uint Parameters;
#if DIESIS_V4
        internal int Previous;
#endif
    }

    internal Closure[] Graph;
    private int[] _graphIndex;
    private readonly int[] _recentClosure;
    private int _graphCount;
    internal int GraphCount => _graphCount;

#if DIESIS_V5
    // The node that an exact expression and environment resolved to under
    // the empty substitution. Within one epoch environments are append-only
    // and a node is never removed, so the handle stays one that DemandNode
    // may return for the pair. Every reset advances the epoch.
    internal struct ExactClosure
    {
        internal uint Expr, Env, Epoch;
        internal int Closure;
    }

    private ExactClosure[] _exactClosures = [];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ExactClosureHash(uint expr, uint env)
    {
        return unchecked(expr + env * 0x9E3779B1u);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref ExactClosure ExactClosureSlot(ExprId expr, uint env)
    {
        ExactClosure[] slots = _exactClosures;
        return ref Unsafe.Add(
            ref MemoryMarshal.GetArrayDataReference(slots),
            (nint)(ExactClosureHash(expr.Value, env) & (uint)(slots.Length - 1)));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int ExactClosureFor(ExprId expr, uint env)
    {
        ref readonly ExactClosure slot = ref ExactClosureSlot(expr, env);
        return slot.Expr == expr.Value && slot.Env == env && slot.Epoch == _epoch ? slot.Closure : 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void RememberExactClosure(ExprId expr, uint env, int closure)
    {
        ExactClosureSlot(expr, env) =
            new ExactClosure { Expr = expr.Value, Env = env, Epoch = _epoch, Closure = closure };
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ClosureHash(uint expr, uint env, uint sub)
    {
        // Related syntax often has consecutive ids. Offset a run by its
        // environment and substitution to keep those probes close together.
        // The product keeps a value that stands in both words from cancelling.
        return unchecked(expr + BitOperations.Crc32C(env * 0x85EBCA77u, sub));
    }
#endif

#if DIESIS_V5
    // A value id fits in the low 31 bits. An environment id is an array
    // index and cannot have its high bit set. When the substitution is
    // empty and the expression reads at most two bindings, Env and Sub
    // can hold their exact values. A single binding occupies both words.
    // The tag keeps this key disjoint from the ordinary (env, sub) form.
    internal const uint CaptureTag = 1u << 31;
#endif

#if DIESIS_V5
    // Any other loaded term is keyed by the values of all its captures. They
    // lie in this pool in variable order behind their fingerprint, and Env is
    // the tagged index of that word. Sub is the bare tag, which no other key
    // form has: the second value of a pair and an ordinary substitution both
    // leave it clear. Expr is the shape and fixes the number of values. A key
    // never changes, so an entry stays exact until the graph and this pool
    // reset together.
    private uint[] _captures = new uint[4096];
    private int _captureCount;

    // The checker that numbers the shapes of the loaded terms. It names itself
    // before every declaration and direct request. A scratch store has none,
    // and a function there keeps its own term.
    internal ValueChecker? Shapes;

    // A support has one bit for each value.
    private const int MaxCaptures = 64;

    // Room behind the count: the hash, all values, and the rest of a block
    // that a comparison reads past the last one.
    private const int CaptureRoom = MaxCaptures + 1 + 8;

    // The values in the key of a node whose Sub is the bare tag, in variable order.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref uint CapturedValues(uint env)
        => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_captures), (nint)(env & ~CaptureTag) + 1);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowCaptures(int used)
    {
        // The words before that include a staged key.
        long required = (long)used + CaptureRoom + 1;
        if (required > Array.MaxLength) throw StoreFull("closure captures", Array.MaxLength);
        uint[] old = _captures;
        _captures = GrownPrefix(old, NextPoolCapacity(old.Length, (int)required), used);
        _retired.Add(old);
    }

    // Where the lanes of a block go that a set of eight picks: first those of
    // ascending positions, then the same for a block that is stored backwards.
    // Lanes behind the picked ones hold anything.
    private static readonly ulong[] PickedLanes = MakePickedLanes();
    private readonly ulong[] _pickedLanes = PickedLanes;

    private static ulong[] MakePickedLanes()
    {
        var lanes = new ulong[512];
        for (int set = 0; set < 256; set++)
        {
            int next = 0;
            for (int i = 0; i < 8; i++)
            {
                if ((set >> i & 1) == 0) continue;
                lanes[set] |= (ulong)i << next;
                lanes[256 + set] |= (ulong)(7 - i) << next;
                next += 8;
            }
        }
        return lanes;
    }

    private static bool PicksBlocks
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => System.Runtime.Intrinsics.X86.Avx2.IsSupported && System.Runtime.Intrinsics.X86.Bmi2.X64.IsSupported;
    }

    // Writes the picked words of a block to the front of the target, which has
    // room for a whole block.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void PickBlock(ref uint block, ref ulong lanes, uint set, ref uint target)
        => System.Runtime.Intrinsics.X86.Avx2.PermuteVar8x32(
            Vector256.LoadUnsafe(ref block),
            System.Runtime.Intrinsics.X86.Avx2.ConvertToVector256Int32(
                Vector128.CreateScalarUnsafe(Unsafe.Add(ref lanes, (nint)set)).AsByte()).AsUInt32()).StoreUnsafe(ref target);

    // The hash of the words before the end, two at a time. An odd one out is
    // followed by a zero.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint WordsHash(uint seed, ref uint first, ref uint end)
    {
        end = 0;
        if (!System.Runtime.Intrinsics.X86.Sse42.X64.IsSupported)
        {
            do
            {
                seed = BitOperations.Crc32C(seed, first | ((ulong)Unsafe.Add(ref first, 1) << 32));
                first = ref Unsafe.Add(ref first, 2);
            } while (Unsafe.IsAddressLessThan(ref first, ref end));
            return seed;
        }
        ulong hash = seed;
        do
        {
            hash = System.Runtime.Intrinsics.X86.Sse42.X64.Crc32(hash, Unsafe.As<uint, ulong>(ref first));
            first = ref Unsafe.Add(ref first, 2);
        } while (Unsafe.IsAddressLessThan(ref first, ref end));
        return (uint)hash;
    }

    // The node of a shape under the values that the environment gives to the
    // support, in ascending order. The support is not empty. Zero means it
    // does not exist and was not to be made, and a negative answer that the
    // environment lacks a value.
    //
    // The values are staged behind the published keys. Nothing refers to them
    // before a new node moves the count, and everything that can throw comes
    // before the first published write. There is always room for the largest
    // key, because a key is only published once there is room for the next.
    //
    // A view keeps a block of room before each of its halves, so the block that
    // ends at any of its values lies in the buffer.
    internal int FindOrAddCaptured(uint expr, uint env, ulong support, bool create)
    {
        if (env != _flat.EnvId)
        {
            if (Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)env).IsFrame) goto Other;
            SyncFlatEnv(env);
            if (env != _flat.EnvId) goto Other;
        }
        if (!PicksBlocks) goto Other;
        // Nothing is held over the calls above, so the two places stay in registers.
        ref uint staged = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_captures), (nint)_captureCount + 1);
        ref uint end = ref staged;
        {
            int pushed = _flat.PushLen;
            int above = 63 - BitOperations.LeadingZeroCount(support) - pushed;
            ulong near = support, far = 0;
            ref uint held = ref Unsafe.NullRef<uint>();
            if (above >= 0)
            {
                // The highest position is below 64, and so is the number of pushes.
                near = LowBits(support, pushed);
                far = support >> pushed;
                int first = _flat.BaseStart;
                if (above >= _flat.BaseLen)
                {
                    // A sparse frame lists pairs of a position and a value. The
                    // ranks of the wanted positions among those it has give the
                    // pairs, and the value is the second word of each.
                    ref readonly EnvNode frame = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)_flat.BaseEnv);
                    ulong has = frame.Meta >> EnvNode.SparseShift;
                    if (!frame.IsSparse || above >= EnvNode.SparseWidth || (far & ~has) != 0) goto Other;
                    far = System.Runtime.Intrinsics.X86.Bmi2.X64.ParallelBitDeposit(
                        System.Runtime.Intrinsics.X86.Bmi2.X64.ParallelBitExtract(far, has), 0xAAAA_AAAA_AAAA_AAAAUL);
                    first = (int)frame.A;
                }
                // Whole blocks are read, which the end of the pool may not hold.
                if (first > EnvPool.Length - MaxCaptures) goto Other;
                held = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)first);
            }
            ref ulong lanes = ref MemoryMarshal.GetArrayDataReference(_pickedLanes);
            if (near != 0)
            {
                ref uint block = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nint)_flat.Top - 7);
                do
                {
                    uint set = (byte)near;
                    PickBlock(ref block, ref Unsafe.Add(ref lanes, 256), set, ref end);
                    end = ref Unsafe.Add(ref end, (nint)(uint)BitOperations.PopCount(set));
                    block = ref Unsafe.Subtract(ref block, 8);
                } while ((near >>= 8) != 0);
            }
            while (far != 0)
            {
                uint set = (byte)far;
                PickBlock(ref held, ref lanes, set, ref end);
                end = ref Unsafe.Add(ref end, (nint)(uint)BitOperations.PopCount(set));
                held = ref Unsafe.Add(ref held, 8);
                far >>= 8;
            }
        }

        return FindOrAddStaged(expr, ref staged, ref end, create);

    Other:
        return FindOrAddCapturedOneByOne(expr, env, support, create);
    }

    // The same for an environment that does not lie in blocks.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int FindOrAddCapturedOneByOne(uint expr, uint env, ulong support, bool create)
    {
        ref uint staged = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_captures), (nint)_captureCount + 1);
        if (!TryReadCaptures(env, support, ref staged)) return -1;
        return FindOrAddStaged(expr, ref staged, ref Unsafe.Add(ref staged, BitOperations.PopCount(support)), create);
    }

    // The same for a support of several words. It has at most as many places as
    // one word has bits.
    internal int FindOrAddCapturedFar(uint expr, uint env, ReadOnlySpan<ulong> support, bool create)
    {
        Span<uint> staged = _captures.AsSpan(_captureCount + 1, MaxCaptures + 1);
        int count = 0;
        for (int i = 0; i < support.Length; i++)
        {
            for (ulong left = support[i]; left != 0; left &= left - 1)
            {
                if (!TryEnvLookup(env, (uint)(i * 64 + BitOperations.TrailingZeroCount(left)), out staged[count++])) return -1;
            }
        }
        return FindOrAddStaged(expr, ref staged[0], ref staged[count], create);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int FindOrAddStaged(uint expr, ref uint staged, ref uint end, bool create)
    {
        uint hash = WordsHash(unchecked(expr * 0x9E3779B1u), ref staged, ref end);
        int[] index = _graphIndex;
        ref int head = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(index), (nint)(hash & (uint)(index.Length - 1)));
        ref Closure graph = ref MemoryMarshal.GetArrayDataReference(Graph);
        for (int id = head; id != 0;)
        {
            ref readonly Closure n = ref Unsafe.Add(ref graph, (nuint)(uint)id);
            if (n.Expr == expr && n.Sub == CaptureTag
                && SameBlocks(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_captures), (nint)(n.Env & ~CaptureTag) + 1),
                    ref staged, (int)(Unsafe.ByteOffset(ref staged, ref end) >>> 2))) return id;
            id = n.Previous;
        }
        return create ? AddCaptured(expr, hash, (int)(Unsafe.ByteOffset(ref staged, ref end) >>> 2), ref head) : 0;
    }

    // Two keys of one length. What a block holds past the last word does not
    // count.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool SameBlocks(ref uint stored, ref uint staged, int count)
    {
        while (true)
        {
            uint differ = Vector256.ExtractMostSignificantBits(
                Vector256.Equals(Vector256.LoadUnsafe(ref stored), Vector256.LoadUnsafe(ref staged))) ^ 0xFF;
            if (count <= 8) return LowBits(differ, count) == 0;
            if (differ != 0) return false;
            stored = ref Unsafe.Add(ref stored, 8);
            staged = ref Unsafe.Add(ref staged, 8);
            count -= 8;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int AddCaptured(uint expr, uint hash, int count, ref int head)
    {
        int start = _captureCount;
        int next = start + 1 + count;
        if (_captures.Length - next <= CaptureRoom) GrowCaptures(next);
        // Behind the count this is still a staged word.
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_captures), (nint)start) = hash;
        if (_graphCount + 1 == Graph.Length)
        {
            // Growth replaces the index, so the place comes before the array.
            uint bucket = GrowGraph(new ExprId(expr), (uint)start | CaptureTag, CaptureTag);
            head = ref _graphIndex[bucket];
        }
        int added = ++_graphCount;
        _captureCount = next;
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), (nuint)(uint)added) =
            new Closure { Expr = expr, Env = (uint)start | CaptureTag, Sub = CaptureTag, Previous = head };
        head = added;
        return added;
    }

    // The same values without a search, in blocks, or false if one is missing or
    // the environment does not lie in blocks. The target has room for a whole
    // block behind the last value. A push needs its view first.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryPickValues(uint env, ulong support, ref uint target)
    {
        int pushed = 0, first, length;
        uint origin = env;
        if (env == _flat.EnvId)
        {
            pushed = _flat.PushLen;
            origin = _flat.BaseEnv;
        }
        int above = 63 - BitOperations.LeadingZeroCount(support) - pushed;
        ulong near = support, far = 0;
        ref uint held = ref Unsafe.NullRef<uint>();
        if (above >= 0)
        {
            near = LowBits(support, pushed);
            far = support >> pushed;
            ref readonly EnvNode frame = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)origin);
            if (!frame.IsFrame) return false;
            first = (int)frame.A;
            length = (int)frame.B;
            if (frame.IsSparse)
            {
                // As in FindOrAddCaptured, the ranks of the wanted positions give the pairs.
                ulong has = frame.Meta >> EnvNode.SparseShift;
                if (above >= EnvNode.SparseWidth || (far & ~has) != 0) return false;
                far = System.Runtime.Intrinsics.X86.Bmi2.X64.ParallelBitDeposit(
                    System.Runtime.Intrinsics.X86.Bmi2.X64.ParallelBitExtract(far, has), 0xAAAA_AAAA_AAAA_AAAAUL);
            }
            else if (above >= length) return false;
            if (first > EnvPool.Length - MaxCaptures) return false;
            held = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)first);
        }
        ref ulong lanes = ref MemoryMarshal.GetArrayDataReference(_pickedLanes);
        if (near != 0)
        {
            ref uint block = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nint)_flat.Top - 7);
            do
            {
                uint set = (byte)near;
                PickBlock(ref block, ref Unsafe.Add(ref lanes, 256), set, ref target);
                target = ref Unsafe.Add(ref target, (nint)(uint)BitOperations.PopCount(set));
                block = ref Unsafe.Subtract(ref block, 8);
            } while ((near >>= 8) != 0);
        }
        while (far != 0)
        {
            uint set = (byte)far;
            PickBlock(ref held, ref lanes, set, ref target);
            target = ref Unsafe.Add(ref target, (nint)(uint)BitOperations.PopCount(set));
            held = ref Unsafe.Add(ref held, 8);
            far >>= 8;
        }
        return true;
    }

    // The frame that gives each place, in ascending order, the value which the
    // environment gives to the variable of the same rank in the support. For a
    // trimmed environment the two are the same. Empty leaves the frame, and any
    // report of a missing variable, to the general walk.
    //
    // A term with a wide marker has a sparse frame also below nine places. That
    // is the layout of the general walk, and equal frames must stay one frame.
    //
    // The values are staged behind the published captures, where there is always
    // room for the largest set and a block, and the frame behind the published
    // frames. Nothing refers to either before the frame is entered.
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal uint TryFrame(uint env, ulong support, ulong places, bool wide)
    {
        int count = BitOperations.PopCount(places);
        int length = 64 - BitOperations.LeadingZeroCount(places);
        if (length < 2 || !PicksBlocks || EnvPool.Length - EnvPoolCount < 2 * MaxCaptures + 16) return EmptyEnv;
        bool dense = 2 * count >= length || (length <= 8 && !wide);
        if (env != _flat.EnvId)
        {
            ref readonly EnvNode head = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)env);
            if (!head.IsFrame) SyncFlatEnv(env);
            else if (!dense && head.IsSparse && support == places && head.B == (uint)count
                && length <= EnvNode.SparseWidth && head.Meta >> EnvNode.SparseShift == (uint)places)
                return env;
        }
        ref uint value = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_captures), (nint)_captureCount + 1);
        if (!TryPickValues(env, support, ref value)) return EmptyEnv;
        ref uint frame = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)EnvPoolCount);
        if (dense)
        {
            for (nint at = 0; at < length; at += 8) Vector256<uint>.Zero.StoreUnsafe(ref Unsafe.Add(ref frame, at));
            do
            {
                Unsafe.Add(ref frame, (nint)(uint)BitOperations.TrailingZeroCount(places)) = value;
                value = ref Unsafe.Add(ref value, 1);
            } while ((places &= places - 1) != 0);
            return InternStagedFrame(ref frame, length);
        }
        uint low = (uint)places & ((1u << EnvNode.SparseWidth) - 1);
        var key = new SparseFrameKey(count);
        ref uint pair = ref frame;
        do
        {
            // One step over both words gives the same key as one over each.
            ulong both = (uint)BitOperations.TrailingZeroCount(places) | ((ulong)value << 32);
            key.Hash = BitOperations.Crc32C(key.Hash, both);
            Unsafe.WriteUnaligned(ref Unsafe.As<uint, byte>(ref pair), both);
            pair = ref Unsafe.Add(ref pair, 2);
            value = ref Unsafe.Add(ref value, 1);
        } while ((places &= places - 1) != 0);
        return InternSparseFrame(MemoryMarshal.CreateReadOnlySpan(ref frame, 2 * count), count, low, key, staged: true);
    }

    // The same values in any order of storage.
    internal bool TryReadValues(uint env, ulong support, ref uint target)
    {
        if (env != _flat.EnvId && !Envs[env].IsFrame) SyncFlatEnv(env);
        return TryReadCaptures(env, support, ref target);
    }

    // The same values one by one, from any environment.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryReadCaptures(uint env, ulong support, ref uint target)
    {
        bool flat = env == _flat.EnvId;
        int pushed = 0;
        if (flat)
        {
            pushed = Math.Min(_flat.PushLen, MaxCaptures);
            // Without pushes this stands before the first element and is not read.
            ref uint top = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
            for (int i; (i = BitOperations.TrailingZeroCount(support)) < pushed; support &= support - 1)
            {
                target = Unsafe.Add(ref top, -(nint)i);
                target = ref Unsafe.Add(ref target, 1);
            }
            if (support == 0) return true;
        }
        int width = 64 - BitOperations.LeadingZeroCount(support) - pushed;
        ref readonly EnvNode frame = ref Envs[flat ? _flat.BaseEnv : env];
        if (frame.IsSparse && width <= EnvNode.SparseWidth)
        {
            // A sparse frame lists its bindings in order. The bitmap of the first
            // positions gives the place of each, as in TryLookupSparseFrame.
            uint wanted = (uint)(support >> pushed);
            uint held = frame.Meta >> EnvNode.SparseShift;
            if ((wanted & ~held) != 0) return false;
            ref uint pairs = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)frame.A + 1);
            do
            {
                uint below = (wanted & (0 - wanted)) - 1;
                target = Unsafe.Add(ref pairs, 2 * BitOperations.PopCount(held & below));
                target = ref Unsafe.Add(ref target, 1);
                wanted &= wanted - 1;
            } while (wanted != 0);
            return true;
        }
        if (frame.IsFrame && !frame.IsSparse)
        {
            if ((uint)width > frame.B) return false;
            ref uint first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)frame.A);
            // Something is left, so the number of pushes is below 64.
            support >>= pushed;
            do
            {
                target = Unsafe.Add(ref first, BitOperations.TrailingZeroCount(support));
                target = ref Unsafe.Add(ref target, 1);
                support &= support - 1;
            } while (support != 0);
            return true;
        }
        if (frame.IsSparse)
        {
            // Positions behind the bitmap. The pairs are in ascending order, so one
            // walk meets all that are wanted. A pair that is not leaves its value to
            // be overwritten by the next one. No word is written once all are found.
            support >>= pushed;
            int missing = BitOperations.PopCount(support);
            ref uint pair = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)frame.A);
            for (uint left = frame.B; left != 0 && missing != 0; left--)
            {
                uint at = pair;
                if (at >= 64) break;
                target = Unsafe.Add(ref pair, 1);
                int found = (int)(support >> (int)at) & 1;
                target = ref Unsafe.Add(ref target, found);
                missing -= found;
                pair = ref Unsafe.Add(ref pair, 2);
            }
            return missing == 0;
        }
        // A push that has no view cannot come here, because the callers make one.
        for (; support != 0; support &= support - 1)
        {
            if (!TryEnvLookup(env, (uint)BitOperations.TrailingZeroCount(support), out uint value)) return false;
            target = value;
            target = ref Unsafe.Add(ref target, 1);
        }
        return true;
    }

    // The bits below a position up to 64.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ulong LowBits(ulong bits, int count)
        => System.Runtime.Intrinsics.X86.Bmi2.X64.IsSupported
            ? System.Runtime.Intrinsics.X86.Bmi2.X64.ZeroHighBits(bits, (uint)count)
            : LowBitsPortable(bits, count);

    internal static ulong LowBitsPortable(ulong bits, int count)
        => count >= 64 ? bits : bits & ((1UL << count) - 1);

    // The index position of a stored key of any form.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint StoredHash(uint expr, uint env, uint sub)
        => (sub & CaptureTag) != 0 ? _captures[env & ~CaptureTag] : ClosureHash(expr, env, sub);
#endif

    // Node numbers survive recursive descent even if a child grows both arrays.
    // Index zero is reserved. A slot referring to a different environment is
    // only a suggestion until the caller has compared all free variables.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FindClosure(ExprId expr, uint env, uint sub, out uint bucket)
    {
        uint mask = (uint)_graphIndex.Length - 1;
#if DIESIS_V5
        bucket = ClosureHash(expr.Value, env, sub) & mask;
#else
        bucket = OpenExact(expr.Value, env, sub) & mask;
#endif
#if DIESIS_V4
        // The stable node is also its exact index entry. A miss leaves the
        // bucket ready for insertion without searching for an empty slot.
#if DIESIS_V5
        int id = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        ref Closure graphBase = ref MemoryMarshal.GetArrayDataReference(Graph);
        while (id != 0)
        {
            ref readonly Closure n = ref Unsafe.Add(ref graphBase, id);
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            id = n.Previous;
        }
#else
        int id = _graphIndex[bucket];
        while (id != 0)
        {
            ref readonly Closure n = ref Graph[id];
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            id = n.Previous;
        }
#endif
        return 0;
#else
        while (true)
        {
            int id = _graphIndex[bucket];
            if (id == 0) return 0;
            ref readonly Closure n = ref Graph[id];
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            bucket = (bucket + 1) & mask;
        }
#endif
    }

#if DIESIS_V5
    // The place of a term among the closures found last. Under the empty substitution, as nearly
    // always, it is the id itself. The closure found there is compared with the full key.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint RecentPlace(uint expr, uint sub) => unchecked(expr + sub * 8);
#else
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint RecentPlace(uint expr, uint sub) => OpenGroup(expr, sub);
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
#if DIESIS_V5
    internal ref int RecentClosure(ExprId expr, uint sub)
    {
        int[] recent = _recentClosure;
        return ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(recent), (nint)(RecentPlace(expr.Value, sub) & (uint)(recent.Length - 1)));
    }
#else
    internal int RecentClosure(ExprId expr, uint sub)
        => _recentClosure[RecentPlace(expr.Value, sub) & (uint)(_recentClosure.Length - 1)];
#endif

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FindOrAddClosureNoRecent(ExprId expr, uint env, uint sub)
    {
        int[] index = _graphIndex;
        uint bucket = ClosureHash(expr.Value, env, sub) & (uint)(index.Length - 1);
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(index), (nint)bucket);
        int head = idxSlot;
        Closure[] graph = Graph;
        ref Closure graphBase = ref MemoryMarshal.GetArrayDataReference(graph);
        int id = head;
        while (id != 0)
        {
            ref readonly Closure n = ref Unsafe.Add(ref graphBase, (nuint)(uint)id);
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            id = n.Previous;
        }
        int next = _graphCount + 1;
        if (next < graph.Length)
        {
            _graphCount = next;
            Unsafe.Add(ref graphBase, (nuint)(uint)next) =
                new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = head };
            idxSlot = next;
            return next;
        }
        return AddClosureGrowNoRecent(expr, env, sub);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int AddClosureGrowNoRecent(ExprId expr, uint env, uint sub)
    {
        uint bucket = GrowGraph(expr, env, sub);
        int id = ++_graphCount;
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), (nuint)(uint)id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        return id;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FindOrAddClosure(ExprId expr, uint env, uint sub, ref int recent)
    {
        int[] index = _graphIndex;
        uint bucket = ClosureHash(expr.Value, env, sub) & (uint)(index.Length - 1);
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(index), (nint)bucket);
        int head = idxSlot;
        Closure[] graph = Graph;
        ref Closure graphBase = ref MemoryMarshal.GetArrayDataReference(graph);
        int id = head;
        while (id != 0)
        {
            ref readonly Closure n = ref Unsafe.Add(ref graphBase, (nuint)(uint)id);
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            id = n.Previous;
        }
        int next = _graphCount + 1;
        if (next < graph.Length)
        {
            _graphCount = next;
            Unsafe.Add(ref graphBase, (nuint)(uint)next) =
                new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = head };
            idxSlot = next;
            recent = next;
            return next;
        }
        return AddClosureGrow(expr, env, sub, ref recent);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int AddClosureGrow(ExprId expr, uint env, uint sub, ref int recent)
    {
        uint bucket = GrowGraph(expr, env, sub);
        int id = ++_graphCount;
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), (nuint)(uint)id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        recent = id;
        return id;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int AddClosureNoRecent(ExprId expr, uint env, uint sub, uint bucket)
    {
        if (_graphCount + 1 == Graph.Length) bucket = GrowGraph(expr, env, sub);
        int id = ++_graphCount;
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        return id;
    }

#endif
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int AddClosure(ExprId expr, uint env, uint sub, uint bucket)
#if DIESIS_V5
        => AddClosure(expr, env, sub, bucket, ref RecentClosure(expr, sub));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int AddClosure(ExprId expr, uint env, uint sub, uint bucket, ref int recent)
#endif
    {
        if (_graphCount + 1 == Graph.Length) bucket = GrowGraph(expr, env, sub);
        int id = ++_graphCount;
#if DIESIS_V5
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        recent = id;
#else
#if DIESIS_V4
        Graph[id] = new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = _graphIndex[bucket] };
#else
        Graph[id] = new Closure { Expr = expr.Value, Env = env, Sub = sub };
#endif
        _graphIndex[bucket] = id;
        _recentClosure[RecentPlace(expr.Value, sub) & (uint)(_recentClosure.Length - 1)] = id;
#endif
        return id;
    }

    private uint GrowGraph(ExprId expr, uint env, uint sub)
    {
        if (Graph.Length >= MaxTableSlots / 2) throw StoreFull("closure graph", Graph.Length);
#if DIESIS_V5
        int oldLen = Graph.Length;
        int factor = oldLen < 131_072 ? 4 : 2;
        int newGraphLen = Math.Min(MaxTableSlots / 2, oldLen * factor);
        int newIndexLen = newGraphLen * 2;
        _retired.Add(Graph);
        _retired.Add(_graphIndex);
        Graph = GrownPrefix(Graph, newGraphLen, _graphCount + 1);
        var next = LargePages.NewArray<int>(newIndexLen);
#else
        Array.Resize(ref Graph, Graph.Length * 2);
        var next = LargePages.NewArray<int>(_graphIndex.Length * 2);
#endif
        uint mask = (uint)next.Length - 1;
#if DIESIS_V5
        ref Closure gBase = ref MemoryMarshal.GetArrayDataReference(Graph);
        ref int nBase = ref MemoryMarshal.GetArrayDataReference(next);
        int gCount = _graphCount;
        for (int i = 1; i <= gCount; i++)
        {
            ref Closure n = ref Unsafe.Add(ref gBase, i);
            uint j = StoredHash(n.Expr, n.Env, n.Sub) & mask;
            n.Previous = Unsafe.Add(ref nBase, (nint)j);
            Unsafe.Add(ref nBase, (nint)j) = i;
        }
#else
        for (int i = 1; i <= _graphCount; i++)
        {
            ref readonly Closure n = ref Graph[i];
#if DIESIS_V5
            uint j = ClosureHash(n.Expr, n.Env, n.Sub) & mask;
#else
            uint j = OpenExact(n.Expr, n.Env, n.Sub) & mask;
#endif
#if DIESIS_V4
            Graph[i].Previous = next[j];
#else
            while (next[j] != 0) j = (j + 1) & mask;
#endif
            next[j] = i;
        }
#endif
        _graphIndex = next;
#if DIESIS_V5
        uint bucket = StoredHash(expr.Value, env, sub) & mask;
#else
        uint bucket = OpenExact(expr.Value, env, sub) & mask;
#endif
#if !DIESIS_V4
        while (next[bucket] != 0) bucket = (bucket + 1) & mask;
#endif
        return bucket;
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void CheckClosure(int id, uint type, int order, uint parameters)
    {
        CheckClosure(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), id), type, order, parameters);
    }

    // The same for a caller that holds the node, as it stands in the graph now.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void CheckClosure(ref Closure n, uint type, int order, uint parameters)
    {
        MarkCheckedOpen(new ExprId(n.Expr));
        if (n.CheckedType == 0) _inferCheckOpenExactCount++;
        n.CheckedType = type;
        n.MaxOrder = order;
        n.Parameters = parameters;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void ForceClosure(int id, uint value)
    {
        ref Closure node = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), id);
        if (node.ValuePlusOne == 0) _evalOpenExactCount++;
        node.ValuePlusOne = value + 1;
    }
#else
    internal void CheckClosure(int id, uint type, int order, uint parameters)
    {
        ref Closure n = ref Graph[id];
        _checkedOpenBits[(n.Expr >> 6) & (uint)InferCheckOpenSupMask] |= 1UL << (int)n.Expr;
        if (n.CheckedType == 0) _inferCheckOpenExactCount++;
        n.CheckedType = type;
        n.MaxOrder = order;
        n.Parameters = parameters;
    }

    internal void ForceClosure(int id, uint value)
    {
        ref Closure node = ref Graph[id];
        if (node.ValuePlusOne == 0) _evalOpenExactCount++;
        node.ValuePlusOne = value + 1;
    }
#endif

    // Every pushed binding has one identity for this session. Frames are
    // already interned by content. An id can only be reused after a reset.
    // V5 keeps the first child on its parent and indexes only siblings.
#if DIESIS_V5
    private Key2ValSlot[] _pushSlots;
    private int _pushCount;
    private int _growPushAt;

    private void SetPushThreshold()
        => _growPushAt = _pushSlots.Length == MaxTableSlots ? int.MaxValue : _pushSlots.Length / 2;

    // Store push depth above the base frame in bits 3..31 of Meta (0 on overflow).
    // SyncFlatEnv uses this to allocate and fill the flat view in a single pass.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint PushMetaFrom(in EnvNode p, uint value)
    {
        uint open = (p.Meta & EnvNode.OpenBit)
            | ((Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)value).Meta & ValNode.OpenBit) != 0 ? EnvNode.OpenBit : 0u);
        uint pd = p.Meta >> 3;
        uint depth = p.IsFrame ? 1u : (pd != 0 && pd < (1u << 29) - 1u ? pd + 1u : 0u);
        return open | (depth << 3);
    }
#else
    private uint[] _pushIndex;
    private int _pushCount;
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InternBinding(uint parent, uint value)
    {
#if DIESIS_V5
        // The first binding below each parent lives outside the overflow
        // index. It never moves until the session ends.
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref EnvNode parentNode = ref Unsafe.Add(ref envBase, (nuint)parent);
        uint first = parentNode.FirstChild;
        if (first == 0)
        {
            uint meta = PushMetaFrom(in parentNode, value);
            uint id = AllocEnv();
            ref EnvNode newBase = ref MemoryMarshal.GetArrayDataReference(Envs);
            Unsafe.Add(ref newBase, (nuint)id) = new EnvNode
            {
                Meta = meta,
                A = parent, B = value,
            };
            Unsafe.Add(ref newBase, (nuint)parent).FirstChild = id;
            AdvanceFlatEnv(parent, id, value);
            return id;
        }
        if (Unsafe.Add(ref envBase, (nuint)first).B == value)
        {
            AdvanceFlatEnv(parent, first, value);
            return first;
        }
        return InternOverflow(parent, value);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InternOverflow(uint parent, uint value)
    {
        uint epoch = _epoch;
        Key2ValSlot[] slots = _pushSlots;
        ref Key2ValSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        uint mask = (uint)slots.Length - 1;
        uint bucket = Hash2(parent, value) & mask;
        while (true)
        {
            ref Key2ValSlot s = ref Unsafe.Add(ref slotsRef, (nuint)bucket);
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_pushCount, slots.Length))
                    throw StoreFull("binding index", slots.Length);
                ref readonly EnvNode parentNode = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nuint)parent);
                uint meta = PushMetaFrom(in parentNode, value);
                uint fresh = AllocEnv();
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nuint)fresh) = new EnvNode
                {
                    Meta = meta,
                    A = parent, B = value,
                };
                AdvanceFlatEnv(parent, fresh, value);
                s.Epoch = epoch;
                s.KeyA = parent;
                s.KeyB = value;
                s.Val = fresh;
                if (++_pushCount >= _growPushAt) GrowPushIndex();
                return fresh;
            }
            if (s.KeyA == parent && s.KeyB == value)
            {
                AdvanceFlatEnv(parent, s.Val, value);
                return s.Val;
            }
            bucket = (bucket + 1) & mask;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowPushIndex()
    {
        int oldLen = _pushSlots.Length;
        if (oldLen >= MaxTableSlots) throw StoreFull("binding index", MaxTableSlots);
        int newLen = oldLen < 262_144 ? oldLen * 4 : oldLen * 2;
        if (newLen > MaxTableSlots || newLen <= 0) newLen = MaxTableSlots;
        var next = LargePages.NewArray<Key2ValSlot>(newLen);
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        Key2ValSlot[] old = _pushSlots;
        ref Key2ValSlot oldBase = ref MemoryMarshal.GetArrayDataReference(old);
        ref Key2ValSlot nextBase = ref MemoryMarshal.GetArrayDataReference(next);
        for (int i = 0; i < old.Length; i++)
        {
            Key2ValSlot entry = Unsafe.Add(ref oldBase, i);
            if (entry.Epoch != epoch) continue;
            uint bucket = Hash2(entry.KeyA, entry.KeyB) & mask;
            while (Unsafe.Add(ref nextBase, (nuint)bucket).Epoch == epoch) bucket = (bucket + 1) & mask;
            Unsafe.Add(ref nextBase, (nuint)bucket) = entry;
        }
        _retired.Add(old);
        _pushSlots = next;
        SetPushThreshold();
    }
#else
        uint mask = (uint)_pushIndex.Length - 1;
        uint bucket = Hash2(parent, value) & mask;
        while (true)
        {
            uint id = _pushIndex[bucket];
            if (id == 0) break;
            ref readonly EnvNode n = ref Envs[id];
            if (n.A == parent && n.B == value)
                return id;
            bucket = (bucket + 1) & mask;
        }
        uint fresh = AllocEnv();
        Envs[fresh] = new EnvNode
        {
            Meta = Envs[parent].IsOpen || Nodes[value].IsOpen ? EnvNode.OpenBit : 0u,
            A = parent, B = value,
        };
        _pushIndex[bucket] = fresh;
        if (++_pushCount * 10L >= _pushIndex.Length * 7L) GrowPushIndex();
        return fresh;
    }

    private void GrowPushIndex()
    {
        if (_pushIndex.Length >= MaxTableSlots) throw StoreFull("binding index", MaxTableSlots);
        var next = new uint[_pushIndex.Length * 2];
        uint mask = (uint)next.Length - 1;
        foreach (uint id in _pushIndex)
        {
            if (id == 0) continue;
            ref readonly EnvNode n = ref Envs[id];
            uint bucket = Hash2(n.A, n.B) & mask;
            while (next[bucket] != 0) bucket = (bucket + 1) & mask;
            next[bucket] = id;
        }
        _pushIndex = next;
    }
#endif

#if DIESIS_V5
    // Different expressions can ask about the same pair of immutable
    // environments. A set bit means the two bindings at that position
    // have already agreed by value id. No conversion results enter here.
    private struct CaptureAgreement
    {
        internal uint Epoch, Env, Other;
        internal ulong Equal, Differ;
    }

    private readonly CaptureAgreement[] _agreements;

    // The caller expands the conservative wide marker before passing a
    // single exact word. Bit 31 here denotes an actual variable.
    [MethodImpl(NativeCode.Inline)]
    internal bool AgreeOnCaptures(uint env, uint other, ulong support)
    {
        CaptureAgreement[] agreements = _agreements;
        ref CaptureAgreement row = ref Unsafe.Add(
            ref MemoryMarshal.GetArrayDataReference(agreements),
            (nint)(Hash2(env, other) & (uint)(agreements.Length - 1)));
        ulong knownEq = 0;
        ulong knownDiff = 0;
        if (row.Epoch == _epoch && row.Env == env && row.Other == other)
        {
            knownDiff = row.Differ;
            if ((support & knownDiff) != 0) return false;
            knownEq = row.Equal;
            if ((support & ~knownEq) == 0) return true;
        }
        return AgreeOnCapturesMiss(env, other, support, ref row, knownEq, knownDiff);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool AgreeOnCapturesMiss(uint env, uint other, ulong support, ref CaptureAgreement row, ulong knownEq, ulong knownDiff)
    {
        ulong missing = support & ~knownEq;
        bool equal = missing < ExprArena.SupportWideBit
            ? EnvsAgreeOnSupportDiff(env, other, (uint)missing, out int diffBit)
            : EnvsAgreeOnWideSupportDiff(env, other, missing, out diffBit);
        if (!equal)
        {
            if ((uint)diffBit < 64u)
            {
                row = new CaptureAgreement
                {
                    Epoch = _epoch, Env = env, Other = other,
                    Equal = knownEq, Differ = knownDiff | (1UL << diffBit),
                };
            }
            return false;
        }
        row = new CaptureAgreement
        {
            Epoch = _epoch, Env = env, Other = other,
            Equal = knownEq | support, Differ = knownDiff,
        };
        return true;
    }
#endif

    private void ResetGraph()
    {
#if DIESIS_V5
        _pushCount = 0;
#else
        if (_pushCount != 0)
        {
            _pushCount = 0;
            Array.Clear(_pushIndex);
        }
#endif
#if DIESIS_V5
        ClearFlatEnvs();
#endif
        if (_graphCount == 0) return;
#if DIESIS_V5
        int count = _graphCount;
        _graphCount = 0;
        if (count * 8 < _graphIndex.Length)
        {
            uint mask = (uint)_graphIndex.Length - 1;
            int[] index = _graphIndex;
            Closure[] graph = Graph;
            for (int i = 1; i <= count; i++)
            {
                ref readonly Closure n = ref graph[i];
                index[StoredHash(n.Expr, n.Env, n.Sub) & mask] = 0;
            }
        }
        else
        {
            Array.Clear(_graphIndex);
        }
        if (count * 8 < _recentClosure.Length)
        {
            uint rmask = (uint)_recentClosure.Length - 1;
            int[] recent = _recentClosure;
            Closure[] graph = Graph;
            for (int i = 1; i <= count; i++)
            {
                ref readonly Closure n = ref graph[i];
                recent[RecentPlace(n.Expr, n.Sub) & rmask] = 0;
            }
        }
        else
        {
            Array.Clear(_recentClosure);
        }
        _captureCount = 0;
#else
        _graphCount = 0;
        Array.Clear(_graphIndex);
        Array.Clear(_recentClosure);
#endif
    }
}

internal sealed partial class ValueChecker
{
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int OpenClosure(ExprId expr, uint env, uint sub, bool create)
#if DIESIS_V5
        => DemandNode(expr, in _a[expr], env, sub, create);

    // An open node carries both a delayed computation and its independent
    // judgment. Resolve the existing handle before allocating or rehashing.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int DemandNode(ExprId expr, in Node syntax, uint env, uint sub, bool create)
    {
        // Check the complete support. A large index shifted down under
        // binders can leave conservative bits even when LooseBVars is small.
        if (sub == ValueStore.EmptySub)
        {
            uint capEnv = 0;
            uint capSub = 0;
            bool captured = false;
            if ((syntax.Flags & ExprTraits.InlineSupportOverflow) == 0)
            {
                uint mask = (uint)syntax.Flags >> 4;
                if (mask != 0)
                {
                    uint rem = mask & (mask - 1);
                    if ((rem & (rem - 1)) == 0)
                    {
                        uint last = syntax.LooseBVars - 1;
                        if (rem == 0)
                        {
                            long a = _store.TryEnvLookupPacked(env, last);
                            if (a >= 0) { capEnv = (uint)a | ValueStore.CaptureTag; capSub = (uint)a; captured = true; }
                        }
                        else
                        {
                            uint first = (uint)BitOperations.TrailingZeroCount(mask);
                            long pair = _store.TryEnvLookup2Packed(env, first, last);
                            if (pair >= 0) { capEnv = (uint)pair | ValueStore.CaptureTag; capSub = (uint)(pair >> 32); captured = true; }
                        }
                    }
                }
            }
            else
            {
                uint code = ((uint)syntax.Flags >> 5) & 31u;
                if (code < ExprArena.OverflowCaptureMany)
                {
                    uint last = syntax.LooseBVars - 1;
                    if (code == ExprArena.OverflowCaptureSingle)
                    {
                        long a = _store.TryEnvLookupPacked(env, last);
                        if (a >= 0) { capEnv = (uint)a | ValueStore.CaptureTag; capSub = (uint)a; captured = true; }
                    }
                    else
                    {
                        long pair = _store.TryEnvLookup2Packed(env, code, last);
                        if (pair >= 0) { capEnv = (uint)pair | ValueStore.CaptureTag; capSub = (uint)(pair >> 32); captured = true; }
                    }
                }
            }
            if (captured)
            {
                // Nearly every term was numbered. The others get a call of their own, so
                // that the captured values stay in registers here.
                ulong name = ShapeNumber(expr.Value);
                if ((long)name < 0 || !Shaped(syntax.Tag)) return DemandUnnumbered(expr, in syntax, capEnv, capSub, create);
                ExprId key = new((uint)name & ShapeNumbers.Name);
                return create
                    ? _store.FindOrAddClosureNoRecent(key, capEnv, capSub)
                    : _store.FindClosure(key, capEnv, capSub, out _);
            }
        }

        // A term that was numbered before goes straight to the search.
        if (sub == ValueStore.EmptySub)
        {
            ulong number = ShapeNumber(expr.Value);
            if (number - ShapeNumbers.Support < ShapeNumbers.Unknown - ShapeNumbers.Support && Shaped(syntax.Tag))
            {
                // The values of a term that has no copy need not be read to find another one.
                if ((uint)number == expr.Value) return DemandEnvironment(expr, in syntax, env, sub, create);
                int known = _store.FindOrAddCaptured((uint)number & ShapeNumbers.Name, env, number >> 32, create);
                return known >= 0 ? known : DemandEnvironment(expr, in syntax, env, sub, create);
            }
            ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
            if (m.Expr != expr.Value || m.Support == 0) return DemandCaptures(expr, in syntax, env, create);
            int id = _store.FindOrAddCaptured(m.Rep, env, m.Support, create);
            if (id >= 0) return id;
        }
        return DemandEnvironment(expr, in syntax, env, sub, create);
    }

    // The node of a term with one or two captured values, whose shape has to be found first.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int DemandUnnumbered(ExprId expr, in Node syntax, uint capEnv, uint capSub, bool create)
    {
        ExprId key = ShapeOf(expr, in syntax);
        return create
            ? _store.FindOrAddClosureNoRecent(key, capEnv, capSub)
            : _store.FindClosure(key, capEnv, capSub, out _);
    }

    // Key a loaded term of more captures by its shape and all their values. A
    // copy of the term at another binder depth, or the same term in another
    // environment, then finds the first node with its value and judgment.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int DemandCaptures(ExprId expr, in Node syntax, uint env, bool create)
    {
        if (Shaped(syntax.Tag))
        {
            // A term that was not numbered keeps its own form of key.
            int id = -1;
            if (syntax.LooseBVars > 64) id = DemandFar(expr, in syntax, env, create);
            else
            {
                uint rep = DescribeFirst(expr.Value, in syntax, out ulong support);
                if (support != 0) id = _store.FindOrAddCaptured(rep, env, support, create);
            }
            if (id >= 0) return id;
        }
        return DemandEnvironment(expr, in syntax, env, ValueStore.EmptySub, create);
    }

    // The same for a term that reads a variable behind the 64th. No single word
    // holds its support, so the memo leaves that open.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int DemandFar(ExprId expr, in Node syntax, uint env, bool create)
    {
        if (_compact || expr.Value >= (uint)_shapeLoaded.Length) return -1;
        ReadOnlySpan<ulong> support = GetWideSupport(expr);
        if (CountPlaces(support) > (int)ShapeCaptures) return -1;
        return _store.FindOrAddCapturedFar(ShapeOf(expr, in syntax).Value, env, support, create);
    }

    // Like the captured request, this needs a frame only where the last node of
    // the term has other bindings to compare.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private int DemandEnvironment(ExprId expr, in Node syntax, uint env, uint sub, bool create)
    {
        // This fixed table survives graph growth. Keep the probed slot
        // through an exact miss so admission need not look it up again.
        ValueStore store = _store;
        ref int recent = ref store.RecentClosure(expr, sub);
        int id = recent;
        if (id != 0)
        {
            ref readonly ValueStore.Closure entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(store.Graph), (nuint)(uint)id);
            if (entry.Expr == expr.Value && entry.Sub == sub)
            {
                if (entry.Env == env) return id;
                if (!TopBindingsDiffer(in syntax, env, entry.Env)) return DemandSameBindings(expr, in syntax, env, sub, create, id);
            }
        }
        return create
            ? store.FindOrAddClosure(expr, env, sub, ref recent)
            : store.FindClosure(expr, env, sub, out _);
    }

    // Comparing whole environments needs saved registers, which most requests do not.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private int DemandSameBindings(ExprId expr, in Node syntax, uint env, uint sub, bool create, int id)
    {
        if (SameBindings(expr, in syntax, env, Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Graph), (nuint)(uint)id).Env)) return id;
        return create
            ? _store.FindOrAddClosure(expr, env, sub, ref _store.RecentClosure(expr, sub))
            : _store.FindClosure(expr, env, sub, out _);
    }

    // A captured node is keyed by its capture values, never by the slots
    // that held them. Two loaded terms whose loose variables differ only by
    // an order-preserving renaming denote the same term once the variables
    // receive the same values in order. ShapeOf maps each such term to one
    // representative loaded term of its class.
    //
    // Number the loose variables of a term by rank. A part of it reads a
    // subset of them, and its relation is that subset as a bit set of ranks.
    // Below a binder the relation has one more low bit for the bound variable.
    // Two terms get one representative only if they have the same kind and
    // fields, and each pair of parts has the same key and relation. A part
    // keys as follows: a closed or unshaped one by its own id, a bare variable
    // by a mark of its own, any other one by its representative. Equal keys then mean
    // equal parts up to such a renaming, and equal relations hand both parts
    // the same values in the same order. By induction a representative equals
    // the term under every tuple of capture values, so the closure, its
    // judgment, scope, parameters and value are those of the term. Supports
    // must be exact for this. A term whose support is not known exactly, or
    // has too many variables, keeps its own id.
    //
    // The parts of an application are its arguments and its head. The words
    // that describe a term lie in a pool, and the table finds them by hash.
    //
    // Only loaded terms take part. Their ids survive every rollback a
    // checker performs. A memo entry holds a term, its representative and its
    // exact support, or zero if that is not known. All three speak of loaded
    // nodes and none of a value, so they last as long as the loaded array.
    // Memo and table are lossy, so a replaced entry only gives a new
    // representative. The pool starts over with a new epoch of the table, so
    // no live entry names reused words.
    private struct ShapeMemo
    {
        internal uint Expr, Rep;
        internal ulong Support;
    }

    private struct ShapeEntry
    {
        internal uint Hash, Epoch, Rep;
        internal int Start;
    }

    private const int ShapeBits = 19;
    private const uint ShapeVar = uint.MaxValue;
    private const int ShapeDepth = 96;
    // A relation has to fit in one word together with a bound variable.
    private const uint ShapeCaptures = 31;
    // Shared subterms of a DAG can be revisited when their memo slots are
    // replaced. Each top-level request may visit at most this many children
    // by recursion. Past it a child keys by its own id, which stays sound.
    private const int ShapeVisits = 1024;
    private const int ShapeWords = 1 << 20;
    private int _shapeBudget;
    private ShapeMemo[] _shapeMemo = new ShapeMemo[1];
    private ShapeEntry[] _shapeTable = [];
    private ulong[] _shapeWords = [];
    private int _shapeWordCount;
    private bool _shapesUsed;
    private uint _shapeEpoch = 1;
    private Node[] _shapeLoaded = [];

    // Shape classes name nodes of the loaded array they were read from. Only
    // a rollback that cuts the loaded prefix or a new arena replaces that
    // array, and a rollback inside a check never reaches below the node
    // count. Every entry into checking, by declaration or by direct request,
    // calls this before reading a shape.
    private void SyncShapeLoaded()
    {
        _store.Shapes = this;
        if (ReferenceEquals(_a.LoadedNodes, _shapeLoaded)) return;
        _shapeLoaded = _a.LoadedNodes;
        // A short session shares nothing by shape.
        _shapeNumbers = _compact ? [] : _a.LoadedShapes;
        ClearShapes();
        // Last, because it allocates: no shape of another array may outlive a failure.
        _store.WidenCheckedOpen(_shapeLoaded.Length);
    }

    // The checker calls this when its store starts over, which ends no shape,
    // and when it lets go of the loaded array, which ends all of them.
    private void NextShapeEpoch()
    {
        if (_shapeLoaded.Length != 0) return;
        _shapeNumbers = [];
        ClearShapes();
    }

    // The words that came with the loaded array, for as long as the checker reads that array.
    private ulong[] _shapeNumbers = [];

    // See ShapeNumbers. A term without a word of its own is described on demand.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong ShapeNumber(uint expr)
    {
        ulong[] numbers = _shapeNumbers;
        return expr < (uint)numbers.Length ? numbers[expr] : ShapeNumbers.Unknown;
    }

    // Whether the term may have a judgment, under its own id or as one of several copies. The
    // word of a term that has no copy names the term itself, without the mark of a repeated one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool MayHaveCheckedOpen(ExprId expr)
    {
        return _store.MayHaveCheckedOpen(expr) || IsRepeated(expr);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsRepeated(ExprId expr)
    {
        ulong number = ShapeNumber(expr.Value);
        return (long)number >= 0 && (uint)number != expr.Value;
    }

    // The representative and exact support of a term that has been numbered.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryNumbered(uint expr, out uint rep, out ulong support)
    {
        ulong number = ShapeNumber(expr);
        if ((long)number >= 0)
        {
            rep = (uint)number & ShapeNumbers.Name;
            support = number >> 32;
            return true;
        }
        ref readonly ShapeMemo m = ref ShapeMemoSlot(expr);
        rep = m.Rep;
        support = m.Support;
        return m.Expr == expr;
    }

    private void ClearShapes()
    {
        // Every numbered term leaves words or a memo entry behind.
        if (!_shapesUsed) return;
        Array.Clear(_shapeMemo);
        _shapeWordCount = 0;
        if (++_shapeEpoch == 0)
        {
            Array.Clear(_shapeTable);
            _shapeEpoch = 1;
        }
        _shapesUsed = false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref ShapeMemo ShapeMemoSlot(uint expr)
    {
        ShapeMemo[] memo = _shapeMemo;
        return ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(memo), (nint)(expr & (uint)(memo.Length - 1)));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ExprId ShapeOf(ExprId expr, in Node syntax)
    {
        if (!Shaped(syntax.Tag)) return expr;
        ulong number = ShapeNumber(expr.Value);
        if ((long)number >= 0) return new ExprId((uint)number & ShapeNumbers.Name);
        ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
        return m.Expr == expr.Value ? new ExprId(m.Rep) : ShapeOfFirst(expr, in syntax);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool Shaped(ExprKind tag)
        => tag is ExprKind.App or ExprKind.Proj or ExprKind.Lam or ExprKind.ForallE;

    private ExprId ShapeOfFirst(ExprId expr, in Node syntax)
        => new(DescribeFirst(expr.Value, in syntax, out _));

    // The representative of a term without a memo entry, and its support. A
    // support of zero says that the term has no loose variable, or that it
    // was not numbered.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint DescribeFirst(uint expr, in Node syntax, out ulong support)
    {
        // Every node may represent itself. A short session would not repay
        // the tables.
        if (_compact || expr >= (uint)_shapeLoaded.Length)
        {
            support = 0;
            return expr;
        }
        if (_shapeMemo.Length == 1)
        {
            // The memo is the sign that all of them exist, so it comes last.
            // Room for the answer of a part stays free behind the last level.
            _shapeStage = new ulong[(ShapeDepth + 2) * ShapeLevel];
            _shapeStage[ShapeDepth * ShapeLevel + ShapeLast] = 1;
            _shapeWords = new ulong[1 << 12];
            _shapeTable = LargePages.NewArray<ShapeEntry>(1 << ShapeBits);
            _shapeMemo = LargePages.NewArray<ShapeMemo>(1 << ShapeBits);
        }
        _shapesUsed = true;
        _shapeBudget = ShapeVisits;
        if (syntax.LooseBVars > 64)
        {
            support = 0;
            return DescribeFar(expr, in syntax, 0);
        }
        ref ulong row = ref MemoryMarshal.GetArrayDataReference(_shapeStage);
        uint rep = syntax.Tag == ExprKind.App
            ? DescribeApp(expr, in syntax, ref row)
            : DescribeOther(expr, in syntax, ref row);
        support = Unsafe.Add(ref row, ShapeOwn);
        return rep;
    }

    // The words of the terms being described, one row for each level: the kind
    // and number of words, the words, and room for a whole last block.
    // Beside each word stands the support of its part, and beside the first
    // one that of the whole term. ShapeLast is set only in the last level,
    // where no part is described any more.
    private const int ShapeSpan = 15;
    private const int ShapeRow = 20;
    private const int ShapeOwn = ShapeRow;
    private const int ShapeLast = 2 * ShapeRow - 1;
    private const int ShapeLevel = 2 * ShapeRow;
    private ulong[] _shapeStage = [];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref ShapeMemo NumberedSlot(uint expr)
        => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeMemo), (nint)((nuint)expr & ((1u << ShapeBits) - 1)));

    // The same value as BitOperations.Crc32C, kept in a whole register.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong ShapeHash(ulong hash, ulong word)
        => System.Runtime.Intrinsics.X86.Sse42.X64.IsSupported
            ? System.Runtime.Intrinsics.X86.Sse42.X64.Crc32(hash, word)
            : BitOperations.Crc32C((uint)hash, word);

    // Number a loaded application. The answer is its representative, with the
    // support beside the first word of the row, and both go to the memo. The
    // caller has probed that. Children of a loaded node precede it, so they
    // are loaded too. A deeper term uses the next row.
    //
    // The parts come first, each with its key in the row and its own support
    // beside it. The support of an application is the union of those, so it
    // is known without another walk, and a second loop without calls names
    // the variables by rank.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint DescribeApp(uint expr, in Node syntax, ref ulong row)
    {
        // A part of a term within this bound is within it too, so the support
        // of every part is known.
        if (syntax.LooseBVars > 64) return KeepShape(expr, ref row);
        // The first word holds the term until the row is complete. That
        // leaves the registers to the loop.
        row = expr;
        Unsafe.Add(ref row, ShapeOwn) = 0;
        ref ulong word = ref row;
        uint fn;
        {
            ref Node loaded = ref MemoryMarshal.GetArrayDataReference(_shapeLoaded);
            ref readonly Node p = ref syntax;
            while (true)
            {
                word = ref Unsafe.Add(ref word, 1);
                uint part = p.B;
                ulong key = PlacePart(part, in Unsafe.Add(ref loaded, (nint)part), ref row, out ulong own);
                word = key;
                Unsafe.Add(ref word, ShapeOwn) = own;
                Unsafe.Add(ref row, ShapeOwn) |= own;
                fn = p.A;
                p = ref Unsafe.Add(ref loaded, (nint)fn);
                if (p.Tag != ExprKind.App || p.LooseBVars == 0
                    || Unsafe.AreSame(ref word, ref Unsafe.Add(ref row, ShapeSpan))) break;
            }
            word = ref Unsafe.Add(ref word, 1);
            ulong head = 0;
            if (p.LooseBVars != 0)
            {
                fn = PlaceAny(fn, in p, ref row);
                head = Unsafe.Add(ref row, ShapeLevel + ShapeOwn);
                Unsafe.Add(ref row, ShapeOwn) |= head;
            }
            word = fn;
            Unsafe.Add(ref word, ShapeOwn) = head;
        }

        expr = (uint)row;
        uint rep = expr;
        ulong support = Unsafe.Add(ref row, ShapeOwn);
        if ((uint)(BitOperations.PopCount(support) - 1) < ShapeCaptures)
        {
            ulong hash = (uint)ExprKind.App;
            ref ulong at = ref word;
            do
            {
                ulong named = (Ranks(Unsafe.Add(ref at, ShapeOwn), support) << 32) | at;
                at = named;
                at = ref Unsafe.Subtract(ref at, 1);
                hash = ShapeHash(hash, named);
            } while (!Unsafe.AreSame(ref at, ref row));
            rep = InternShape(ref row, ref word, (uint)ExprKind.App, (uint)hash, NameOf(expr));
        }
        // Recursion over children may have replaced the memo slot.
        NumberedSlot(expr) = new ShapeMemo { Expr = expr, Rep = rep, Support = support };
        return rep;
    }

    // The first of its copies that the loaded array names, or the term itself. A wide copy
    // that meets it later gets the name under which the others already share their work.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint NameOf(uint expr)
    {
        ulong number = ShapeNumber(expr);
        return (long)number >= 0 ? (uint)number & ShapeNumbers.Name : expr;
    }

    // A term that is not numbered represents itself, and its support is left open.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint KeepShape(uint expr, ref ulong row)
    {
        Unsafe.Add(ref row, ShapeOwn) = 0;
        NumberedSlot(expr) = new ShapeMemo { Expr = expr, Rep = expr, Support = 0 };
        return expr;
    }

    // The key of a part of the term in this row, and its support. A closed
    // part has no support. A bare variable has a key that names no term. Both
    // descriptions add the relation in the high half later.
    //
    // The word of ShapeNumbers is not asked here. It names only what reads no
    // variable past the thirtieth, so a part and its copy further out would
    // get names from two sources, and the terms above them would never meet.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong PlacePart(uint part, in Node c, ref ulong row, out ulong own)
    {
        if (c.Tag == ExprKind.BVar)
        {
            own = 1UL << (int)c.A;
            return ShapeVar;
        }
        if (c.LooseBVars == 0)
        {
            own = 0;
            return part;
        }
        ref readonly ShapeMemo m = ref NumberedSlot(part);
        if (m.Expr == part)
        {
            own = m.Support;
            return m.Rep;
        }
        uint rep = c.Tag == ExprKind.App && Unsafe.Add(ref row, ShapeLast) == 0 && --_shapeBudget >= 0
            ? DescribeApp(part, in c, ref Unsafe.Add(ref row, ShapeLevel))
            : PlaceAny(part, in c, ref row);
        own = Unsafe.Add(ref row, ShapeLevel + ShapeOwn);
        return rep;
    }

    // The same for any part, with its support left in the next row, where a
    // description leaves it.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint PlaceAny(uint part, in Node c, ref ulong row)
    {
        ref ulong next = ref Unsafe.Add(ref row, ShapeLevel);
        ref ulong own = ref Unsafe.Add(ref next, ShapeOwn);
        if (c.Tag == ExprKind.BVar)
        {
            own = 1UL << (int)c.A;
            return ShapeVar;
        }
        ref readonly ShapeMemo m = ref NumberedSlot(part);
        if (m.Expr == part)
        {
            own = m.Support;
            return m.Rep;
        }
        if (c.LooseBVars == 0 || !Shaped(c.Tag) || Unsafe.Add(ref row, ShapeLast) != 0 || --_shapeBudget < 0)
        {
            own = c.LooseBVars == 0 ? 0 : ExactSupport(new ExprId(part), in c);
            return part;
        }
        return c.Tag == ExprKind.App ? DescribeApp(part, in c, ref next) : DescribeOther(part, in c, ref next);
    }

    // A projection has one part and a binder two. Index zero of the body is the
    // bound variable, so the body lends its support shifted down by one, and its
    // relation has the lowest bit for that variable.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint DescribeOther(uint expr, in Node syntax, ref ulong row)
    {
        ref Node loaded = ref MemoryMarshal.GetArrayDataReference(_shapeLoaded);
        bool projection = syntax.Tag == ExprKind.Proj;
        uint rep = expr;
        ulong support;
        if (syntax.LooseBVars > 64 || (!projection && Unsafe.Add(ref loaded, (nint)syntax.B).LooseBVars > 64))
        {
            support = ExactSupport(new ExprId(expr), in syntax);
        }
        else
        {
            uint part = projection ? syntax.C : syntax.A;
            ref ulong word = ref Unsafe.Add(ref row, 1);
            word = PlacePart(part, in Unsafe.Add(ref loaded, (nint)part), ref row, out ulong own);
            ulong body = 0;
            if (!projection)
            {
                Unsafe.Add(ref word, ShapeOwn) = own;
                Unsafe.Add(ref word, 1) = PlacePart(syntax.B, in Unsafe.Add(ref loaded, (nint)syntax.B), ref row, out body);
                own = Unsafe.Add(ref word, ShapeOwn);
            }
            support = own | (body >> 1);
            if ((uint)(BitOperations.PopCount(support) - 1) < ShapeCaptures)
            {
                ulong named = (Ranks(own, support) << 32) | word;
                word = named;
                ulong hash = ShapeHash((uint)syntax.Tag, named);
                if (projection)
                {
                    named = syntax.A | ((ulong)syntax.B << 32);
                }
                else
                {
                    word = ref Unsafe.Add(ref word, 1);
                    named = (((Ranks(body >> 1, support) << 1) | (body & 1)) << 32) | word;
                    word = named;
                    hash = ShapeHash(hash, named);
                    named = syntax.C | ((ulong)syntax.Binder << 32);
                }
                word = ref Unsafe.Add(ref word, 1);
                word = named;
                hash = ShapeHash(hash, named);
                rep = InternShape(ref row, ref word, (uint)syntax.Tag, (uint)hash, NameOf(expr));
            }
        }
        Unsafe.Add(ref row, ShapeOwn) = support;
        NumberedSlot(expr) = new ShapeMemo { Expr = expr, Rep = rep, Support = support };
        return rep;
    }

    private static int CountPlaces(ReadOnlySpan<ulong> support)
    {
        int count = 0;
        foreach (ulong word in support) count += BitOperations.PopCount(word);
        return count;
    }

    // Terms that read a variable behind the 64th get the rows of the others, so
    // they share their names. Only the supports differ: they have several words.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint DescribeFar(uint expr, in Node syntax, int level)
    {
        // These words stay readable when others are added.
        ReadOnlySpan<ulong> support = GetWideSupport(new ExprId(expr));
        uint rep = expr;
        if (CountPlaces(support) <= (int)ShapeCaptures)
        {
            int row = level * ShapeLevel, last = 0;
            uint kind = (uint)syntax.Tag;
            ulong hash = kind;
            if (syntax.Tag == ExprKind.App)
            {
                uint fn = expr;
                do
                {
                    ref readonly Node p = ref _shapeLoaded[fn];
                    fn = p.A;
                    _shapeStage[row + ++last] = PlaceFar(p.B, support, 0, level);
                } while (last < ShapeSpan && _shapeLoaded[fn].Tag == ExprKind.App && _shapeLoaded[fn].LooseBVars != 0);
                _shapeStage[row + ++last] = PlaceFar(fn, support, 0, level);
                for (int i = last; i > 0; i--) hash = ShapeHash(hash, _shapeStage[row + i]);
            }
            else
            {
                bool projection = syntax.Tag == ExprKind.Proj;
                _shapeStage[row + ++last] = PlaceFar(projection ? syntax.C : syntax.A, support, 0, level);
                if (!projection) _shapeStage[row + ++last] = PlaceFar(syntax.B, support, 1, level);
                _shapeStage[row + ++last] = projection ? syntax.A | ((ulong)syntax.B << 32) : syntax.C | ((ulong)syntax.Binder << 32);
                for (int i = 1; i <= last; i++) hash = ShapeHash(hash, _shapeStage[row + i]);
            }
            rep = InternShape(ref _shapeStage[row], ref _shapeStage[row + last], kind, (uint)hash, NameOf(expr));
        }
        NumberedSlot(expr) = new ShapeMemo { Expr = expr, Rep = rep, Support = 0 };
        return rep;
    }

    // The key of a part and the ranks of its variables among those of the whole
    // term. The body of a binder reads them one further out, and the lowest bit
    // of its relation stands for the bound variable.
    private ulong PlaceFar(uint part, ReadOnlySpan<ulong> support, int bound, int level)
    {
        ref readonly Node c = ref _shapeLoaded[part];
        if (c.LooseBVars == 0) return part;
        uint relation = 0;
        int rank = bound;
        if (c.Tag == ExprKind.BVar && c.LooseBVars > 64)
        {
            int at = (int)c.A - bound;
            for (int i = 0; i < at >> 6; i++) rank += BitOperations.PopCount(support[i]);
            rank += BitOperations.PopCount(ValueStore.LowBits(support[at >> 6], at & 63));
            return ShapeVar | ((ulong)(1u << rank) << 32);
        }
        ulong key;
        ReadOnlySpan<ulong> own;
        if (c.LooseBVars <= 64)
        {
            key = PlaceAny(part, in c, ref _shapeStage[level * ShapeLevel]);
            // The description of the part left its support in the next row.
            own = _shapeStage.AsSpan((level + 1) * ShapeLevel + ShapeOwn, 1);
        }
        else
        {
            ref readonly ShapeMemo m = ref NumberedSlot(part);
            key = m.Expr == part ? m.Rep
                : !Shaped(c.Tag) || level == ShapeDepth || --_shapeBudget < 0 ? part
                : DescribeFar(part, in c, level + 1);
            own = GetWideSupport(new ExprId(part));
        }
        if (bound != 0) relation = (uint)own[0] & 1;
        for (int i = 0; i < support.Length && i < own.Length; i++)
        {
            ulong word = own[i];
            if (bound != 0) word = (word >> 1) | (i + 1 < own.Length ? own[i + 1] << 63 : 0);
            // With all places counted there is nothing left to move.
            relation |= (uint)Ranks(word, support[i]) << rank;
            rank += BitOperations.PopCount(support[i]);
        }
        return key | ((ulong)relation << 32);
    }

    // Whether the representative of a term is unknown or another term.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool MayBeCopy(ExprId expr)
    {
        return !TryNumbered(expr.Value, out uint rep, out _) || rep != expr.Value;
    }

    // The support of a term that was numbered, or zero if it has none or was
    // not. An entry always speaks of the loaded node with that id.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong NumberedSupport(uint expr)
    {
        ref readonly ShapeMemo m = ref ShapeMemoSlot(expr);
        return m.Expr == expr ? m.Support : 0;
    }

    // The representative of a loaded function, and the frame that gives each
    // of its variables the value that the term reads in the same place. The
    // frame has the layout of every trimmed one, so a function made from the
    // representative itself is the same value. Any other term keeps its own.
    internal ExprId Representative(ValueStore store, ExprId expr, ref uint env)
    {
        if (!TryNumbered(expr.Value, out uint rep, out ulong support))
        {
            if (expr.Value >= (uint)_shapeLoaded.Length || _compact) return expr;
            ShapeOfFirst(expr, in _shapeLoaded[expr.Value]);
            if (!TryNumbered(expr.Value, out rep, out support)) return expr;
        }
        if (rep == expr.Value || support == 0) return expr;
        ref readonly Node node = ref _shapeLoaded[rep];
        if (node.LooseBVars > 64) return expr;
        ulong mask = ExactSupport(new ExprId(rep), in node);
        if (mask == 0) return expr;
        // As in TrimEnv, a term past the short masks has a frame of the wide layout.
        bool wide = node.LooseBVars > 31;
        uint made = store.TryFrame(env, support, mask, wide);
        if (made == ValueStore.EmptyEnv && !TryRepresentativeFrame(store, env, support, mask, (int)node.LooseBVars, out made)) return expr;
        env = made;
        return new ExprId(rep);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool TryRepresentativeFrame(ValueStore store, uint env, ulong support, ulong mask, int length, out uint frameId)
    {
        frameId = ValueStore.EmptyEnv;
        // One value for each variable, of which there are at most 64.
        Unsafe.SkipInit(out Inline128<uint> valueBuf);
        Span<uint> values = valueBuf;
        if (!store.TryReadValues(env, support, ref MemoryMarshal.GetReference(values))) return false;
        Unsafe.SkipInit(out Inline128<uint> frameBuf);
        Span<uint> frame = frameBuf;
        int next = 0;
        // The rule of the general walk for both layouts. A wide one has more than eight places.
        if (length <= 8 || 2 * BitOperations.PopCount(mask) >= length)
        {
            for (int i = 0; i < length; i++) frame[i] = (mask >> i & 1) != 0 ? values[next++] : ValueStore.DummyVal;
            frameId = store.EnvFrame(frame[..length]);
        }
        else
        {
            for (; mask != 0; mask &= mask - 1, next++)
            {
                frame[2 * next] = (uint)BitOperations.TrailingZeroCount(mask);
                frame[2 * next + 1] = values[next];
            }
            frameId = store.EnvFrameSparse(frame[..(2 * next)]);
        }
        return true;
    }

    // The pool holds the rows without the rest of their last block. Whole
    // blocks are read and written, and the pool keeps room for them.
    //
    // The table is probed, and no entry gives way to another. If one did, its
    // members would keep their representative in the memo while the next copy
    // got a new one, and every term above them would be split in two as well.
    // A row has at least three words, so the pool starts over, and with it
    // the table and the memo, before two thirds of the slots are in use.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InternShape(ref ulong row, ref ulong last, uint kind, uint hash, uint candidate)
    {
        // The first word holds the length, so a row that agrees over its own
        // length is equal.
        nint length = (Unsafe.ByteOffset(ref row, ref last) >>> 3) + 1;
        row = kind | ((ulong)length << 32);
        ref ShapeEntry table = ref MemoryMarshal.GetArrayDataReference(_shapeTable);
        uint epoch = _shapeEpoch;
        nuint slot = (nuint)hash & ((1u << ShapeBits) - 1);
        ref ShapeEntry e = ref Unsafe.Add(ref table, slot);
        while (e.Epoch == epoch)
        {
            if (e.Hash == hash && SameRow(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeWords), e.Start), ref row, length))
            {
                // Another member came first, so a check of this term may
                // find a judgment. The bit is a hint that only asks for a
                // lookup by the full key.
                _store.MarkCheckedOpen(new ExprId(candidate));
                return e.Rep;
            }
            slot = (slot + 1) & ((1u << ShapeBits) - 1);
            e = ref Unsafe.Add(ref table, slot);
        }
        if (_shapeWords.Length - _shapeWordCount < ShapeRow) return AddShapeGrown(ref row, length, hash, candidate);
        AddShape(ref row, length, hash, candidate, ref e);
        return candidate;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void AddShape(ref ulong row, nint length, uint hash, uint candidate, ref ShapeEntry e)
    {
        int start = _shapeWordCount;
        ref ulong target = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeWords), start);
        nint i = 0;
        do
        {
            Vector256.LoadUnsafe(ref row, (nuint)i).StoreUnsafe(ref target, (nuint)i);
        } while ((i += 4) < length);
        _shapeWordCount = start + (int)length;
        e = new ShapeEntry { Hash = hash, Epoch = _shapeEpoch, Rep = candidate, Start = start };
    }

    // The pool had no room for the row. It may have started over with an empty
    // table, so the free slot is searched again. The parts of the row still
    // name loaded terms that represent them, whatever the memo now holds.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint AddShapeGrown(ref ulong row, nint length, uint hash, uint candidate)
    {
        GrowShapeWords();
        uint slot = hash & ((1u << ShapeBits) - 1);
        while (_shapeTable[slot].Epoch == _shapeEpoch) slot = (slot + 1) & ((1u << ShapeBits) - 1);
        AddShape(ref row, length, hash, candidate, ref _shapeTable[slot]);
        return candidate;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool SameRow(ref ulong known, ref ulong row, nint length)
    {
        nint i = 0;
        while (true)
        {
            uint differ = Vector256.ExtractMostSignificantBits(
                Vector256.Equals(Vector256.LoadUnsafe(ref known, (nuint)i), Vector256.LoadUnsafe(ref row, (nuint)i))) ^ 15;
            if (differ != 0) return i + BitOperations.TrailingZeroCount(differ) >= length;
            if ((i += 4) >= length) return true;
        }
    }

    // Twice the room, or a new epoch at the limit.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowShapeWords()
    {
        if (_shapeWords.Length < ShapeWords)
        {
            _retired.Add(_shapeWords);
            _shapeWords = ValueStore.GrownPrefix(_shapeWords, _shapeWords.Length * 2, _shapeWordCount);
        }
        else
        {
            ClearShapes();
            // The description in progress goes on to fill the new epoch.
            _shapesUsed = true;
        }
    }

    // One bit per loose variable, or zero if an index passes 63.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong ExactSupport(ExprId expr, in Node syntax)
        => (syntax.Flags & ExprTraits.InlineSupportOverflow) == 0
            ? (uint)syntax.Flags >> 4
            : FewSupport(expr, in syntax);

    // The flags of an overflowing term still name one or two variables.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong FewSupport(ExprId expr, in Node syntax)
    {
        uint code = ((uint)syntax.Flags >> 5) & 31u;
        if (code == ExprArena.OverflowCaptureMany) return ExactSupportOverflow(expr, in syntax);
        ulong last = 1UL << (int)(syntax.LooseBVars - 1);
        return code == ExprArena.OverflowCaptureSingle ? last : last | (1UL << (int)code);
    }

    // A set wide marker is conservative, so those terms use their wide support.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ulong ExactSupportOverflow(ExprId expr, in Node syntax)
    {
        uint support = _a.SupportAt(expr.Value, syntax.Flags);
        if ((support & ExprArena.SupportWideBit) == 0) return support;
        return syntax.LooseBVars <= 64 ? GetWide1Support(expr) : 0;
    }

    // Name each variable of the subset by its rank in the whole support.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong Ranks(ulong subset, ulong support)
        => System.Runtime.Intrinsics.X86.Bmi2.X64.IsSupported
            ? System.Runtime.Intrinsics.X86.Bmi2.X64.ParallelBitExtract(subset, support)
            : RanksPortable(subset, support);

    internal static uint RanksPortable(ulong subset, ulong support)
    {
        uint ranks = 0;
        for (int i = 0; support != 0; i++, support &= support - 1)
            if ((subset & support & (0 - support)) != 0) ranks |= 1u << i;
        return ranks;
    }

    // Most failed comparisons differ in the innermost binding. When the
    // term reads variable 0 and both environments end in a push, unequal
    // values there already decide what SameBindings would return.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TopBindingsDiffer(in Node syntax, uint env, uint other)
    {
        if ((syntax.Flags & ExprTraits.InlineSupportOverflow) != 0 || (((uint)syntax.Flags >> 4) & 1u) == 0)
            return false;
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(_store.Envs);
        ref readonly EnvNode a = ref Unsafe.Add(ref envBase, (nint)env);
        ref readonly EnvNode b = ref Unsafe.Add(ref envBase, (nint)other);
        return ((a.Meta | b.Meta) & EnvNode.FrameBit) == 0 && a.B != b.B;
    }

    private bool SameBindings(ExprId expr, in Node syntax, uint env, uint other)
    {
        // The short walk usually stops on the first binding. Reserve
        // the agreement table for terms with more distant captures.
        if ((syntax.Flags & ExprTraits.InlineSupportOverflow) == 0)
            return _store.EnvsAgreeOnSupport(env, other, (uint)syntax.Flags >> 4);
        return SameBindingsOverflow(expr, in syntax, env, other);
    }

    // Most terms keep their support inline and need only the call above.
    // Keep the overflow cases out of line so that call needs no saved registers.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool SameBindingsOverflow(ExprId expr, in Node syntax, uint env, uint other)
    {
        uint support = _a.SupportAt(expr.Value, syntax.Flags);
        if ((support & ExprArena.SupportWideBit) == 0)
            return _store.AgreeOnCaptures(env, other, support);

        if (syntax.LooseBVars <= 64)
            return _store.AgreeOnCaptures(env, other, GetWide1Support(expr));
        ReadOnlySpan<ulong> words = GetWideSupport(expr);
        return words.Length == 1
            ? _store.AgreeOnCaptures(env, other, words[0])
            : _store.EnvsAgreeOnWideSupport(env, other, words);
    }
#else
    {
        int id;
#if !DIESIS_V3
        id = _store.FindClosure(expr, env, sub, out uint bucket);
        if (id != 0) return id;
#endif
        id = _store.RecentClosure(expr, sub);
        if (id != 0)
        {
            ref readonly ValueStore.Closure other = ref _store.Graph[id];
            if (other.Expr == expr.Value && other.Sub == sub && EnvsAgreeOnExprSupport(expr, env, other.Env))
                return id;
        }
#if DIESIS_V3
        // Identical captures can satisfy the request before probing the
        // full table. Keep every exact entry for shared subexpressions.
        id = _store.FindClosure(expr, env, sub, out uint bucket);
        if (id != 0) return id;
#endif
        return create ? _store.AddClosure(expr, env, sub, bucket) : 0;
    }
#endif
}
#endif
