// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_GRAPH
using System;
#if DIESIS_V5
using System.Diagnostics;
using System.Numerics;
#endif
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
#if DIESIS_V5
using System.Runtime.Intrinsics;
#endif

namespace Diesis;

internal partial class ValueStore
{
    // An unreduced closure is a node of the source DAG paired with its captures.
    // The children are implicit: follow the source edges in that environment.
    // Forcing may erase arguments. It can fill Value, never CheckedType. Both are
    // DummyVal, which is zero and names no value, until they are known.
    internal struct Closure
    {
        internal uint Expr, Env, Sub;
        internal uint Value, CheckedType;
        internal int MaxOrder;
        internal uint Parameters;
#if DIESIS_V4
        internal int Previous;
#endif
    }

    // Eight bytes to a place in V5. The number of a closure is the place of its first.
    internal ClosureUnit[] ClosureUnits;

    // The closures by their numbers.
    internal Closures Graph
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => new(ClosureUnits);
    }

    /// <summary>The closure with this number, which must be one of this store. As <see cref="ValueAt"/>.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref Closure ClosureAt(int id)
    {
        Debug.Assert((uint)id < (uint)ClosureUnits.Length, "A closure of another store.");
        return ref Closures.At(ref Table.First(in ClosureUnits), (nuint)(uint)id);
    }

    /// <summary>The same for a number that is extended already.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref Closure ClosureAt(nint id)
    {
        Debug.Assert((nuint)id < (uint)ClosureUnits.Length, "A closure of another store.");
        return ref Closures.At(ref Table.First(in ClosureUnits), id);
    }

    private int[] _graphIndex;
    private int[] _recentClosure;
    // The number of the newest closure, or zero.
    private int _lastClosure;
    internal int LastClosure => _lastClosure;
    internal int GraphCount => (int)((uint)_lastClosure / Closures.Step);

#if DIESIS_V5
    // The node that an exact expression and environment resolved to under
    // the empty substitution. Within one epoch environments are append-only
    // and a node is never removed, so the handle stays one that DemandNode
    // may return for the pair. Every reset advances the epoch.
    internal struct ExactClosure
    {
        // Env and Epoch together are what Stamped gives.
        internal uint Expr, Env, Epoch;
        internal int Closure;
        internal ulong StampedEnv
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            readonly get => Unsafe.As<uint, ulong>(ref Unsafe.AsRef(in Env));
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            set => Unsafe.As<uint, ulong>(ref Env) = value;
        }
    }

    private ExactClosure[] _exactClosures = [];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ExactClosureHashDoubled(uint expr, uint env) => unchecked(expr + env * 8);

    // The place itself, for tests that fill an entry on their own.
    private static uint ExactClosureHash(uint expr, uint env) => ExactClosureHashDoubled(expr, env) >> 1;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref ExactClosure ExactClosureSlot(ExprId expr, uint env)
        => ref Table.AtDoubledField(in _exactClosures, ExactClosureHashDoubled(expr.Value, env) & _exactMask);

    // The same in two parts, for Table.AfterDoubled.
    internal ref ExactClosure ExactClosureSlots
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => ref Table.Before(in _exactClosures);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal nint ExactClosurePlace(ExprId expr, uint env) => (nint)(ExactClosureHashDoubled(expr.Value, env) & _exactMask);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int ExactClosureFor(ExprId expr, uint env)
    {
        ref ExactClosure slots = ref ExactClosureSlots;
        nint place = ExactClosurePlace(expr, env);
        return Table.AfterDoubled(ref slots, place).Expr == expr.Value && Table.AfterDoubled(ref slots, place).StampedEnv == Stamped(env) ? Table.AfterDoubled(ref slots, place).Closure : 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void RememberExactClosure(ExprId expr, uint env, int closure)
    {
        ref ExactClosure slots = ref ExactClosureSlots;
        nint place = ExactClosurePlace(expr, env);
        Table.AfterDoubled(ref slots, place).Expr = expr.Value;
        Table.AfterDoubled(ref slots, place).StampedEnv = Stamped(env);
        Table.AfterDoubled(ref slots, place).Closure = closure;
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

    // The first end of a key that leaves too little room behind it, and the number of the last
    // node there is room for. Both are set whenever their array is another one.
    private int _captureLimit = 4096 - CaptureRoom;
    private int _closureLimit;

    private void SetClosureLimits()
    {
        _captureLimit = _captures.Length - CaptureRoom;
        _closureLimit = ClosureUnits.Length - Closures.Step;
    }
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
        => ref Unsafe.Add(ref Table.First(in _captures), (nint)(env & ~CaptureTag) + 1);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowCaptures(int used)
    {
        // The words before that include a staged key.
        long required = (long)used + CaptureRoom + 1;
        if (required > Array.MaxLength) throw StoreFull("closure captures", Array.MaxLength);
        uint[] old = _captures;
        _captures = GrownPrefix(old, NextPoolCapacity(old.Length, (int)required), used);
        SetClosureLimits();
        _retired.Add(old);
    }

    // Where the lanes of a block go that a set of eight picks: first those of
    // ascending positions, then the same for a block that is stored backwards.
    // Lanes behind the picked ones hold anything.
    private static readonly ulong[] PickedLanes = MakePickedLanes();
    private ulong[] _pickedLanes = PickedLanes;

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
    private static void PickBlock(ref uint block, ref ulong lanes, ref uint target)
        => System.Runtime.Intrinsics.X86.Avx2.PermuteVar8x32(
            Vector256.LoadUnsafe(ref block),
            System.Runtime.Intrinsics.X86.Avx2.ConvertToVector256Int32(
                Vector128.CreateScalarUnsafe(lanes).AsByte()).AsUInt32()).StoreUnsafe(ref target);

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
        // Counted from the end up to zero, so that the addition is the test as well.
        nint at = Unsafe.ByteOffset(ref end, ref first);
        do
        {
            hash = System.Runtime.Intrinsics.X86.Sse42.X64.Crc32(hash, Unsafe.As<uint, ulong>(ref Unsafe.AddByteOffset(ref end, at)));
            at += 2 * sizeof(uint);
        } while (at < 0);
        return (uint)hash;
    }

    // The node of a shape under the values that the environment gives to the
    // support, in ascending order. The support is not empty. A negative answer means
    // that the environment lacks a value.
    //
    // The values are staged behind the published keys. Nothing refers to them
    // before a new node moves the count, and everything that can throw comes
    // before the first published write. There is always room for the largest
    // key, because a key is only published once there is room for the next.
    //
    // A view keeps a block of room before each of its halves, so the block that
    // ends at any of its values lies in the buffer.
    internal int FindOrAddCaptured(uint expr, uint env, ulong support)
    {
        if (env != _flat.EnvId) return FindOrAddCapturedNewView(expr, env, support);
        if (!PicksBlocks) goto Other;
        // Every call here ends the method, and the two halves of the support are
        // read one after the other. Few enough values are alive at any time to
        // need no saved register.
        ref uint end = ref Table.AtField(in _captures, (nint)_captureCount + 1);
        // The cut looks at eight bits of the count only, and the shift below at six.
        nuint pushes = (nuint)(uint)_flat.PushLen;
        if (pushes >= 64) goto Other;
        ulong near = System.Runtime.Intrinsics.X86.Bmi2.X64.ZeroHighBits(support, pushes);
        if (near != 0)
        {
            ref ulong lanes = ref Table.Before(in _pickedLanes);
            ref uint block = ref Table.AtField(in _flatPool, (nint)_flat.Top - 7);
            while (true)
            {
                nuint set = (byte)near;
                PickBlock(ref block, ref Unsafe.Add(ref Table.After(ref lanes, 256), set), ref end);
                end = ref Unsafe.Add(ref end, (nint)(uint)BitOperations.PopCount((uint)set));
                if ((near >>= 8) == 0) break;
                block = ref Unsafe.Subtract(ref block, 8);
            }
        }
        // Read again: a value kept over the loop above would need a saved register.
        int pushed = _flat.PushLen;
        ulong far = support >> pushed;
        if (far != 0)
        {
            int above = 63 - BitOperations.LeadingZeroCount(far);
            int first = _flat.BaseStart;
            if (above >= _flat.BaseLen)
            {
                // A sparse frame lists pairs of a position and a value. The
                // ranks of the wanted positions among those it has give the
                // pairs, and the value is the second word of each.
                ref readonly EnvNode frame = ref EnvNodes.At(ref Table.First(in EnvUnits), (nint)_flat.BaseEnv);
                ulong has = frame.Meta >> EnvNode.SparseShift;
                if (!frame.IsSparse || above >= EnvNode.SparseWidth || (far & ~has) != 0) goto Other;
                far = System.Runtime.Intrinsics.X86.Bmi2.X64.ParallelBitDeposit(
                    System.Runtime.Intrinsics.X86.Bmi2.X64.ParallelBitExtract(far, has), 0xAAAA_AAAA_AAAA_AAAAUL);
                first = (int)frame.A;
            }
            // Whole blocks are read, which the end of the pool may not hold.
            if (first > EnvPool.Length - MaxCaptures) goto Other;
            ref uint held = ref Unsafe.Add(ref Table.First(in EnvPool), (nint)first);
            ref ulong lanes = ref Table.Before(in _pickedLanes);
            while (true)
            {
                nuint set = (byte)far;
                PickBlock(ref held, ref Unsafe.Add(ref Table.After(ref lanes, 0), set), ref end);
                end = ref Unsafe.Add(ref end, (nint)(uint)BitOperations.PopCount((uint)set));
                if ((far >>= 8) == 0) break;
                held = ref Unsafe.Add(ref held, 8);
            }
        }

        ref uint staged = ref Table.AtField(in _captures, (nint)_captureCount + 1);
        uint hash = WordsHash(unchecked(expr * 0x9E3779B1u), ref staged, ref end);
        int count = (int)(Unsafe.ByteOffset(ref staged, ref end) >>> 2);
        int id = Table.AtField(in _graphIndex, (nint)(hash & _graphMask));
        if (id != 0)
        {
            ref readonly Closure n = ref Closures.At(ref Table.First(in ClosureUnits), (nuint)(uint)id);
            if (n.Expr == expr && n.Sub == CaptureTag
                && SameBlocks(ref Table.AtField(in _captures, (nint)(n.Env & ~CaptureTag) + 1),
                    ref staged, count)) return id;
            return FindOrAddBehind(expr, hash, count, id);
        }
        return AddCaptured(expr, hash, count);

    Other:
        // The environment of the view. Not taken from the argument, which would hold a register all the way.
        return FindOrAddCapturedOneByOne(expr, _flat.EnvId, support, create: true);
    }

    // The search goes on behind the first node of a chain.
    [MethodImpl(NativeCode.MayInlineOnlyThere)]
    private int FindOrAddBehind(uint expr, uint hash, int count, int id)
    {
        ref uint staged = ref Table.AtField(in _captures, (nint)_captureCount + 1);
        ref ClosureUnit graph = ref Table.Before(in ClosureUnits);
        while ((id = Closures.After(ref graph, (nuint)(uint)id).Previous) != 0)
        {
            ref readonly Closure n = ref Closures.After(ref graph, (nuint)(uint)id);
            if (n.Expr == expr && n.Sub == CaptureTag
                && SameBlocks(ref Table.AtField(in _captures, (nint)(n.Env & ~CaptureTag) + 1),
                    ref staged, count)) return id;
        }
        return AddCaptured(expr, hash, count);
    }

    // The same after the view of the environment was built.
    private int FindOrAddCapturedNewView(uint expr, uint env, ulong support)
    {
        if (EnvNodes.At(ref Table.First(in EnvUnits), (nint)env).IsFrame) return FindOrAddCapturedOneByOne(expr, env, support, create: true);
        if (!TryBuildFlatEnv(env)) return FindOrAddCapturedBehindView(expr, env, support);
        return FindOrAddCaptured(expr, env, support);
    }

    // The same for an environment whose view takes more than a plain walk.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int FindOrAddCapturedBehindView(uint expr, uint env, ulong support)
    {
        SyncFlatEnvOther(env);
        return env == _flat.EnvId
            ? FindOrAddCaptured(expr, env, support)
            : FindOrAddCapturedOneByOne(expr, env, support, create: true);
    }

    // The same for an environment that does not lie in blocks, and for a node that is not to be made.
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal int FindOrAddCapturedOneByOne(uint expr, uint env, ulong support, bool create)
    {
        ref uint staged = ref Table.AtField(in _captures, (nint)_captureCount + 1);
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
        ref int head = ref Table.At(index, (nint)(hash & (uint)(index.Length - 1)));
        ref ClosureUnit graph = ref Table.Before(in ClosureUnits);
        for (int id = head; id != 0;)
        {
            ref readonly Closure n = ref Closures.After(ref graph, (nuint)(uint)id);
            if (n.Expr == expr && n.Sub == CaptureTag
                && SameBlocks(ref Table.AtField(in _captures, (nint)(n.Env & ~CaptureTag) + 1),
                    ref staged, (int)(Unsafe.ByteOffset(ref staged, ref end) >>> 2))) return id;
            id = n.Previous;
        }
        return create ? AddCaptured(expr, hash, (int)(Unsafe.ByteOffset(ref staged, ref end) >>> 2)) : 0;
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
            if (count <= 8)
                return System.Runtime.Intrinsics.X86.Bmi2.IsSupported
                    ? System.Runtime.Intrinsics.X86.Bmi2.ZeroHighBits(differ, (uint)count) == 0
                    : LowBitsPortable(differ, count) == 0;
            if (differ != 0) return false;
            stored = ref Unsafe.Add(ref stored, 8);
            staged = ref Unsafe.Add(ref staged, 8);
            count -= 8;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int AddCaptured(uint expr, uint hash, int count)
    {
        int start = _captureCount;
        int next = start + 1 + count;
        if (next >= _captureLimit || _lastClosure >= _closureLimit) return AddCapturedAfterGrowth(expr, hash, count);
        // Behind the count this is still a staged word.
        Unsafe.Add(ref Table.First(in _captures), (nint)start) = hash;
        int added = _lastClosure += Closures.Step;
        _captureCount = next;
        // Found again from the hash. A caller that kept it would save one more register on every search.
        ref int head = ref Table.AtField(in _graphIndex, (nint)(hash & _graphMask));
        Closures.At(ref Table.First(in ClosureUnits), (nuint)(uint)added) =
            new Closure { Expr = expr, Env = (uint)start | CaptureTag, Sub = CaptureTag, Previous = head };
        head = added;
        return added;
    }

    // The same where one of the arrays is full. The key stays staged, because a
    // grown pool keeps the words up to the end of the key.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int AddCapturedAfterGrowth(uint expr, uint hash, int count)
    {
        int start = _captureCount;
        int next = start + 1 + count;
        if (_captures.Length - next <= CaptureRoom) GrowCaptures(next);
        // Behind the count this is still a staged word.
        _captures[start] = hash;
        uint bucket = hash & (uint)(_graphIndex.Length - 1);
        // Growth replaces the index, so the place comes before the array.
        if (_lastClosure + Closures.Step == ClosureUnits.Length) bucket = GrowGraph(new ExprId(expr), (uint)start | CaptureTag, CaptureTag);
        ref int head = ref _graphIndex[bucket];
        int added = _lastClosure += Closures.Step;
        _captureCount = next;
        ClosureAt(added) = new Closure { Expr = expr, Env = (uint)start | CaptureTag, Sub = CaptureTag, Previous = head };
        head = added;
        return added;
    }

    // The same values without a search, in blocks, or false if one is missing or
    // the environment does not lie in blocks. The target has room for a whole
    // block behind the last value. A push needs its view first.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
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
            ref readonly EnvNode frame = ref EnvNodes.At(ref Table.First(in EnvUnits), (nint)origin);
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
            held = ref Unsafe.Add(ref Table.First(in EnvPool), (nint)first);
        }
        ref ulong lanes = ref Table.First(in _pickedLanes);
        if (near != 0)
        {
            ref uint block = ref Table.AtField(in _flatPool, (nint)_flat.Top - 7);
            do
            {
                uint set = (byte)near;
                PickBlock(ref block, ref Unsafe.Add(ref lanes, 256 + (nint)set), ref target);
                target = ref Unsafe.Add(ref target, (nint)(uint)BitOperations.PopCount(set));
                block = ref Unsafe.Subtract(ref block, 8);
            } while ((near >>= 8) != 0);
        }
        while (far != 0)
        {
            uint set = (byte)far;
            PickBlock(ref held, ref Unsafe.Add(ref lanes, (nint)set), ref target);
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
    internal uint TryFrame(uint env, ulong support, ulong places, bool wide)
    {
        int count = BitOperations.PopCount(places);
        int length = 64 - BitOperations.LeadingZeroCount(places);
        if (length < 2 || !PicksBlocks || EnvPool.Length - EnvPoolCount < 2 * MaxCaptures + 16) return EmptyEnv;
        bool dense = 2 * count >= length || (length <= 8 && !wide);
        if (env != _flat.EnvId)
        {
            ref readonly EnvNode head = ref EnvNodes.At(ref Table.First(in EnvUnits), (nint)env);
            if (!head.IsFrame) SyncFlatEnv(env);
            else if (!dense && head.IsSparse && support == places && head.B == (uint)count
                && length <= EnvNode.SparseWidth && head.Meta >> EnvNode.SparseShift == (uint)places)
                return env;
        }
        ref uint value = ref Table.AtField(in _captures, (nint)_captureCount + 1);
        if (!TryPickValues(env, support, ref value)) return EmptyEnv;
        ref uint frame = ref Unsafe.Add(ref Table.First(in EnvPool), (nint)EnvPoolCount);
        if (dense)
        {
            for (nint at = 0; at < length; at += 8) Vector256<uint>.Zero.StoreUnsafe(ref Unsafe.Add(ref frame, at));
            do
            {
                Unsafe.Add(ref frame, Bits.Lowest(places)) = value;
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
        if (env != _flat.EnvId && !EnvAt(env).IsFrame) SyncFlatEnv(env);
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
            ref uint top = ref Table.AtField(in _flatPool, _flat.Top);
            for (int i; (i = BitOperations.TrailingZeroCount(support)) < pushed; support &= support - 1)
            {
                target = Unsafe.Add(ref top, -(nint)i);
                target = ref Unsafe.Add(ref target, 1);
            }
            if (support == 0) return true;
        }
        int width = 64 - BitOperations.LeadingZeroCount(support) - pushed;
        ref readonly EnvNode frame = ref EnvAt(flat ? _flat.BaseEnv : env);
        if (frame.IsSparse && width <= EnvNode.SparseWidth)
        {
            // A sparse frame lists its bindings in order. The bitmap of the first
            // positions gives the place of each, as in TryLookupSparseFrame.
            uint wanted = (uint)(support >> pushed);
            uint held = frame.Meta >> EnvNode.SparseShift;
            if ((wanted & ~held) != 0) return false;
            ref uint pairs = ref Table.AtField(in EnvPool, (nint)frame.A + 1);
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
            ref uint first = ref Table.AtField(in EnvPool, (nint)frame.A);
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
            ref uint pair = ref Table.AtField(in EnvPool, (nint)frame.A);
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
#if DIESIS_V5
        bucket = ClosureHash(expr.Value, env, sub) & _graphMask;
#else
        uint mask = (uint)_graphIndex.Length - 1;
        bucket = OpenExact(expr.Value, env, sub) & mask;
#endif
#if DIESIS_V4
        // The stable node is also its exact index entry. A miss leaves the
        // bucket ready for insertion without searching for an empty slot.
#if DIESIS_V5
        int id = Unsafe.Add(ref Table.First(in _graphIndex), (nint)bucket);
        ref ClosureUnit graphBase = ref Table.Before(in ClosureUnits);
        while (id != 0)
        {
            ref readonly Closure n = ref Closures.After(ref graphBase, id);
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            id = n.Previous;
        }
#else
        int id = _graphIndex[bucket];
        while (id != 0)
        {
            ref readonly Closure n = ref ClosureAt(id);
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
            ref readonly Closure n = ref ClosureAt(id);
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
        return ref Table.AtField(in _recentClosure, (nint)(RecentPlace(expr.Value, sub) & _recentMask));
    }
#else
    internal int RecentClosure(ExprId expr, uint sub)
        => _recentClosure[RecentPlace(expr.Value, sub) & (uint)(_recentClosure.Length - 1)];
#endif

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FindOrAddClosureNoRecent(ExprId expr, uint env, uint sub)
    {
        uint bucket = ClosureHash(expr.Value, env, sub) & _graphMask;
        ref int idxSlot = ref Table.AtField(in _graphIndex, (nint)bucket);
        ref ClosureUnit graph = ref Table.Before(in ClosureUnits);
        nuint id = (nuint)(uint)idxSlot;
        while (id != 0)
        {
            if (Closures.After(ref graph, id).Expr == expr.Value && Closures.After(ref graph, id).Env == env
                && Closures.After(ref graph, id).Sub == sub) return (int)id;
            id = (nuint)(uint)Closures.After(ref graph, id).Previous;
        }
        int next = _lastClosure + Closures.Step;
        if (next < ClosureUnits.Length)
        {
            _lastClosure = next;
            Closures.After(ref graph, (nuint)(uint)next) =
                new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
            idxSlot = next;
            return next;
        }
        return AddClosureGrowNoRecent(expr, env, sub);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int AddClosureGrowNoRecent(ExprId expr, uint env, uint sub)
    {
        uint bucket = GrowGraph(expr, env, sub);
        int id = _lastClosure += Closures.Step;
        ref int idxSlot = ref Unsafe.Add(ref Table.First(in _graphIndex), (nint)bucket);
        Closures.At(ref Table.First(in ClosureUnits), (nuint)(uint)id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        return id;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FindOrAddClosure(ExprId expr, uint env, uint sub, ref int recent)
    {
        uint bucket = ClosureHash(expr.Value, env, sub) & _graphMask;
        ref int idxSlot = ref Table.AtField(in _graphIndex, (nint)bucket);
        ref ClosureUnit graph = ref Table.Before(in ClosureUnits);
        nuint id = (nuint)(uint)idxSlot;
        while (id != 0)
        {
            if (Closures.After(ref graph, id).Expr == expr.Value && Closures.After(ref graph, id).Env == env
                && Closures.After(ref graph, id).Sub == sub) return (int)id;
            id = (nuint)(uint)Closures.After(ref graph, id).Previous;
        }
        int next = _lastClosure + Closures.Step;
        if (next < ClosureUnits.Length)
        {
            _lastClosure = next;
            Closures.After(ref graph, (nuint)(uint)next) =
                new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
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
        int id = _lastClosure += Closures.Step;
        ref int idxSlot = ref Unsafe.Add(ref Table.First(in _graphIndex), (nint)bucket);
        Closures.At(ref Table.First(in ClosureUnits), (nuint)(uint)id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        recent = id;
        return id;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int AddClosureNoRecent(ExprId expr, uint env, uint sub, uint bucket)
    {
        if (_lastClosure + Closures.Step == ClosureUnits.Length) bucket = GrowGraph(expr, env, sub);
        int id = _lastClosure += Closures.Step;
        ref int idxSlot = ref Unsafe.Add(ref Table.First(in _graphIndex), (nint)bucket);
        Closures.At(ref Table.First(in ClosureUnits), id) =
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
        if (_lastClosure + Closures.Step == ClosureUnits.Length) bucket = GrowGraph(expr, env, sub);
        int id = _lastClosure += Closures.Step;
#if DIESIS_V5
        ref int idxSlot = ref Unsafe.Add(ref Table.First(in _graphIndex), (nint)bucket);
        Closures.At(ref Table.First(in ClosureUnits), id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        recent = id;
#else
#if DIESIS_V4
        ClosureAt(id) = new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = _graphIndex[bucket] };
#else
        ClosureAt(id) = new Closure { Expr = expr.Value, Env = env, Sub = sub };
#endif
        _graphIndex[bucket] = id;
        _recentClosure[RecentPlace(expr.Value, sub) & (uint)(_recentClosure.Length - 1)] = id;
#endif
        return id;
    }

    // The next length of the graph and of its index. The index has twice as many slots, a power of two,
    // also where the last graph is a little shorter.
    internal static (int Graph, int Index) GrownGraph(int length)
    {
        int wanted = (int)Math.Min(MaxTableSlots / 2, (long)length * (length < 131_072 ? 4 : 2));
        return (Math.Min(Closures.Most, wanted), wanted * 2);
    }

    private uint GrowGraph(ExprId expr, uint env, uint sub)
    {
        if (Graph.Length >= Closures.Most) throw StoreFull("closure graph", Graph.Length);
#if DIESIS_V5
        int oldLen = Graph.Length;
        (int newGraphLen, int newIndexLen) = GrownGraph(oldLen);
        _retired.Add(ClosureUnits);
        _retired.Add(_graphIndex);
        ClosureUnits = GrownPrefix(ClosureUnits, newGraphLen * Closures.Step, _lastClosure + Closures.Step);
        SetClosureLimits();
        var next = LargePages.NewArray<int>(newIndexLen);
#else
        Array.Resize(ref ClosureUnits, ClosureUnits.Length * 2);
        var next = LargePages.NewArray<int>(_graphIndex.Length * 2);
#endif
        uint mask = (uint)next.Length - 1;
#if DIESIS_V5
        ref ClosureUnit gBase = ref Table.Before(in ClosureUnits);
        ref int nBase = ref MemoryMarshal.GetArrayDataReference(next);
        int gCount = _lastClosure;
        for (int i = Closures.Step; i <= gCount; i += Closures.Step)
        {
            ref Closure n = ref Closures.After(ref gBase, i);
            uint j = StoredHash(n.Expr, n.Env, n.Sub) & mask;
            n.Previous = Unsafe.Add(ref nBase, (nint)j);
            Unsafe.Add(ref nBase, (nint)j) = i;
        }
#else
        for (int i = Closures.Step; i <= _lastClosure; i += Closures.Step)
        {
            ref readonly Closure n = ref ClosureAt(i);
#if DIESIS_V5
            uint j = ClosureHash(n.Expr, n.Env, n.Sub) & mask;
#else
            uint j = OpenExact(n.Expr, n.Env, n.Sub) & mask;
#endif
#if DIESIS_V4
            ClosureAt(i).Previous = next[j];
#else
            while (next[j] != 0) j = (j + 1) & mask;
#endif
            next[j] = i;
        }
#endif
        _graphIndex = next;
#if DIESIS_V5
        SetMasks();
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
        CheckClosure(ref Closures.At(ref Table.First(in ClosureUnits), id), type, order, parameters);
    }

    // The same for a caller that holds the node, as it stands in the graph now.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void CheckClosure(ref Closure n, uint type, int order, uint parameters)
    {
        MarkCheckedOpen(new ExprId(n.Expr));
#if DIESIS_PLACES
        if (n.CheckedType != 0) Places.FoundAgain(n.CheckedType, type);
#endif
        n.CheckedType = type;
        n.MaxOrder = order;
        n.Parameters = parameters;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void ForceClosure(int id, uint value) => ClosureAt(id).Value = value;
#else
    internal void CheckClosure(int id, uint type, int order, uint parameters)
    {
        ref Closure n = ref ClosureAt(id);
        _checkedOpenBits[(n.Expr >> 6) & (uint)InferCheckOpenSupMask] |= 1UL << (int)n.Expr;
        if (n.CheckedType == 0) _inferCheckOpenExactCount++;
        n.CheckedType = type;
        n.MaxOrder = order;
        n.Parameters = parameters;
    }

    internal void ForceClosure(int id, uint value)
    {
        ref Closure node = ref ClosureAt(id);
        if (node.Value == 0) _evalOpenExactCount++;
        node.Value = value;
    }
#endif

    // Every pushed binding has one identity for this session. Frames are
    // already interned by content. An id can only be reused after a reset.
    // V5 keeps the first child on its parent and indexes only siblings.
#if DIESIS_V5
    // Each sibling already stores its parent and bound value. Neither changes
    // during a session. Zero is the empty environment, never a child. ResetGraph
    // clears the index before the next session can reuse an id.
    private uint[] _pushSlots;
    private int _pushCount;

    // Store push depth above the base frame in bits 3..31 of Meta (0 on overflow).
    // SyncFlatEnv uses this to allocate and fill the flat view in a single pass.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint PushMetaFrom(in EnvNode p, nuint value)
    {
        // One more than the parent's depth, which is 0 for a frame. A depth too large for its bits, and one
        // that is 0 below a binding, stay 0. The sparse bit stands on frames only.
        uint meta = p.Meta;
        if ((meta & EnvNode.FrameBit) != 0) meta = (meta & EnvNode.OpenBit) + EnvNode.OnePush;
        else if (meta >= EnvNode.OnePush) meta += EnvNode.OnePush;
        return meta | ((ValNodes.At(ref Table.First(in NodeUnits), value).Meta / (ValNode.OpenBit / EnvNode.OpenBit)) & EnvNode.OpenBit);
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
        ref EnvUnit envBase = ref Table.Before(in EnvUnits);
        ref EnvNode parentNode = ref EnvNodes.After(ref envBase, (nuint)parent);
        uint first = parentNode.FirstChild;
        if (first == 0)
        {
            uint meta = PushMetaFrom(in parentNode, value);
            uint id = AllocEnv();
            ref EnvUnit newBase = ref Table.Before(in EnvUnits);
            EnvNodes.After(ref newBase, (nuint)id) = new EnvNode
            {
                Meta = meta,
                A = parent, B = value,
            };
            EnvNodes.After(ref newBase, (nuint)parent).FirstChild = id;
            AdvanceFlatEnv(parent, id, value);
            return id;
        }
        if (EnvNodes.After(ref envBase, (nuint)first).B == value)
        {
            AdvanceFlatEnv(parent, first, value);
            return first;
        }
        return InternOverflow(parent, value);
    }

    // The numbers come in at the width of an address.
    [MethodImpl(NativeCode.Inline)]
    private uint InternOverflow(nuint parent, nuint value)
    {
        ref uint slots = ref Table.Before(in _pushSlots);
        nint bucket = (nint)((Hash2((uint)parent, (uint)value) >> 1) & _pushMask);
        uint id;
        while ((id = Table.After(ref slots, bucket)) != 0)
        {
            ref readonly EnvNode child = ref EnvNodes.At(ref Table.First(in EnvUnits), (nuint)id);
            if (child.A == (uint)parent && child.B == (uint)value)
            {
                if ((uint)parent != _flat.EnvId) return id;
                goto Advance;
            }
            bucket = (bucket + 1) & (nint)_pushMask;
        }

        id = (uint)NextEnv;
        if ((int)id >= _pushLimit
            || ((uint)parent == _flat.EnvId && _flat.PushLen == _flatStride))
            return GrowOverflow((uint)parent, (uint)value);
        uint meta = PushMetaFrom(in EnvNodes.At(ref Table.First(in EnvUnits), parent), value);
        NextEnv = (int)id + EnvNodes.Step;
        ref EnvUnit envs = ref Table.Before(in EnvUnits);
        EnvNodes.After(ref envs, (nuint)id).Meta = meta;
        EnvNodes.After(ref envs, (nuint)id).FirstChild = 0;
        EnvNodes.After(ref envs, (nuint)id).A = (uint)parent;
        EnvNodes.After(ref envs, (nuint)id).B = (uint)value;
        Table.After(ref slots, bucket) = id;
        _pushCount++;
        // That the view has room was asked above.
        if ((uint)parent == _flat.EnvId) AppendToFlatEnv(id, (uint)value);
        return id;
    Advance:
        if (_flat.PushLen == _flatStride) return GrowOverflow((uint)parent, (uint)value);
        AppendToFlatEnv(id, (uint)value);
        return id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GrowOverflow(uint parent, uint value)
    {
        if (!HasRoom(_pushCount, _pushSlots.Length))
            throw StoreFull("binding index", _pushSlots.Length);
        if (NextEnv >= EnvUnits.Length) GrowEnvs(NextEnv);
        if (NeedsGrowth(_pushCount + 1, _pushSlots.Length)) GrowPushIndex();
        SetEnvLimits();
        if (parent == _flat.EnvId && _flat.PushLen == _flatStride) GrowFlatBuf(_flatStride + 1);
        return InternOverflow(parent, value);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowPushIndex()
    {
        int oldLen = _pushSlots.Length;
        if (oldLen >= MaxTableSlots) throw StoreFull("binding index", MaxTableSlots);
        int newLen = oldLen < 262_144 ? oldLen * 4 : oldLen * 2;
        if (newLen > MaxTableSlots || newLen <= 0) newLen = MaxTableSlots;
        var next = LargePages.NewArray<uint>(newLen);
        uint mask = (uint)newLen - 1;
        uint[] old = _pushSlots;
        ref uint oldBase = ref MemoryMarshal.GetArrayDataReference(old);
        ref uint nextBase = ref MemoryMarshal.GetArrayDataReference(next);
        for (int i = 0; i < old.Length; i++)
        {
            uint entry = Unsafe.Add(ref oldBase, i);
            if (entry == 0) continue;
            ref readonly EnvNode child = ref EnvNodes.At(ref Table.First(in EnvUnits), (nuint)entry);
            uint bucket = (Hash2(child.A, child.B) >> 1) & mask;
            while (Unsafe.Add(ref nextBase, (nuint)bucket) != 0) bucket = (bucket + 1) & mask;
            Unsafe.Add(ref nextBase, (nuint)bucket) = entry;
        }
        _retired.Add(old);
        _pushSlots = next;
        SetMasks();
    }
#else
        uint mask = (uint)_pushIndex.Length - 1;
        uint bucket = Hash2(parent, value) & mask;
        while (true)
        {
            uint id = _pushIndex[bucket];
            if (id == 0) break;
            ref readonly EnvNode n = ref EnvAt(id);
            if (n.A == parent && n.B == value)
                return id;
            bucket = (bucket + 1) & mask;
        }
        uint fresh = AllocEnv();
        EnvAt(fresh) = new EnvNode
        {
            Meta = EnvAt(parent).IsOpen || ValueAt(value).IsOpen ? EnvNode.OpenBit : 0u,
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
            ref readonly EnvNode n = ref EnvAt(id);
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

    private CaptureAgreement[] _agreements;

    // The caller expands the conservative wide marker before passing a
    // single exact word. Bit 31 here denotes an actual variable.
    [MethodImpl(NativeCode.Inline)]
    internal bool AgreeOnCaptures(uint env, uint other, ulong support)
    {
        CaptureAgreement[] agreements = _agreements;
        ref CaptureAgreement row = ref Table.At(agreements, (nint)(Hash2(env, other) & (uint)(agreements.Length - 1)));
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

    [MethodImpl(NativeCode.MayInlineOnlyThere)]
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
        if (_pushCount != 0) Array.Clear(_pushSlots);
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
        if (_lastClosure == 0) return;
#if DIESIS_V5
        int count = _lastClosure;
        _lastClosure = 0;
        if (count * (8L / Closures.Step) < _graphIndex.Length)
        {
            uint mask = (uint)_graphIndex.Length - 1;
            int[] index = _graphIndex;
            Closures graph = Graph;
            for (int i = Closures.Step; i <= count; i += Closures.Step)
            {
                ref readonly Closure n = ref graph[i];
                index[StoredHash(n.Expr, n.Env, n.Sub) & mask] = 0;
            }
        }
        else
        {
            Array.Clear(_graphIndex);
        }
        if (count * (8L / Closures.Step) < _recentClosure.Length)
        {
            uint rmask = (uint)_recentClosure.Length - 1;
            int[] recent = _recentClosure;
            Closures graph = Graph;
            for (int i = Closures.Step; i <= count; i += Closures.Step)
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
        _lastClosure = 0;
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
        => DemandNode(expr, in TermAt(expr), env, sub, create);

    // The values of a term that has only one or two, which are then its key themselves.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryFewValues(in Node syntax, uint env, out uint capEnv, out uint capSub)
    {
        capEnv = 0;
        capSub = 0;
        ulong mask = syntax.Reads;
        if ((long)mask > 0)
        {
            ulong rem = mask & (mask - 1);
            if ((rem & (rem - 1)) == 0)
            {
                uint last = syntax.Loose - 1;
                if (rem == 0)
                {
                    long a = base.TryEnvLookupPacked(env, last);
                    if (a >= 0) { capEnv = (uint)a | ValueStore.CaptureTag; capSub = (uint)a; return true; }
                }
                else
                {
                    uint first = (uint)BitOperations.TrailingZeroCount(mask);
                    long pair = base.TryEnvLookup2Packed(env, first, last);
                    if (pair >= 0) { capEnv = (uint)pair | ValueStore.CaptureTag; capSub = (uint)(pair >> 32); return true; }
                }
            }
        }
        return false;
    }

    // An open node carries both a delayed computation and its independent
    // judgment. Resolve the existing handle before allocating or rehashing.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int DemandNode(ExprId expr, in Node syntax, uint env, uint sub, bool create)
    {
        // Check the complete support. A large index shifted down under
        // binders can leave conservative bits even when LooseBVars is small.
        if (sub == ValueStore.EmptySub)
        {
            if (TryFewValues(in syntax, env, out uint capEnv, out uint capSub))
            {
                // Nearly every term was numbered. The others get a call of their own, so
                // that the captured values stay in registers here.
                uint name = ShapeNumber(expr.Value);
                if ((name & ShapeNumbers.Named) != 0 || !Shaped(syntax.Tag)) return DemandUnnumbered(expr, in syntax, capEnv, capSub, create);
                ExprId key = new(name & ShapeNumbers.Name);
                return create
                    ? base.FindOrAddClosureNoRecent(key, capEnv, capSub)
                    : base.FindClosure(key, capEnv, capSub, out _);
            }
        }

        // A term that was numbered before goes straight to the search.
        if (sub == ValueStore.EmptySub)
        {
            uint number = ShapeNumber(expr.Value);
            if ((number & ShapeNumbers.Named) == 0 && syntax.Reads != 0 && Shaped(syntax.Tag))
            {
                // The values of a term that has no copy need not be read to find another one.
                if (number == expr.Value) return DemandEnvironment(expr, in syntax, env, sub, create);
                int known = create ? base.FindOrAddCaptured(number & ShapeNumbers.Name, env, syntax.Reads) : base.FindOrAddCapturedOneByOne(number & ShapeNumbers.Name, env, syntax.Reads, create: false);
                return known >= 0 ? known : DemandEnvironment(expr, in syntax, env, sub, create);
            }
            ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
            if (m.Expr != expr.Value || m.Support == 0) return DemandCaptures(expr, in syntax, env, create);
            int id = create ? base.FindOrAddCaptured(m.Rep, env, m.Support) : base.FindOrAddCapturedOneByOne(m.Rep, env, m.Support, create: false);
            if (id >= 0) return id;
        }
        return DemandEnvironment(expr, in syntax, env, sub, create);
    }

    // The same for an application with loose variables and without a substitution, which most
    // requests are for. Nearly every one was numbered, and then a single word holds both its
    // name and its variables. Nothing of the term itself is read.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int DemandOpenApplication(ExprId expr, in Node syntax, uint env)
    {
        Debug.Assert(syntax.Tag == ExprKind.App && syntax.Loose != 0);
        ushort[] numbers = _shapeNumbers;
        if (expr.Value >= (uint)numbers.Length)
        {
            // Not numbered, as in every small file. The name is found on demand.
            if (HasFewValues(in syntax)) return DemandNewApplication(expr, in syntax, env);
            ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
            if (m.Expr != expr.Value || m.Support == 0) return DemandCaptures(expr, in syntax, env, create: true);
            int id = base.FindOrAddCaptured(m.Rep, env, m.Support);
            return id >= 0 ? id : DemandEnvironment(expr, in syntax, env, ValueStore.EmptySub, create: true);
        }
        ulong support = syntax.Reads;
        if ((long)support < 0) return DemandOtherApplication(expr, in syntax, env);
        uint number = ShapeNumbers.Read(numbers, expr.Value);
        ulong rest = support & (support - 1);
        if ((rest & (rest - 1)) == 0)
        {
            // One or two values are the key themselves. Only the name is kept over the calls here.
            uint name = number & ShapeNumbers.Name;
            uint first = (uint)BitOperations.TrailingZeroCount(support);
            // Nearly always the values were bound last, and those are read as they are.
            if (rest == 0)
            {
                uint value;
                if (base.IsPushed(env, first)) value = base.Pushed(first);
                else
                {
                    long only = base.TryEnvLookupPacked(env, first);
                    if (only < 0) goto NotFound;
                    value = (uint)only;
                }
                return base.FindOrAddClosureNoRecent(new ExprId(name), value | ValueStore.CaptureTag, value);
            }
            else
            {
                uint last = (uint)BitOperations.TrailingZeroCount(rest);
                uint value, other;
                if (base.IsPushed(env, last))
                {
                    value = base.Pushed(first);
                    other = base.Pushed(last);
                }
                else
                {
                    long pair = base.TryEnvLookup2Packed(env, first, last);
                    if (pair < 0) goto NotFound;
                    value = (uint)pair;
                    other = (uint)(pair >> 32);
                }
                return base.FindOrAddClosureNoRecent(new ExprId(name), value | ValueStore.CaptureTag, other);
            }
        }
        // The values of a term that has no copy need not be read to find another one.
        else if (number != expr.Value)
        {
            int known = base.FindOrAddCaptured(number & ShapeNumbers.Name, env, support);
            if (known >= 0) return known;
        }
    NotFound:
        return DemandEnvironment(expr, in syntax, env, ValueStore.EmptySub, create: true);
    }

    // An application past the 63rd variable. Most have a name in the other table
    // and more than two values. They go on by a jump, which NoInlining would forbid.
    private int DemandOtherApplication(ExprId expr, in Node syntax, uint env)
    {
        uint number = ShapeNumbers.Read(_shapeNumbers, expr.Value);
        if (HasWideName(number))
        {
            ulong rest = _wideNames.Entries[(int)(number & (ShapeNumbers.Named - 1))].Support;
            rest &= rest - 1;
            if ((rest & (rest - 1)) != 0) return DemandCaptures(expr, in syntax, env, create: true);
        }
        return DemandAnyApplication(expr, in syntax, env);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int DemandAnyApplication(ExprId expr, in Node syntax, uint env)
        => DemandNode(expr, in syntax, env, ValueStore.EmptySub, create: true);

    // Whether the term has one or two variables, which TryFewValues then looks up.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool HasFewValues(in Node syntax)
    {
        ulong mask = syntax.Reads;
        ulong rest = mask & (mask - 1);
        return (long)mask > 0 && (rest & (rest - 1)) == 0;
    }

    private int DemandNewApplication(ExprId expr, in Node syntax, uint env)
    {
        if (!TryFewValues(in syntax, env, out uint capEnv, out uint capSub)) return DemandAnyApplication(expr, in syntax, env);
        ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
        ExprId key = m.Expr == expr.Value ? new ExprId(m.Rep) : ShapeOfFirst(expr, in syntax);
        return base.FindOrAddClosureNoRecent(key, capEnv, capSub);
    }

    // The node of a term with one or two captured values, whose shape has to be found first.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int DemandUnnumbered(ExprId expr, in Node syntax, uint capEnv, uint capSub, bool create)
    {
        ExprId key = ShapeOf(expr, in syntax);
        return create
            ? base.FindOrAddClosureNoRecent(key, capEnv, capSub)
            : base.FindClosure(key, capEnv, capSub, out _);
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
            uint number = ShapeNumber(expr.Value);
            if (HasWideName(number))
            {
                // As above: the values of a term that has no copy need not be read.
                if ((int)number >= 0) return DemandEnvironment(expr, in syntax, env, ValueStore.EmptySub, create);
                ReadWide(number, out uint name, out ulong reads);
                if (reads == 0) return DemandNamedFar(expr, in syntax, name, env, create);
                // One or two values are the key themselves, as in DemandNode.
                ulong rest = reads & (reads - 1);
                if ((rest & (rest - 1)) == 0)
                {
                    uint low = (uint)BitOperations.TrailingZeroCount(reads);
                    long pair;
                    if (rest == 0)
                    {
                        pair = base.TryEnvLookupPacked(env, low);
                        pair |= pair << 32;
                    }
                    else
                    {
                        pair = base.TryEnvLookup2Packed(env, low, (uint)BitOperations.TrailingZeroCount(rest));
                    }
                    if (pair < 0) return DemandEnvironment(expr, in syntax, env, ValueStore.EmptySub, create);
                    return create
                        ? base.FindOrAddClosureNoRecent(new ExprId(name), (uint)pair | ValueStore.CaptureTag, (uint)(pair >> 32))
                        : base.FindClosure(new ExprId(name), (uint)pair | ValueStore.CaptureTag, (uint)(pair >> 32), out _);
                }
                id = create ? base.FindOrAddCaptured(name, env, reads) : base.FindOrAddCapturedOneByOne(name, env, reads, create: false);
            }
            else if (syntax.Loose > 64) id = DemandFar(expr, in syntax, env, create);
            else
            {
                uint rep = DescribeFirst(expr.Value, in syntax, out ulong support);
                if (support != 0) id = create ? base.FindOrAddCaptured(rep, env, support) : base.FindOrAddCapturedOneByOne(rep, env, support, create: false);
            }
            if (id >= 0) return id;
        }
        return DemandEnvironment(expr, in syntax, env, ValueStore.EmptySub, create);
    }

    // A term with a name that reads a variable behind the 64th.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int DemandNamedFar(ExprId expr, in Node syntax, uint name, uint env, bool create)
    {
        int id = -1;
        if (TryFarSupport(expr.Value, out ReadOnlySpan<ulong> support))
        {
            int first = 0, last = support.Length - 1;
            while (support[first] == 0) first++;
            while (support[last] == 0) last--;
            uint low = (uint)(first * 64 + BitOperations.TrailingZeroCount(support[first])), high = (uint)(last * 64 + BitOperations.Log2(support[last]));
            // One or two values are the key themselves here too.
            if (CountPlaces(support) > 2) id = base.FindOrAddCapturedFar(name, env, support, create);
            else if (base.TryEnvLookup(env, low, out uint one) && base.TryEnvLookup(env, high, out uint two))
            {
                return create
                    ? base.FindOrAddClosureNoRecent(new ExprId(name), one | ValueStore.CaptureTag, two)
                    : base.FindClosure(new ExprId(name), one | ValueStore.CaptureTag, two, out _);
            }
        }
        return id >= 0 ? id : DemandEnvironment(expr, in syntax, env, ValueStore.EmptySub, create);
    }

    // The same for a term that reads a variable behind the 64th. No single word
    // holds its support, so the memo leaves that open.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int DemandFar(ExprId expr, in Node syntax, uint env, bool create)
    {
        if (_compact || expr.Value >= (uint)_shapeLoaded.Length) return -1;
        ReadOnlySpan<ulong> support = GetWideSupport(expr);
        if (CountPlaces(support) > (int)ShapeCaptures) return -1;
        return base.FindOrAddCapturedFar(ShapeOf(expr, in syntax).Value, env, support, create);
    }

    // Like the captured request, this needs a frame only where the last node of
    // the term has other bindings to compare.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private int DemandEnvironment(ExprId expr, in Node syntax, uint env, uint sub, bool create)
    {
        // This fixed table survives graph growth. Keep the probed slot
        // through an exact miss so admission need not look it up again.
        ref int recent = ref base.RecentClosure(expr, sub);
        int id = recent;
        if (id != 0)
        {
            ref readonly ValueStore.Closure entry = ref Closures.At(ref Table.First(in base.ClosureUnits), (nuint)(uint)id);
            if (entry.Expr == expr.Value && entry.Sub == sub)
            {
                if (entry.Env == env) return id;
                if (!TopBindingsDiffer(in syntax, env, entry.Env)) return DemandSameBindings(expr, in syntax, env, sub, create, id);
            }
        }
        return create
            ? base.FindOrAddClosure(expr, env, sub, ref recent)
            : base.FindClosure(expr, env, sub, out _);
    }

    // Comparing whole environments needs saved registers, which most requests do not.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private int DemandSameBindings(ExprId expr, in Node syntax, uint env, uint sub, bool create, int id)
    {
        if (SameBindings(expr, in syntax, env, Closures.At(ref Table.First(in base.ClosureUnits), (nuint)(uint)id).Env)) return id;
        return create
            ? base.FindOrAddClosure(expr, env, sub, ref base.RecentClosure(expr, sub))
            : base.FindClosure(expr, env, sub, out _);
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
    private TermUnit[] _shapeLoaded = [];

    // Shape classes name nodes of the loaded array they were read from. Only
    // a rollback that cuts the loaded prefix or a new arena replaces that
    // array, and a rollback inside a check never reaches below the node
    // count. Every entry into checking, by declaration or by direct request,
    // calls this before reading a shape.
    private void SyncShapeLoaded()
    {
        // Nearly always so already, and storing a reference costs a call.
        if (!ReferenceEquals(base.Shapes, this)) base.Shapes = this;
        if (ReferenceEquals(_a.LoadedNodes, _shapeLoaded)) return;
        _shapeLoaded = _a.LoadedNodes;
        // A short session shares nothing by shape.
        _shapeNumbers = _compact ? [] : _a.LoadedShapes;
        _wideNames = _compact ? ShapeNumbers.WideNames.None : _a.LoadedWideShapes;
        ClearShapes();
        // Last, because it allocates: no shape of another array may outlive a failure.
        base.WidenCheckedOpen(_shapeLoaded.Length);
    }

    // The checker calls this when its store starts over, which ends no shape,
    // and when it lets go of the loaded array, which ends all of them.
    private void NextShapeEpoch()
    {
        if (_shapeLoaded.Length != 0) return;
        _shapeNumbers = [];
        _wideNames = ShapeNumbers.WideNames.None;
        ClearShapes();
    }

    // The numbers that came with the loaded array, for as long as the checker reads that array.
    private ushort[] _shapeNumbers = [];
    private ShapeNumbers.WideNames _wideNames = ShapeNumbers.WideNames.None;

    // See ShapeNumbers. A term without a number of its own is described on demand.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ShapeNumber(uint expr)
    {
        ushort[] numbers = _shapeNumbers;
        return expr < (uint)numbers.Length ? ShapeNumbers.Read(numbers, expr) : ShapeNumbers.Named;
    }

    // Whether the term may have a judgment, under its own id or as one of several copies. The
    // word of a term that has no copy names the term itself, without the mark of a repeated one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private new bool MayHaveCheckedOpen(ExprId expr)
    {
        return base.MayHaveCheckedOpen(expr) || IsRepeated(expr);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsRepeated(ExprId expr)
    {
        uint number = ShapeNumber(expr.Value);
        // A far term has the mark of a repeated one itself, also where it is a copy.
        return (number & ShapeNumbers.Named) == 0 ? number != expr.Value : (int)number < 0;
    }

    // The representative and exact support of a term that has been numbered.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryNumbered(uint expr, out uint rep, out ulong support)
    {
        uint number = ShapeNumber(expr);
        if ((number & ShapeNumbers.Named) == 0)
        {
            rep = number & ShapeNumbers.Name;
            support = TermNodes.At(_shapeLoaded, expr).Reads;
            return true;
        }
        if (HasWideName(number))
        {
            ReadWide(number, out rep, out support);
            return true;
        }
        ref readonly ShapeMemo m = ref ShapeMemoSlot(expr);
        rep = m.Rep;
        support = m.Support;
        return m.Expr == expr;
    }

    // Whether a term that reads a variable past the 63rd has a name in the other table. One without
    // a name has nothing below the mark, and neither has one that was not numbered.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool HasWideName(uint number)
        => (number & ShapeNumbers.Named) != 0 && (number & (ShapeNumbers.Named - 1)) - 1 < (uint)_wideNames.Count - 1;

    // The representative of such a term, and its variables, or zero if it reads one past the 64th.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void ReadWide(uint number, out uint rep, out ulong support)
    {
        ref readonly ShapeNumbers.WideName name = ref _wideNames.Entries[(int)(number & (ShapeNumbers.Named - 1))];
        rep = name.Name;
        support = name.Support != ulong.MaxValue ? name.Support : 0;
    }

    // The variables of a term past the 64th that has a name.
    private bool TryFarSupport(uint expr, out ReadOnlySpan<ulong> support)
    {
        uint number = ShapeNumber(expr);
        support = default;
        if (!HasWideName(number)) return false;
        ref readonly ShapeNumbers.WideName name = ref _wideNames.Entries[(int)(number & (ShapeNumbers.Named - 1))];
        if (name.Far == 0 || name.Support != ulong.MaxValue) return false;
        support = _wideNames.Far.AsSpan((int)name.Far, Node.WordsFor(TermAt(new ExprId(expr)).LooseBVars));
        return true;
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
        return ref Table.At(memo, (nint)(expr & (uint)(memo.Length - 1)));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ExprId ShapeOf(ExprId expr, in Node syntax)
    {
        if (!Shaped(syntax.Tag)) return expr;
        uint number = ShapeNumber(expr.Value);
        if ((number & ShapeNumbers.Named) == 0) return new ExprId(number & ShapeNumbers.Name);
        if (HasWideName(number))
        {
            ReadWide(number, out uint rep, out _);
            return new ExprId(rep);
        }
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
    [MethodImpl(NativeCode.MayInlineOnlyThere)]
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
        if (syntax.Loose > 64)
        {
            support = 0;
            return DescribeFar(expr, in syntax, 0);
        }
        ref ulong row = ref Table.First(in _shapeStage);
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
        => ref Unsafe.Add(ref Table.First(in _shapeMemo), (nint)((nuint)expr & ((1u << ShapeBits) - 1)));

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
        if (syntax.Loose > 64) return KeepShape(expr, ref row);
        // The first word holds the term until the row is complete. That
        // leaves the registers to the loop.
        row = expr;
        Unsafe.Add(ref row, ShapeOwn) = 0;
        ref ulong word = ref row;
        uint fn;
        {
            ref TermUnit loaded = ref Table.First(in _shapeLoaded);
            ref readonly Node p = ref syntax;
            while (true)
            {
                word = ref Unsafe.Add(ref word, 1);
                uint part = p.B;
                ulong key = PlacePart(part, in TermNodes.At(ref loaded, (nint)part), ref row, out ulong own);
                word = key;
                Unsafe.Add(ref word, ShapeOwn) = own;
                Unsafe.Add(ref row, ShapeOwn) |= own;
                fn = p.A;
                p = ref TermNodes.At(ref loaded, (nint)fn);
                if (p.Tag != ExprKind.App || p.Loose == 0
                    || Unsafe.AreSame(ref word, ref Unsafe.Add(ref row, ShapeSpan))) break;
            }
            word = ref Unsafe.Add(ref word, 1);
            ulong head = 0;
            if (p.Loose != 0)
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
        uint number = ShapeNumber(expr);
        if ((number & ShapeNumbers.Named) == 0) return number & ShapeNumbers.Name;
        if (!HasWideName(number)) return expr;
        ReadWide(number, out uint rep, out _);
        return rep;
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
    // The number of ShapeNumbers is not asked here. It names only loaded terms, and
    // not every one that reads a variable past the 63rd, so a part and its copy further out would
    // get names from two sources, and the terms above them would never meet.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong PlacePart(uint part, in Node c, ref ulong row, out ulong own)
    {
        if (c.Tag == ExprKind.BVar)
        {
            own = 1UL << (int)c.A;
            return ShapeVar;
        }
        if (c.Loose == 0)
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
        if (c.Loose == 0 || !Shaped(c.Tag) || Unsafe.Add(ref row, ShapeLast) != 0 || --_shapeBudget < 0)
        {
            own = c.Loose == 0 ? 0 : ExactSupport(new ExprId(part), in c);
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
        ref TermUnit loaded = ref Table.First(in _shapeLoaded);
        bool projection = syntax.Tag == ExprKind.Proj;
        uint rep = expr;
        ulong support;
        if (syntax.Loose > 64 || (!projection && TermNodes.At(ref loaded, (nint)syntax.B).Loose > 64))
        {
            support = ExactSupport(new ExprId(expr), in syntax);
        }
        else
        {
            uint part = projection ? syntax.C : syntax.A;
            ref ulong word = ref Unsafe.Add(ref row, 1);
            word = PlacePart(part, in TermNodes.At(ref loaded, (nint)part), ref row, out ulong own);
            ulong body = 0;
            if (!projection)
            {
                Unsafe.Add(ref word, ShapeOwn) = own;
                Unsafe.Add(ref word, 1) = PlacePart(syntax.B, in TermNodes.At(ref loaded, (nint)syntax.B), ref row, out body);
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
                    named = (ulong)syntax.Binder << 32;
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
                    ref readonly Node p = ref TermNodes.At(_shapeLoaded, fn);
                    fn = p.A;
                    _shapeStage[row + ++last] = PlaceFar(p.B, support, 0, level);
                } while (last < ShapeSpan && TermNodes.At(_shapeLoaded, fn).Tag == ExprKind.App && TermNodes.At(_shapeLoaded, fn).Loose != 0);
                _shapeStage[row + ++last] = PlaceFar(fn, support, 0, level);
                for (int i = last; i > 0; i--) hash = ShapeHash(hash, _shapeStage[row + i]);
            }
            else
            {
                bool projection = syntax.Tag == ExprKind.Proj;
                _shapeStage[row + ++last] = PlaceFar(projection ? syntax.C : syntax.A, support, 0, level);
                if (!projection) _shapeStage[row + ++last] = PlaceFar(syntax.B, support, 1, level);
                _shapeStage[row + ++last] = projection ? syntax.A | ((ulong)syntax.B << 32) : (ulong)syntax.Binder << 32;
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
        ref readonly Node c = ref TermNodes.At(_shapeLoaded, part);
        if (c.Loose == 0) return part;
        uint relation = 0;
        int rank = bound;
        if (c.Tag == ExprKind.BVar && c.Loose > 64)
        {
            uint at = c.A - (uint)bound;
            int word = (int)(at >> 6);
            for (int i = 0; i < word; i++) rank += BitOperations.PopCount(support[i]);
            rank += BitOperations.PopCount(ValueStore.LowBits(support[word], (int)(at & 63)));
            return ShapeVar | ((ulong)(1u << rank) << 32);
        }
        ulong key;
        ReadOnlySpan<ulong> own;
        if (c.Loose <= 64)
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
    // Returns ((ulong)rep << 32) | madeEnv, or 0 when expr stands for itself.
    internal ulong Representative(ValueStore store, ExprId expr, uint env)
    {
        if (!TryNumbered(expr.Value, out uint rep, out ulong support))
        {
            if (expr.Value >= (uint)_shapeLoaded.Length || _compact) return 0;
            ShapeOfFirst(expr, in TermNodes.At(_shapeLoaded, expr.Value));
            if (!TryNumbered(expr.Value, out rep, out support)) return 0;
        }
        if (rep == expr.Value || support == 0) return 0;
        ref readonly Node node = ref TermNodes.At(_shapeLoaded, rep);
        if (node.Loose > 64) return 0;
        ulong mask = ExactSupport(new ExprId(rep), in node);
        if (mask == 0) return 0;
        // As in TrimEnv, a term past the short masks has a frame of the wide layout.
        bool wide = node.Loose > 31;
        uint made = store.TryFrame(env, support, mask, wide);
        if (made == ValueStore.EmptyEnv)
        {
            made = TryRepresentativeFrame(store, env, support, mask, (int)node.Loose);
            if (made == ValueStore.EmptyEnv) return 0;
        }
        return ((ulong)rep << 32) | made;
    }

    // Over 100 bytes of IL and ends in a store call: omitting NoInlining permits tail calls.
    private uint TryRepresentativeFrame(ValueStore store, uint env, ulong support, ulong mask, int length)
    {
        // One value for each variable, of which there are at most 64.
        Span<uint> values = _leafScratch.AsSpan(0, 128);
        if (!store.TryReadValues(env, support, ref MemoryMarshal.GetReference(values))) return ValueStore.EmptyEnv;
        Span<uint> frame = _leafScratch.AsSpan(128, 128);
        int next = 0;
        // The rule of the general walk for both layouts. A wide one has more than eight places.
        if (length <= 8 || 2 * BitOperations.PopCount(mask) >= length)
        {
            for (int i = 0; i < length; i++) frame[i] = (mask >> i & 1) != 0 ? values[next++] : ValueStore.DummyVal;
            return store.EnvFrame(frame[..length]);
        }
        for (; mask != 0; mask &= mask - 1, next++)
        {
            frame[2 * next] = (uint)BitOperations.TrailingZeroCount(mask);
            frame[2 * next + 1] = values[next];
        }
        return store.EnvFrameSparse(frame[..(2 * next)]);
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
        ref ShapeEntry table = ref Table.First(in _shapeTable);
        uint epoch = _shapeEpoch;
        nuint slot = (nuint)hash & ((1u << ShapeBits) - 1);
        ref ShapeEntry e = ref Unsafe.Add(ref table, slot);
        while (e.Epoch == epoch)
        {
            if (e.Hash == hash && SameRow(ref Table.AtField(in _shapeWords, e.Start), ref row, length))
            {
                // Another member came first, so a check of this term may
                // find a judgment. The bit is a hint that only asks for a
                // lookup by the full key.
                base.MarkCheckedOpen(new ExprId(candidate));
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
        ref ulong target = ref Unsafe.Add(ref Table.First(in _shapeWords), start);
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
        => (long)syntax.Reads >= 0 ? syntax.Reads : ExactSupportOverflow(expr, in syntax);

    // The last bit stands for all later variables, so those terms use their wide support.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ulong ExactSupportOverflow(ExprId expr, in Node syntax)
        => syntax.Loose <= 64 ? GetWide1Support(expr) : 0;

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
        if ((syntax.Reads & 1) == 0)
            return false;
        ref EnvUnit envBase = ref Table.Before(in base.EnvUnits);
        ref readonly EnvNode a = ref EnvNodes.After(ref envBase, (nint)env);
        ref readonly EnvNode b = ref EnvNodes.After(ref envBase, (nint)other);
        return ((a.Meta | b.Meta) & EnvNode.FrameBit) == 0 && a.B != b.B;
    }

    private bool SameBindings(ExprId expr, in Node syntax, uint env, uint other)
    {
        // The short walk usually stops on the first binding. Reserve
        // the agreement table for terms with more distant captures.
        if ((syntax.Reads >> 11) == 0)
            return base.EnvsAgreeOnSupport(env, other, (uint)syntax.Reads);
        return SameBindingsOverflow(expr, in syntax, env, other);
    }

    // Most terms keep their support inline and need only the call above.
    // Keep the overflow cases out of line so that call needs no saved registers.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool SameBindingsOverflow(ExprId expr, in Node syntax, uint env, uint other)
    {
        if ((long)syntax.Reads >= 0)
            return base.AgreeOnCaptures(env, other, syntax.Reads);

        if (syntax.Loose <= 64)
            return base.AgreeOnCaptures(env, other, GetWide1Support(expr));
        ReadOnlySpan<ulong> words = GetWideSupport(expr);
        return words.Length == 1
            ? base.AgreeOnCaptures(env, other, words[0])
            : base.EnvsAgreeOnWideSupport(env, other, words);
    }
#else
    {
        int id;
#if !DIESIS_V3
        id = base.FindClosure(expr, env, sub, out uint bucket);
        if (id != 0) return id;
#endif
        id = base.RecentClosure(expr, sub);
        if (id != 0)
        {
            ref readonly ValueStore.Closure other = ref base.ClosureAt(id);
            if (other.Expr == expr.Value && other.Sub == sub && EnvsAgreeOnExprSupport(expr, env, other.Env))
                return id;
        }
#if DIESIS_V3
        // Identical captures can satisfy the request before probing the
        // full table. Keep every exact entry for shared subexpressions.
        id = base.FindClosure(expr, env, sub, out uint bucket);
        if (id != 0) return id;
#endif
        return create ? base.AddClosure(expr, env, sub, bucket) : 0;
    }
#endif
}
#endif
