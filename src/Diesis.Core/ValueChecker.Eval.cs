// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
#if DIESIS_V5
using System.Runtime.Intrinsics;
#endif

namespace Diesis;

internal sealed partial class ValueChecker
{
    // Exact arbitrary-width loose-BVar bitsets for expressions with LooseBVars > 31
    // (where ExprArena.SupportMask sets SupportWideBit). Cleared whenever the session resets.
#if DIESIS_V5
    private readonly WideSupports _wideSupport;
#else
    private readonly Dictionary<uint, ulong[]> _wideSupport = new();
#endif
#if DIESIS_V5
    private struct Wide1Slot
    {
        public uint Epoch;
        public uint Expr;
        public ulong Mask;
    }

    private readonly Wide1Slot[] _wide1Slots;
    private uint _wide1Epoch = 1;

    // How many prefixes of an application one visit reads through.
    private const int SpinePrefixes = 8;

    [MethodImpl(NativeCode.Inline)]
    private ulong GetWide1Support(ExprId expr)
    {
        ulong reads = TermAt(expr).Reads;
        if ((long)reads >= 0) return reads;
        uint number = ShapeNumber(expr.Value);
        if (HasWideName(number))
        {
            ReadWide(number, out _, out ulong named);
            if (named != 0) return named;
        }
        uint idx = expr.Value & SmallTableMask;
        ref Wide1Slot slot = ref Unsafe.Add(ref Table.First(in _wide1Slots), (nint)idx);
        return slot.Epoch == _wide1Epoch && slot.Expr == expr.Value ? slot.Mask : ReadWide1Support(expr, idx);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ulong ReadWide1Support(ExprId expr, uint idx)
    {
        ulong numbered = NumberedSupport(expr.Value);
        if (numbered != 0) return numbered;
        ref readonly Node node = ref TermAt(expr);
        uint loose = node.Loose;
        if (loose == 0) return 0UL;

        EnsureStack(); ulong mask = 0UL;
        switch (node.Tag)
        {
            case ExprKind.BVar:
                mask = 1UL << (int)node.A;
                break;

            case ExprKind.App:
            {
                // A prefix of an application is rarely asked for by itself, so
                // read the arguments of a few prefixes here. The next one is
                // remembered again, which bounds the work on shared prefixes.
                mask = ChildWide1Mask(new ExprId(node.B), 0);
                uint fn = node.A;
                for (int i = 0; i < SpinePrefixes; i++)
                {
                    ref readonly Node prefix = ref TermAt(new ExprId(fn));
                    if (prefix.Tag != ExprKind.App || (prefix.Reads >> 11) == 0) break;
                    mask |= ChildWide1Mask(new ExprId(prefix.B), 0);
                    fn = prefix.A;
                }
                mask |= ChildWide1Mask(new ExprId(fn), 0);
                break;
            }

            case ExprKind.Lam:
            case ExprKind.ForallE:
                mask = ChildWide1Mask(new ExprId(node.A), 0) | ChildWide1Mask(new ExprId(node.B), 1);
                break;

            case ExprKind.LetE:
                mask = ChildWide1Mask(new ExprId(node.A), 0)
                    | ChildWide1Mask(new ExprId(node.B), 0)
                    | ChildWide1Mask(new ExprId(node.C), 1);
                break;

            case ExprKind.Proj:
                mask = ChildWide1Mask(new ExprId(node.C), 0);
                break;
        }

        Unsafe.Add(ref Table.First(in _wide1Slots), (nint)idx) =
            new Wide1Slot { Epoch = _wide1Epoch, Expr = expr.Value, Mask = mask };
        return mask;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong ChildWide1Mask(ExprId child, int shift)
    {
        ref readonly Node cn = ref TermAt(child);
        uint loose = cn.Loose;
        if (loose <= (uint)shift) return 0UL;
        if ((long)cn.Reads >= 0) return cn.Reads >> shift;
        if (loose <= 64)
            return GetWide1Support(child) >> shift;
        ReadOnlySpan<ulong> wide = GetWideSupport(child);
        if (shift == 0) return wide.Length > 0 ? wide[0] : 0UL;
        ulong lo = wide.Length > 0 ? wide[0] >> 1 : 0UL;
        if (wide.Length > 1) lo |= wide[1] << 63;
        return lo;
    }
#endif

    // No environment has more variables than the store holds values, so none closes a term that reads
    // further. The set of such a term, up to half a gigabyte, is not made.
    private static void RequireSet(uint loose)
    {
        if (loose > (uint)DefaultMaxValues) LooseArgument(loose - 1);
    }

#if DIESIS_V5
    private ReadOnlySpan<ulong> GetWideSupport(ExprId expr)
    {
        if (TryFarSupport(expr.Value, out ReadOnlySpan<ulong> named)) return named;
        if (_wideSupport.TryGet(expr.Value, out ReadOnlySpan<ulong> cached))
            return cached;

        ref readonly Node node = ref TermAt(expr);
        uint loose = node.LooseBVars;
        if (loose == 0) return default;

        EnsureStack();
        RequireSet(loose);
        int words = Node.WordsFor(loose);
        int start = _wideSupport.Reserve(words);
        switch (node.Tag)
        {
            case ExprKind.BVar:
                _wideSupport.Room(start, words)[(int)(node.A >> 6)] |= 1UL << (int)(node.A & 63u);
                break;

            case ExprKind.App:
            {
                // As in ReadWide1Support, a few prefixes are read here.
                OrChildSupport(start, words, new ExprId(node.B), shift: 0);
                uint fn = node.A;
                for (int i = 0; i < SpinePrefixes; i++)
                {
                    ref readonly Node prefix = ref TermAt(new ExprId(fn));
                    if (prefix.Tag != ExprKind.App || (prefix.Reads >> 11) == 0) break;
                    OrChildSupport(start, words, new ExprId(prefix.B), shift: 0);
                    fn = prefix.A;
                }
                OrChildSupport(start, words, new ExprId(fn), shift: 0);
                break;
            }

            case ExprKind.Lam:
            case ExprKind.ForallE:
                OrChildSupport(start, words, new ExprId(node.A), shift: 0);
                OrChildSupport(start, words, new ExprId(node.B), shift: 1);
                break;

            case ExprKind.LetE:
                OrChildSupport(start, words, new ExprId(node.A), shift: 0);
                OrChildSupport(start, words, new ExprId(node.B), shift: 0);
                OrChildSupport(start, words, new ExprId(node.C), shift: 1);
                break;

            case ExprKind.Proj:
                OrChildSupport(start, words, new ExprId(node.C), shift: 0);
                break;
        }

        return _wideSupport.Publish(expr.Value, start, words);
    }

    private void OrChildSupport(int start, int words, ExprId child, int shift)
    {
        uint loose = TermAt(child).Loose;
        if (loose <= (uint)shift) return;
        if (loose <= 64)
        {
            ulong one = GetWide1Support(child) >> shift;
            _wideSupport.Room(start, words)[0] |= one;
            return;
        }

        ReadOnlySpan<ulong> src = GetWideSupport(child);
        // The words may have moved while the child's were made.
        Span<ulong> dst = _wideSupport.Room(start, words);
        int n = Math.Min(dst.Length, src.Length);
        if (shift == 0)
        {
            for (int i = 0; i < n; i++) dst[i] |= src[i];
            return;
        }
        for (int i = 0; i < n; i++)
        {
            ulong w = src[i] >> 1;
            if (i + 1 < src.Length) w |= src[i + 1] << 63;
            dst[i] |= w;
        }
    }
#else
    private ulong[] GetWideSupport(ExprId expr)
    {
        if (_wideSupport.TryGetValue(expr.Value, out ulong[]? cached))
            return cached;

        ref readonly Node node = ref TermAt(expr);
        uint loose = node.LooseBVars;
        if (loose == 0)
        {
            ulong[] empty = [];
            _wideSupport[expr.Value] = empty;
            return empty;
        }

        RequireSet(loose);
        int words = Node.WordsFor(loose);
        ulong[] bits = new ulong[words];
        switch (node.Tag)
        {
            case ExprKind.BVar:
                bits[node.A >> 6] |= 1UL << (int)(node.A & 63u);
                break;

            case ExprKind.App:
                OrChildSupport(bits, new ExprId(node.A), shift: 0);
                OrChildSupport(bits, new ExprId(node.B), shift: 0);
                break;

            case ExprKind.Lam:
            case ExprKind.ForallE:
                OrChildSupport(bits, new ExprId(node.A), shift: 0);
                OrChildSupport(bits, new ExprId(node.B), shift: 1);
                break;

            case ExprKind.LetE:
                OrChildSupport(bits, new ExprId(node.A), shift: 0);
                OrChildSupport(bits, new ExprId(node.B), shift: 0);
                OrChildSupport(bits, new ExprId(node.C), shift: 1);
                break;

            case ExprKind.Proj:
                OrChildSupport(bits, new ExprId(node.C), shift: 0);
                break;
        }

        _wideSupport[expr.Value] = bits;
        return bits;
    }

    private void OrChildSupport(ulong[] dst, ExprId child, int shift)
    {
        uint loose = _a.LooseBVars(child);
        if (loose <= (uint)shift) return;
        uint sm = _a.SupportMask(child);
        if ((sm & ExprArena.SupportWideBit) == 0 && loose <= 31)
        {
            ulong m = shift == 0 ? (ulong)sm : ((ulong)sm >> shift);
            if (m != 0 && dst.Length > 0) dst[0] |= m;
            return;
        }

        ulong[] src = GetWideSupport(child);
        if (shift == 0)
        {
            int n = Math.Min(dst.Length, src.Length);
            for (int i = 0; i < n; i++) dst[i] |= src[i];
        }
        else if (shift == 1)
        {
            int n = Math.Min(dst.Length, src.Length);
            for (int i = 0; i < n; i++)
            {
                ulong w = src[i] >> 1;
                if (i + 1 < src.Length) w |= src[i + 1] << 63;
                dst[i] |= w;
            }
        }
        else
        {
            for (int i = 0; i < src.Length; i++)
            {
                ulong w = src[i];
                if (w == 0) continue;
                int bitBase = i << 6;
                while (w != 0)
                {
                    int tz = BitOperations.TrailingZeroCount(w);
                    int b = bitBase + tz - shift;
                    if (b >= 0 && (b >> 6) < dst.Length)
                        dst[b >> 6] |= 1UL << (b & 63);
                    w &= w - 1;
                }
            }
        }
    }
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool EnvsAgreeOnExprSupport(ExprId expr, uint envA, uint envB)
    {
        if (envA == envB) return true;
        uint sup = _a.SupportMask(expr);
        if ((sup & ExprArena.SupportWideBit) == 0)
            return base.EnvsAgreeOnSupport(envA, envB, sup);
#if DIESIS_V5
        if (TermAt(expr).Loose <= 64)
        {
            ulong m = GetWide1Support(expr);
            return base.EnvsAgreeOnWideSupport(envA, envB, MemoryMarshal.CreateReadOnlySpan(ref m, 1));
        }
#endif
        return base.EnvsAgreeOnWideSupport(envA, envB, GetWideSupport(expr));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryEvalOpen(ExprId expr, uint envId, uint subId, out uint val)
        => base.TryGetEvalOpenCandidate(expr, envId, subId, out val, out uint candidate)
            && EnvsAgreeOnExprSupport(expr, envId, candidate);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryInferCheckOpen(ExprId expr, uint envId, uint subId, out ValueStore.InferCheckOpenSlot found)
#if DIESIS_GRAPH
    {
#if DIESIS_V5
        if (!MayHaveCheckedOpen(expr))
        {
            found = default;
            return false;
        }
#endif
        int id = OpenClosure(expr, envId, subId, create: false);
        ref readonly ValueStore.Closure n = ref base.ClosureAt(id);
        found = new ValueStore.InferCheckOpenSlot
        {
            TypeVal = n.CheckedType, MaxConstOrder = n.MaxOrder, UParamSetId = n.Parameters,
        };
        return n.CheckedType != 0;
    }
#else
        => base.TryGetInferCheckOpenCandidate(expr, envId, subId, out found)
            && EnvsAgreeOnExprSupport(expr, envId, found.EnvId);
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryInferOnlyOpen(ExprId expr, uint envId, uint subId, out uint typeVal)
        => base.TryGetInferOnlyOpenCandidate(expr, envId, subId, _visibleBelow, out typeVal, out uint candidate)
            && EnvsAgreeOnExprSupport(expr, envId, candidate);

    // ---- environment trimming --------------------------------------------

    private uint TrimEnv(uint envId, ExprId expr)
    {
        if (envId == ValueStore.EmptyEnv) return ValueStore.EmptyEnv;
#if DIESIS_V5
        ref readonly Node syntax = ref TermAt(expr);
        uint loose = syntax.Loose;
        if (loose == 0) return ValueStore.EmptyEnv;
        uint support = syntax.Support;
#else
        uint loose = _a.LooseBVars(expr);
        if (loose == 0) return ValueStore.EmptyEnv;

        uint support = _a.SupportMask(expr);
#endif
        if ((support & ExprArena.SupportWideBit) != 0 || loose > 31)
            return TrimEnvWide(envId, expr, (int)loose, bitOffset: 0);

        return TrimEnvByMask(envId, (int)loose, support);
    }

    [MethodImpl(NativeCode.Inline)]
    private uint TrimEnvForBinderBody(uint envId, ExprId bodyExpr)
    {
        if (envId == ValueStore.EmptyEnv) return ValueStore.EmptyEnv;
#if DIESIS_V5
        ref readonly Node syntax = ref TermAt(bodyExpr);
        uint loose = syntax.Loose;
        if (loose <= 1) return ValueStore.EmptyEnv;
        uint bodySupport = syntax.Support;
#else
        uint loose = _a.LooseBVars(bodyExpr);
        if (loose <= 1) return ValueStore.EmptyEnv;

        uint bodySupport = _a.SupportMask(bodyExpr);
#endif
        uint envSupport = ((bodySupport & ~ExprArena.SupportWideBit) >> 1) | (bodySupport & ExprArena.SupportWideBit);
        uint needed = loose - 1;
        if ((envSupport & ExprArena.SupportWideBit) != 0 || needed > 31)
            return TrimEnvWide(envId, bodyExpr, (int)needed, bitOffset: 1);

        return TrimEnvByMask(envId, (int)needed, envSupport);
    }

#if DIESIS_V5
    // For an exact narrow support the highest set bit fixes the length.
    // Keep the existing representation rule used by both materializers.
    private static bool DenseSupport(uint length, uint mask)
        => length <= 8 || BitOperations.PopCount(mask) * 2 >= length;
#endif

    [MethodImpl(NativeCode.Inline)]
    private uint TrimEnvByMask(uint envId, int needed, uint mask)
    {
#if DIESIS_V5
        bool exactMask = mask != 0u && needed == BitOperations.Log2(mask) + 1;
        if (exactMask && needed > 1 && base.TryGetTrimCache(envId, mask, out uint cached))
            return cached;
        uint frame;
        if (DenseSupport((uint)needed, mask))
        {
            frame = base.TryProjectFrame(envId, needed, mask);
            if (frame != ValueStore.EmptyEnv)
            {
                if (exactMask && needed > 1) base.PutTrimCache(envId, mask, frame);
                return frame;
            }
        }
        else if (exactMask)
        {
            frame = base.TryFrame(envId, mask, mask, wide: false);
            if (frame != ValueStore.EmptyEnv)
            {
                base.PutTrimCache(envId, mask, frame);
                return frame;
            }
        }
        frame = TrimEnvByMaskSlow(envId, needed, mask);
        if (exactMask && needed > 1) base.PutTrimCache(envId, mask, frame);
        return frame;
    }

    private uint TrimEnvByMaskSlow(uint envId, int needed, uint mask)
    {
#endif
#if DIESIS_V5
        Span<uint> slots = _leafScratch.AsSpan(0, 32);
        ref uint slotsBase = ref MemoryMarshal.GetReference(slots);
        ref EnvUnit envBase = ref Table.Before(in base.EnvUnits);
        int lastUsed = -1;
        int usedCount = 0;
        uint cur = envId;
        int idx = 0;
        while (idx < needed)
        {
            ref readonly EnvNode n = ref EnvNodes.After(ref envBase, (nint)cur);
            if (!n.IsFrame)
            {
                if (((mask >> idx) & 1u) != 0)
                {
                    Unsafe.Add(ref slotsBase, idx) = n.B;
                    lastUsed = idx;
                    usedCount++;
                }
                else
                {
                    Unsafe.Add(ref slotsBase, idx) = ValueStore.DummyVal;
                }
                idx++;
                cur = n.A;
            }
            else if (!n.IsSparse)
            {
                int avail = (int)n.B;
                int start = (int)n.A;
                int rem = needed - idx;
                if (rem > avail)
                    ThrowLooseBound(idx + avail);
                ref uint poolSrc = ref Unsafe.Add(ref Table.First(in base.EnvPool), start);
                for (int k = 0; k < rem; k++)
                {
                    if (((mask >> (idx + k)) & 1u) != 0)
                    {
                        Unsafe.Add(ref slotsBase, idx + k) = Unsafe.Add(ref poolSrc, k);
                        lastUsed = idx + k;
                        usedCount++;
                    }
                    else
                    {
                        Unsafe.Add(ref slotsBase, idx + k) = ValueStore.DummyVal;
                    }
                }
                break;
            }
            else
            {
                int rem = needed - idx;
                for (int k = 0; k < rem; k++)
                {
                    if (((mask >> (idx + k)) & 1u) != 0)
                    {
                        if (!base.TryLookupSparseFrame(in n, (uint)k, out uint v))
                            ThrowLooseBound(idx + k);
                        Unsafe.Add(ref slotsBase, idx + k) = v;
                        lastUsed = idx + k;
                        usedCount++;
                    }
                    else
                    {
                        Unsafe.Add(ref slotsBase, idx + k) = ValueStore.DummyVal;
                    }
                }
                break;
            }
        }

        if (lastUsed < 0) return ValueStore.EmptyEnv;
        if (lastUsed >= 8 && usedCount * 2 < lastUsed + 1)
        {
            Span<uint> pairs = _leafScratch.AsSpan(32, 32);
            ref uint pairBase = ref MemoryMarshal.GetReference(pairs);
            int p = 0;
            uint m = mask;
            while (m != 0)
            {
                int k = BitOperations.TrailingZeroCount(m);
                Unsafe.Add(ref pairBase, p++) = (uint)k;
                Unsafe.Add(ref pairBase, p++) = Unsafe.Add(ref slotsBase, k);
                m &= m - 1;
            }
            return base.EnvFrameSparse(pairs[..p]);
        }
        return base.EnvFrame(slots[..(lastUsed + 1)]);
#else
        Span<uint> slots = stackalloc uint[needed];
        int lastUsed = -1;
        int usedCount = 0;
        uint cur = envId;
        int idx = 0;
        while (idx < needed)
        {
            ref readonly EnvNode n = ref base.EnvAt(cur);
            if (!n.IsFrame)
            {
                if (((mask >> idx) & 1u) != 0)
                {
                    slots[idx] = n.B;
                    lastUsed = idx;
                    usedCount++;
                }
                else
                {
                    slots[idx] = ValueStore.DummyVal;
                }
                idx++;
                cur = n.A;
            }
            else if (!n.IsSparse)
            {
                int avail = (int)n.B;
                int start = (int)n.A;
                int rem = needed - idx;
                if (rem > avail)
                    throw new TypeCheckException($"Loose bound variable #{idx + avail} reached inference; the term is not closed.");
                for (int k = 0; k < rem; k++)
                {
                    if (((mask >> (idx + k)) & 1u) != 0)
                    {
                        slots[idx + k] = base.EnvPool[start + k];
                        lastUsed = idx + k;
                        usedCount++;
                    }
                    else
                    {
                        slots[idx + k] = ValueStore.DummyVal;
                    }
                }
                break;
            }
            else
            {
                int rem = needed - idx;
                for (int k = 0; k < rem; k++)
                {
                    if (((mask >> (idx + k)) & 1u) != 0)
                    {
                        if (!base.TryLookupSparseFrame(in n, (uint)k, out uint v))
                            throw new TypeCheckException($"Loose bound variable #{idx + k} reached inference; the term is not closed.");
                        slots[idx + k] = v;
                        lastUsed = idx + k;
                        usedCount++;
                    }
                    else
                    {
                        slots[idx + k] = ValueStore.DummyVal;
                    }
                }
                break;
            }
        }

        if (lastUsed < 0) return ValueStore.EmptyEnv;
        if (lastUsed >= 8 && usedCount * 2 < lastUsed + 1)
        {
            Span<uint> pairs = stackalloc uint[usedCount * 2];
            int p = 0;
            for (int k = 0; k <= lastUsed; k++)
            {
                if (((mask >> k) & 1u) != 0)
                {
                    pairs[p++] = (uint)k;
                    pairs[p++] = slots[k];
                }
            }
            return base.EnvFrameSparse(pairs);
        }
        return base.EnvFrame(slots[..(lastUsed + 1)]);
#endif
    }

    private uint TrimEnvWide(uint envId, ExprId expr, int needed, int bitOffset)
    {
#if DIESIS_V5
        ulong singleWord = 0UL;
        ReadOnlySpan<ulong> bits;
        if (TermAt(expr).Loose <= 64)
        {
            singleWord = GetWide1Support(expr);
            ulong reads = singleWord >> bitOffset;
            if (reads == 0) return ValueStore.EmptyEnv;
            uint made = base.TryFrame(envId, reads, reads, wide: true);
            if (made != ValueStore.EmptyEnv) return made;
            bits = MemoryMarshal.CreateReadOnlySpan(ref singleWord, 1);
        }
        else
        {
            bits = GetWideSupport(expr);
            // The callers have the number in 16 bits.
            needed = (int)_a.LooseBVars(expr) - bitOffset;
        }
#else
        ulong[] bits = GetWideSupport(expr);
#endif
        int usedCount = 0;
        int lastUsed = -1;
        for (int i = 0; i < bits.Length; i++)
        {
            ulong w = bits[i];
            if (w == 0) continue;
            int bitBase = i << 6;
            while (w != 0)
            {
                int tz = BitOperations.TrailingZeroCount(w);
                int idx = bitBase + tz - bitOffset;
                if (idx >= 0 && idx < needed)
                {
                    usedCount++;
                    if (idx > lastUsed) lastUsed = idx;
                }
                w &= w - 1;
            }
        }

        if (lastUsed < 0) return ValueStore.EmptyEnv;

        bool useSparse = usedCount * 2 < lastUsed + 1;
        int bufLen = useSparse ? usedCount * 2 : lastUsed + 1;
        uint[]? rented = bufLen <= 128 ? null : ArrayPool<uint>.Shared.Rent(bufLen);
        Span<uint> buf = rented is null ? _leafScratch.AsSpan(0, bufLen) : rented.AsSpan(0, bufLen);
        try
        {
#if DIESIS_V5
            if (useSparse)
            {
                int wp = 0;
                for (int i = 0; i < bits.Length; i++)
                {
                    ulong w = bits[i];
                    if (w == 0) continue;
                    int bitBase = i << 6;
                    while (w != 0)
                    {
                        int tz = BitOperations.TrailingZeroCount(w);
                        int k = bitBase + tz - bitOffset;
                        if ((uint)k < (uint)needed)
                        {
                            if (!base.TryEnvLookup(envId, (uint)k, out uint v))
                                ThrowLooseBound(k);
                            buf[wp++] = (uint)k;
                            buf[wp++] = v;
                        }
                        w &= w - 1;
                    }
                }
                return base.EnvFrameSparse(buf[..wp]);
            }
#endif
            int writePos = 0;
            uint cur = envId;
            int idx = 0;
            int limit = lastUsed + 1;
            while (idx < limit)
            {
                ref readonly EnvNode n = ref base.EnvAt(cur);
                if (!n.IsFrame)
                {
                    int b = idx + bitOffset;
                    bool used = (b >> 6) < bits.Length && ((bits[b >> 6] >> (b & 63)) & 1UL) != 0;
                    if (useSparse)
                    {
                        if (used)
                        {
                            buf[writePos++] = (uint)idx;
                            buf[writePos++] = n.B;
                        }
                    }
                    else
                    {
                        buf[idx] = used ? n.B : ValueStore.DummyVal;
                    }
                    idx++;
                    cur = n.A;
                }
                else if (!n.IsSparse)
                {
                    int avail = (int)n.B;
                    int start = (int)n.A;
                    int rem = limit - idx;
                    if (rem > avail)
#if DIESIS_V5
                        ThrowLooseBound(idx + avail);
#else
                        throw new TypeCheckException($"Loose bound variable #{idx + avail} reached inference; the term is not closed.");
#endif
                    for (int k = 0; k < rem; k++)
                    {
                        int b = idx + k + bitOffset;
                        bool used = (b >> 6) < bits.Length && ((bits[b >> 6] >> (b & 63)) & 1UL) != 0;
                        if (useSparse)
                        {
                            if (used)
                            {
                                buf[writePos++] = (uint)(idx + k);
                                buf[writePos++] = base.EnvPool[start + k];
                            }
                        }
                        else
                        {
                            buf[idx + k] = used ? base.EnvPool[start + k] : ValueStore.DummyVal;
                        }
                    }
                    break;
                }
                else
                {
                    int rem = limit - idx;
                    for (int k = 0; k < rem; k++)
                    {
                        int b = idx + k + bitOffset;
                        bool used = (b >> 6) < bits.Length && ((bits[b >> 6] >> (b & 63)) & 1UL) != 0;
                        if (used)
                        {
                            if (!base.TryLookupSparseFrame(in n, (uint)k, out uint v))
#if DIESIS_V5
                                ThrowLooseBound(idx + k);
#else
                                throw new TypeCheckException($"Loose bound variable #{idx + k} reached inference; the term is not closed.");
#endif
                            if (useSparse)
                            {
                                buf[writePos++] = (uint)(idx + k);
                                buf[writePos++] = v;
                            }
                            else
                            {
                                buf[idx + k] = v;
                            }
                        }
                        else if (!useSparse)
                        {
                            buf[idx + k] = ValueStore.DummyVal;
                        }
                    }
                    break;
                }
            }

            return useSparse ? base.EnvFrameSparse(buf[..writePos]) : base.EnvFrame(buf);
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }

    /// <summary>
    /// Materializes a reversed stack argument slice (<c>revEnv[revEnv.Length - 1 - k] == BVar(k)</c>)
    /// into a trimmed <see cref="ValueStore.EnvFrame"/> containing only the slots <paramref name="expr"/> reads.
    /// </summary>
    [MethodImpl(NativeCode.Inline)]
    private uint MaterializeRevEnv(ReadOnlySpan<uint> revEnv, ExprId expr)
    {
        int n = revEnv.Length;
        if (n == 0) return ValueStore.EmptyEnv;
#if DIESIS_V5
        ref readonly Node syntax = ref TermAt(expr);
        uint loose = syntax.Loose;
#else
        uint loose = _a.LooseBVars(expr);
#endif
        if (loose == 0) return ValueStore.EmptyEnv;
        if (loose > (uint)n)
#if DIESIS_V5
            ThrowLooseBound(n);
#else
            throw new TypeCheckException($"Loose bound variable #{n} reached inference; the term is not closed.");
#endif

#if DIESIS_V5
        uint support = syntax.Support;
#else
        uint support = _a.SupportMask(expr);
#endif
        bool wide = (support & ExprArena.SupportWideBit) != 0 || loose > 31;
#if DIESIS_V5
        if (!wide)
        {
            uint frame = DenseSupport(loose, support)
                ? base.TryRegisterFrame(revEnv[^(int)loose..], support)
                : base.TryRegisterSparseFrame(revEnv[^(int)loose..], support);
            if (frame != ValueStore.EmptyEnv) return frame;
        }
        return MaterializeRevEnvSlow(revEnv, expr, loose, support, wide);
    }

    [MethodImpl(NativeCode.Inline)]
    private uint MaterializeRevEnvForBinderBody(ReadOnlySpan<uint> revEnv, ExprId bodyExpr, in Node bodyNode)
    {
        uint loose = bodyNode.Loose;
        if (loose <= 1) return ValueStore.EmptyEnv;
        uint needed = loose - 1;
        int n = revEnv.Length;
        if (needed > (uint)n) ThrowLooseBound(n);

        uint bodySupport = bodyNode.Support;
        uint envSupport = ((bodySupport & ~ExprArena.SupportWideBit) >> 1) | (bodySupport & ExprArena.SupportWideBit);
        bool wide = (envSupport & ExprArena.SupportWideBit) != 0 || needed > 31;
        if (!wide)
        {
            uint frame = DenseSupport(needed, envSupport)
                ? base.TryRegisterFrame(revEnv[^(int)needed..], envSupport)
                : base.TryRegisterSparseFrame(revEnv[^(int)needed..], envSupport);
            if (frame != ValueStore.EmptyEnv) return frame;
        }
        return MaterializeRevEnvSlow(revEnv, bodyExpr, needed, envSupport, wide, bitOffset: 1);
    }

    private uint MaterializeRevEnvSlow(ReadOnlySpan<uint> revEnv, ExprId expr, uint loose, uint support, bool wide, int bitOffset = 0)
    {
        int n = revEnv.Length;
        // The callers have the number in 16 bits, and only such a term can have more.
        if (wide)
        {
            loose = _a.LooseBVars(expr) - (uint)bitOffset;
            if (loose > (uint)n) ThrowLooseBound(n);
        }
#endif
        ReadOnlySpan<ulong> wideBits = wide ? GetWideSupport(expr) : default;
        int count = (int)loose;
        int usedCount = 0;
        int lastUsed = -1;
        for (int k = 0; k < count; k++)
        {
#if DIESIS_V5
            int b = k + bitOffset;
            bool used = wide
                ? ((b >> 6) < wideBits.Length && ((wideBits[b >> 6] >> (b & 63)) & 1UL) != 0)
                : (((support >> k) & 1u) != 0);
#else
            bool used = wide
                ? ((k >> 6) < wideBits.Length && ((wideBits[k >> 6] >> (k & 63)) & 1UL) != 0)
                : (((support >> k) & 1u) != 0);
#endif
            if (used)
            {
                usedCount++;
                lastUsed = k;
            }
        }
        if (lastUsed < 0) return ValueStore.EmptyEnv;

        bool useSparse = lastUsed >= 8 && usedCount * 2 < lastUsed + 1;
        int bufLen = useSparse ? usedCount * 2 : lastUsed + 1;
        uint[]? rented = bufLen <= 128 ? null : ArrayPool<uint>.Shared.Rent(bufLen);
        Span<uint> buf = rented is null ? _leafScratch.AsSpan(0, bufLen) : rented.AsSpan(0, bufLen);
        try
        {
            int p = 0;
            for (int k = 0; k <= lastUsed; k++)
            {
#if DIESIS_V5
                int b = k + bitOffset;
                bool used = wide
                    ? ((b >> 6) < wideBits.Length && ((wideBits[b >> 6] >> (b & 63)) & 1UL) != 0)
                    : (((support >> k) & 1u) != 0);
#else
                bool used = wide
                    ? ((k >> 6) < wideBits.Length && ((wideBits[k >> 6] >> (k & 63)) & 1UL) != 0)
                    : (((support >> k) & 1u) != 0);
#endif
                if (useSparse)
                {
                    if (used)
                    {
                        buf[p++] = (uint)k;
                        buf[p++] = revEnv[n - 1 - k];
                    }
                }
                else
                {
                    buf[k] = used ? revEnv[n - 1 - k] : ValueStore.DummyVal;
                }
            }
            return useSparse ? base.EnvFrameSparse(buf[..p]) : base.EnvFrame(buf);
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }

    // ---- universe level evaluation ---------------------------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private LevelId EvalLevel(LevelId level, uint subId)
    {
        if (subId == ValueStore.EmptySub || !_lv.HasParam(level))
            return level;
#if DIESIS_V5
        if (_lv.TryGetParamOrSuccParam(level, out int pName, out bool isSucc))
        {
            ref readonly LevelSubNode s = ref base.SubAt(subId);
            LevelId mapped;
            if (s.Param0 == pName) mapped = s.Val0;
            else if (s.Param1 == pName) mapped = s.Val1;
            else if (s.Param2 == pName) mapped = s.Val2;
            else return EvalLevelSlow(level, subId);
            return isSucc ? _lv.Succ(mapped) : mapped;
        }
#endif
        return EvalLevelSlow(level, subId);
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool MatchesSortLevelSlow(uint actualLevelVal, ExprId domExpr, uint sub)
        => MatchesSortLevel(actualLevelVal, new LevelId((int)TermAt(domExpr).A), sub);

    // Most are a parameter or its successor under a substitution. That way calls nothing, and
    // the others go on by a jump, which NoInlining would forbid.
    private bool MatchesSortLevel(uint actualLevelVal, LevelId domLevel, uint sub)
    {
        if (sub == ValueStore.EmptySub) return SortLevelIs(actualLevelVal, domLevel);
        LevelArena levels = _lv;
        if (!levels.TryGetEarlyParam(domLevel, out int name, out bool isSucc)) return MatchesOtherSortLevel(actualLevelVal, domLevel, sub);
        ref readonly LevelSubNode s = ref Table.AtField(in base.Subs, (nint)sub);
        LevelId value;
        if (s.Param0 == name) value = s.Val0;
        else if (s.Param1 == name) value = s.Val1;
        else if (s.Param2 == name) value = s.Val2;
        else return MatchesOtherSortLevel(actualLevelVal, domLevel, sub);
        if (!isSucc) return actualLevelVal == (uint)value.Value;
        return levels.IsEarlySuccOf(new LevelId((int)actualLevelVal), value) || IsSuccessor(actualLevelVal, value);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool MatchesOtherSortLevel(uint actualLevelVal, LevelId domLevel, uint sub)
    {
        if (sub == ValueStore.EmptySub || !_lv.HasParam(domLevel))
            return SortLevelIs(actualLevelVal, domLevel);
        if (_lv.TryGetParamOrSuccParam(domLevel, out int pName, out bool isSucc))
        {
            ref readonly LevelSubNode s = ref base.SubAt(sub);
            LevelId ev;
            if (s.Param0 == pName) ev = s.Val0;
            else if (s.Param1 == pName) ev = s.Val1;
            else if (s.Param2 == pName) ev = s.Val2;
            else if (!TryLaterParameter(in s, pName, out ev)) return actualLevelVal == (uint)EvalLevelSlow(domLevel, sub).Value;
            // A substituted level is already normal. Its successor is normal
            // too unless it is a maximum, which keeps offsets on its operands.
            return isSucc
                ? _lv.IsSuccOf(new LevelId((int)actualLevelVal), ev) || SortLevelIsNormal(actualLevelVal, _lv.Succ(ev))
                : actualLevelVal == (uint)ev.Value;
        }
        return actualLevelVal == (uint)EvalLevelSlow(domLevel, sub).Value;
    }
#endif

#if DIESIS_V5
    // Whether a substitution gives each of its parameters that parameter itself.
    internal bool StandForThemselves(NameId[] parameters, ReadOnlySpan<LevelId> levels)
    {
        if (parameters.Length != levels.Length) return false;
        for (int i = 0; i < parameters.Length; i++)
            if (!_lv.TryGetParamName(levels[i], out int name) || name != parameters[i].Value) return false;
        return true;
    }

    // Values hold universe levels in normal form. Equivalent levels written
    // differently then intern as one sort or one constant, and identity
    // settles comparisons that would otherwise reach level arithmetic.
    // Normalization preserves equivalence, which conversion already assumes.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private new uint MkSort(LevelId level)
        => base.TryGetSort(level, out uint value) ? value : MkSortSlow(level);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint MkSortSlow(LevelId level)
    {
        // Prop and its type already have canonical levels. In particular a
        // declaration of Prop needs only the original inference step.
        if (level == LevelArena.Zero || _lv.IsSuccOf(level, LevelArena.Zero))
            return base.MkSort(level);
        return base.InternSortAs(level, _lv.Normalize(level, _levelStep));
    }

    // The level a sort value holds against a level as written.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool SortLevelIs(uint actualLevelVal, LevelId written)
        => actualLevelVal == (uint)written.Value || SortLevelIsNormal(actualLevelVal, written);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool SortLevelIsNormal(uint actualLevelVal, LevelId written)
        => actualLevelVal == (uint)_lv.Normalize(written, _levelStep).Value;

    private uint InternNormalList(ReadOnlySpan<LevelId> levels)
    {
        int len = levels.Length;
        LevelId[] buf = len <= _normalLvlBuf.Length ? _normalLvlBuf : new LevelId[len];
        for (int i = 0; i < len; i++)
            buf[i] = _lv.Normalize(levels[i], _levelStep);
        return base.InternLevelList(buf.AsSpan(0, len));
    }

    private readonly LevelId[] _normalLvlBuf = new LevelId[16];

    // The value of a parameter past the first three, or of its successor. Those are not held in line.
    // The values of a substitution are normal, so this is what the memo of the general way would give.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryLaterParameter(in LevelSubNode by, int name, out LevelId value)
    {
        NameId[] names = base.ParamsOf(in by);
        ReadOnlySpan<LevelId> values = base.LevelListSpan(by.LevelListId);
        if (values.Length == names.Length)
        {
            for (int i = 3; i < names.Length && i < values.Length; i++)
            {
                if (names[i].Value != name) continue;
                value = values[i];
                return true;
            }
        }
        value = default;
        return false;
    }

    // EvalLevel followed by Normalize. Interned level lists, and so the values
    // of a substitution, are normal, as is the result of the slow path. The
    // successor of a normal level is normal unless that level is a maximum.
    private LevelId EvalLevelNormal(LevelId level, uint subId)
    {
        if (subId != ValueStore.EmptySub && _lv.HasParam(level))
        {
            if (!_lv.TryGetParamOrSuccParam(level, out int pName, out bool isSucc))
                return EvalLevelSlow(level, subId);
            ref readonly LevelSubNode s = ref base.SubAt(subId);
            LevelId mapped;
            if (s.Param0 == pName) mapped = s.Val0;
            else if (s.Param1 == pName) mapped = s.Val1;
            else if (s.Param2 == pName) mapped = s.Val2;
            else if (!TryLaterParameter(in s, pName, out mapped)) return EvalLevelSlow(level, subId);
            if (!isSucc) return mapped;
            return _lv.Kind(mapped) == LevelKind.Max
                ? _lv.Normalize(_lv.Succ(mapped), _levelStep)
                : _lv.Succ(mapped);
        }
        return _lv.Normalize(level, _levelStep);
    }
#else
    private new uint MkSort(LevelId level) => base.MkSort(level);

    private static bool SortLevelIs(uint actualLevelVal, LevelId written)
        => actualLevelVal == (uint)written.Value;
#endif

#if DIESIS_V5
    // What InstantiateParams gives for as many parameters as values. Most
    // levels are a maximum of two parameters, and the substitution holds the
    // first three in line. The limit on the depth spares the look at the
    // stack. Below it the general method takes over, which has one.
    private const int LevelWalk = 6;

    private LevelId LevelUnder(LevelId level, in LevelSubNode by, ReadOnlySpan<LevelId> values, int depth)
    {
        LevelKind kind = _lv.Inspect(level, out LevelTraits flags, out int a, out int b);
        if ((flags & LevelTraits.HasParam) == 0) return level;
        if (kind == LevelKind.Param)
        {
            if (a == by.Param0) return by.Val0;
            if (a == by.Param1) return by.Val1;
            if (a == by.Param2) return by.Val2;
            NameId[] names = base.ParamsOf(in by);
            for (int i = 3; i < names.Length; i++)
                if (names[i].Value == a) return values[i];
            return level;
        }
        if (depth == 0) return _lv.InstantiateParams(level, base.ParamsOf(in by), values);
        LevelId left = new(a);
        LevelId newLeft = LevelUnder(left, in by, values, depth - 1);
        if (kind == LevelKind.Succ) return newLeft == left ? level : _lv.Succ(newLeft);
        LevelId right = new(b);
        LevelId newRight = LevelUnder(right, in by, values, depth - 1);
        if (newLeft == left && newRight == right) return level;
        return kind == LevelKind.Max ? _lv.MaxInstantiated(newLeft, newRight) : _lv.IMaxInstantiated(newLeft, newRight);
    }
#endif

    private LevelId EvalLevelSlow(LevelId level, uint subId)
    {
#if DIESIS_V5
        ref ValueStore.Key2ValSlot slot = ref base.LevelSubstSlot(subId, level, out uint epoch);
        if (slot.Epoch == epoch && slot.KeyA == subId && slot.KeyB == (uint)level.Value)
            return new((int)slot.Val);
        return EvalLevelAnew(level, subId, ref slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private LevelId EvalLevelAnew(LevelId level, uint subId, ref ValueStore.Key2ValSlot slot)
    {
        ref readonly LevelSubNode sub = ref base.SubAt(subId);
        ReadOnlySpan<LevelId> values = base.LevelListSpan(sub.LevelListId);
        LevelId res = values.Length == base.ParamsOf(in sub).Length
            ? LevelUnder(level, in sub, values, LevelWalk)
            : _lv.InstantiateParams(level, base.ParamsOf(in sub), values);
        res = _lv.Normalize(res, _levelStep);
        slot.Epoch = base.LevelEpoch;
        slot.KeyA = subId;
        slot.KeyB = (uint)level.Value;
        slot.Val = (uint)res.Value;
        return res;
#else
        if (base.TryGetLevelSubst(subId, level, out LevelId cached))
            return cached;

        ref readonly LevelSubNode sub = ref base.SubAt(subId);
        LevelId res = _lv.InstantiateParams(level, base.ParamsOf(in sub), base.LevelListSpan(sub.LevelListId));
        base.PutLevelSubst(subId, level, res);
        return res;
#endif
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalConst(ExprId expr, in Node node, uint subId)
    {
#if DIESIS_V5
        if (node.B == 0) return base.MkConstMono(new NameId((int)node.A));
#endif
        uint sub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if (base.TryGetEvalConst(expr, sub, out uint value)) return value;
#if DIESIS_V5
        return EvalConstSlow(expr, new NameId((int)node.A), sub, node.B);
#else
        return EvalConstSlow(expr, new NameId((int)node.A), sub);
#endif
    }

#if DIESIS_V5
    // As EvalPlanConstSlow: most lists are known from another constant, and most constants from another
    // term. That way saves no register and leaves by a jump. No table has an entry for the empty list.
    private uint EvalConstSlow(ExprId expr, NameId name, uint sub, uint srcListId)
    {
        uint levels;
        if (sub == ValueStore.EmptySub)
        {
            if (!base.TryGetIdentLevelList(srcListId, out levels)) return EvalConstNewList(expr, name, sub, srcListId);
        }
        else if (!base.TryGetLevelListSubst(sub, srcListId, out levels)) return EvalConstNewList(expr, name, sub, srcListId);
        uint first = base.ConstPolyAt((uint)name.Value, levels);
        if (first == 0) return base.PutNewEvalConst(expr, sub, (uint)name.Value, levels);
        return base.PutEvalConst(expr, sub, first);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalConstNewList(ExprId expr, NameId name, uint sub, uint srcListId)
        => base.PutEvalConst(expr, sub, base.MkConst(name, EvalList(srcListId, sub)));

    private uint EvalConstLevelList(ExprId expr, uint sub)
        => EvalList(_a.ConstLevelsId(expr), sub);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalList(uint srcListId, uint subId)
    {
        if (srcListId == 0) return ValueStore.EmptyLevelList;
        if (subId == ValueStore.EmptySub)
        {
            if (base.TryGetIdentLevelList(srcListId, out uint identCached))
                return identCached;
            return RegisterList(srcListId);
        }
        if (base.TryGetLevelListSubst(subId, srcListId, out uint cached))
            return cached;
        return SubstituteList(srcListId, subId);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalNonZeroList(uint srcListId, uint subId)
    {
        if (subId == ValueStore.EmptySub)
            return base.TryGetIdentLevelList(srcListId, out uint identCached)
                ? identCached
                : RegisterList(srcListId);
        return base.TryGetLevelListSubst(subId, srcListId, out uint cached)
            ? cached
            : SubstituteList(srcListId, subId);
    }

    private uint RegisterList(uint srcListId)
    {
        ReadOnlySpan<LevelId> src = _a.LevelList((int)srcListId);
        uint identId = InternNormalList(src);
        base.PutIdentLevelList(srcListId, identId);
        return identId;
    }

    // A level of a list that is no parameter. Most are maxima that read some,
    // and EvalLevelNormal would pass those on after asking the same again.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private LevelId EvalWrittenLevel(LevelId level, LevelKind kind, LevelTraits traits, uint subId)
        => kind is LevelKind.Max or LevelKind.IMax && (traits & LevelTraits.HasParam) != 0
            ? EvalLevelSlow(level, subId)
            : EvalLevelNormal(level, subId);

    // Three lists in four have only parameters. Which ones, does not change with the substitution, so it is
    // read once for each list of parameters.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint SubstituteList(uint srcListId, uint subId)
    {
        ref readonly LevelSubNode sub = ref base.SubAt(subId);
        if (!base.TryGetPicks(sub.Group, srcListId, out ulong picks)) return SubstituteNewList(srcListId, subId);
        if (picks == 0) return SubstituteOtherList(srcListId, subId);
        uint list = sub.LevelListId;
        if (picks != ValueStore.AllInOrder && !base.TryPickLevels(list, picks, out list)) return SubstituteOtherList(srcListId, subId);
        base.PutLevelListSubst(subId, srcListId, list);
        return list;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint SubstituteNewList(uint srcListId, uint subId)
    {
        ref readonly LevelSubNode sub = ref base.SubAt(subId);
        if (sub.Group == 0) return SubstituteOtherList(srcListId, subId);
        NameId[] names = base.ParamsOf(in sub);
        ReadOnlySpan<LevelId> levels = _a.LevelList((int)srcListId);
        ulong picks = 0;
        if (levels.Length <= sizeof(ulong) && names.Length < byte.MaxValue)
        {
            bool inOrder = levels.Length == names.Length;
            for (int i = 0; i < levels.Length; i++)
            {
                int at = _lv.TryGetParamName(levels[i], out int name) ? Array.IndexOf(names, new NameId(name)) : -1;
                if (at < 0)
                {
                    picks = 0;
                    inOrder = false;
                    break;
                }
                inOrder &= at == i;
                picks |= (ulong)(uint)(at + 1) << (i * 8);
            }
            if (inOrder) picks = ValueStore.AllInOrder;
        }
        base.RememberPicks(sub.Group, srcListId, picks);
        return picks == 0 ? SubstituteOtherList(srcListId, subId) : SubstituteList(srcListId, subId);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint SubstituteOtherList(uint srcListId, uint subId)
    {
        ReadOnlySpan<LevelId> src = _a.LevelList((int)srcListId);
#else
    private uint EvalConstSlow(ExprId expr, NameId name, uint sub)
        => base.PutEvalConst(expr, sub, base.MkConst(name, EvalConstLevelList(expr, sub)));

    private uint EvalConstLevelList(ExprId constExpr, uint subId)
    {
        uint srcListId = _a.ConstLevelsId(constExpr);
        if (srcListId == 0) return ValueStore.EmptyLevelList;

        if (subId == ValueStore.EmptySub)
        {
            if (base.TryGetIdentLevelList(srcListId, out uint identCached))
                return identCached;
            uint identId = base.InternLevelList(_a.ConstLevels(constExpr));
            base.PutIdentLevelList(srcListId, identId);
            return identId;
        }

        if (base.TryGetLevelListSubst(subId, srcListId, out uint cached))
            return cached;

        ReadOnlySpan<LevelId> src = _a.ConstLevels(constExpr);
#endif
        int len = src.Length;
        if (len == 1)
        {
#if DIESIS_V5
            LevelId s0 = src[0];
            ref readonly LevelSubNode sub = ref base.SubAt(subId);
            LevelId mapped;
            LevelKind kind = _lv.Inspect(s0, out LevelTraits traits, out int p0, out _);
            if (kind != LevelKind.Param) mapped = EvalWrittenLevel(s0, kind, traits, subId);
            else if (sub.Param0 == p0) mapped = sub.Val0;
            else if (sub.Param1 == p0) mapped = sub.Val1;
            else if (sub.Param2 == p0) mapped = sub.Val2;
            else mapped = EvalLevelNormal(s0, subId);
            uint dstId = base.InternLevelList1(mapped);
#else
            LevelId mapped = EvalLevel(src[0], subId);
            ReadOnlySpan<LevelId> single = new ReadOnlySpan<LevelId>(in mapped);
            uint dstId = base.InternLevelList(single);
#endif
            base.PutLevelListSubst(subId, srcListId, dstId);
            return dstId;
        }
#if DIESIS_V5
        if (len <= 16)
        {
            ref LevelId srcBase = ref MemoryMarshal.GetReference(src);
            ref LevelId dstBase = ref Table.First(in _subLvlBuf);
            // The common levels are read here, as EvalLevelNormal would read
            // them. It keeps every other level and the successor of a maximum.
            ref readonly LevelSubNode by = ref base.SubAt(subId);
            LevelArena levels = _lv;
            for (nint i = 0, n = len; i < n; i++)
            {
                LevelId level = Unsafe.Add(ref srcBase, i);
                LevelId mapped;
                LevelKind kind = levels.Inspect(level, out LevelTraits traits, out int name, out _);
                if (kind != LevelKind.Param) mapped = EvalWrittenLevel(level, kind, traits, subId);
                else if (name == by.Param0) mapped = by.Val0;
                else if (name == by.Param1) mapped = by.Val1;
                else if (name == by.Param2) mapped = by.Val2;
                else if (!TryLaterParameter(in by, name, out mapped)) mapped = EvalLevelNormal(level, subId);
                Unsafe.Add(ref dstBase, i) = mapped;
            }
            uint dstId = base.InternLevelList(_subLvlBuf.AsSpan(0, len));
            base.PutLevelListSubst(subId, srcListId, dstId);
            return dstId;
        }
#endif
        LevelId[]? rented = len <= 16 ? null : ArrayPool<LevelId>.Shared.Rent(len);
        Unsafe.SkipInit(out Inline16<LevelId> dstFrame);
        Span<LevelId> dst = rented is null ? dstFrame[..len] : rented.AsSpan(0, len);
        try
        {
            for (int i = 0; i < len; i++)
#if DIESIS_V5
                dst[i] = EvalLevelNormal(src[i], subId);
#else
                dst[i] = EvalLevel(src[i], subId);
#endif

            uint dstId = base.InternLevelList(dst);
            base.PutLevelListSubst(subId, srcListId, dstId);
            return dstId;
        }
        finally
        {
            if (rented is not null) ArrayPool<LevelId>.Shared.Return(rented);
        }
    }

    // ---- eager term evaluation into interned values ----------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint NextRevEpoch()
    {
        uint ep = ++_revEpoch;
        if (ep == 0)
        {
            Array.Clear(_revMemo);
            ep = _revEpoch = 1;
#if DIESIS_V5
            // A caller from before the wrap can still store a value under its own epoch when it
            // returns. The next reset, when no caller is left, clears those as well.
            _revWrapped = true;
#endif
        }
        return ep;
    }

    /// <summary>
    /// Fast evaluation against a reversed stack argument slice (<c>revEnv[revEnv.Length - 1 - k] == BVar(k)</c>)
    /// using a small memo stamped by <paramref name="revEpoch"/>. If another
    /// expression in this slice occupies the slot, use the ordinary evaluator
    /// and its growable cache for the competing subtree. Evicting shared
    /// children in turn can expand a linear graph exponentially.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalRev(ExprId expr, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        CountStep();
        ref readonly Node node = ref TermAt(expr);
        if (node.Tag == ExprKind.BVar)
        {
            if (node.A >= (uint)revEnv.Length) return LooseArgument(node.A);
            return revEnv[revEnv.Length - 1 - (int)node.A];
        }
        if (node.Tag == ExprKind.Const)
        {
            CountStep();
            return EvalConst(expr, in node, subId);
        }
        return EvalRevCompound(expr, in node, revEnv, subId, revEpoch);
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevClosed(ExprId expr, uint subId)
        => Eval(expr, ValueStore.EmptyEnv, subId);
#endif

    private static uint LooseArgument(uint idx)
        => throw new TypeCheckException($"Loose bound variable #{idx} reached inference; the term is not closed.");

#if DIESIS_V5
    // Inline the call-local probe with the argument read. Keep closed
    // evaluation and the miss path out of the caller's frame.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalRevCompound(ExprId expr, in Node node, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        if (node.Loose == 0)
            return EvalRevClosed(expr, subId);

        if (node.Tag == ExprKind.App) return EvalRevMiss(expr, in node, revEnv, subId, revEpoch);
        if (node.Tag == ExprKind.Proj)
        {
            // An expression can read the same locals at different depths.
            // A lookup still checks the length for hits within a call.
            uint rLen = (uint)revEnv.Length;
            ref RevMemoSlot ms = ref Unsafe.Add(ref Table.First(in _revMemo), (nint)(expr.Value & RevMemoMask));
            if (ms.Epoch == revEpoch && ms.Len == rLen)
            {
                if (ms.ExprId == expr.Value) return ms.Val;
                return EvalRevCollision(expr, revEnv, subId);
            }
        }
        return EvalRevMissNonApp(expr, in node, revEnv, subId, revEpoch);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevCollision(ExprId expr, ReadOnlySpan<uint> revEnv, uint subId)
        => Eval(expr, MaterializeRevEnv(revEnv, expr), subId);

    // The value of an application over the registers. This method asks for one that an earlier
    // call made, see RevApp. It calls nothing except as its last step, so a value that is
    // there costs no frame. None of the methods that it goes on with is marked against
    // inlining if it ends in a call itself: the last call of one so marked is never a jump.
    private uint EvalRevMiss(ExprId expr, in Node node, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        uint number = ShapeNumber(expr.Value);
        ulong support = node.Reads;
        if ((long)support <= 0 || (number & ShapeNumbers.Named) != 0 || node.Loose > (uint)revEnv.Length || _scratchDepth != 0)
            return EvalRevForCall(expr, in node, revEnv, subId, revEpoch);
        if (BitOperations.PopCount(support) > RevAppCaptures)
            return EvalRevWide(expr, in node, revEnv, subId, revEpoch);
        uint sub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        uint rep = number & ShapeNumbers.Name;
        ulong term = ((ulong)rep << 32) | _generation;
        ref uint top = ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), (nint)(uint)revEnv.Length - 1);
        ulong first = Unsafe.Add(ref top, -Bits.Lowest(support)), second = 0;
        if ((support &= support - 1) != 0)
        {
            first |= (ulong)Unsafe.Add(ref top, -Bits.Lowest(support)) << 32;
            if ((support &= support - 1) != 0)
            {
                second = Unsafe.Add(ref top, -Bits.Lowest(support));
                if ((support &= support - 1) != 0)
                    second |= (ulong)Unsafe.Add(ref top, -Bits.Lowest(support)) << 32;
            }
        }
        uint hash = (uint)ShapeHash(ShapeHash(rep ^ (sub << 16), first), second);
        ref RevApp known = ref Unsafe.Add(ref Table.First(in _revApps), (nint)(hash & _mask17));
        if (known.First == first && known.Term == term && known.Second == second && known.Sub == sub && (int)known.Value >= 0)
            return known.Value;
        if (_revAppMark == _lastRevAppMark)
            return EvalRevForCall(expr, in node, revEnv, subId, revEpoch);
        known.Term = term;
        known.First = first;
        known.Second = second;
        known.Sub = sub;
        known.Value = NextPending();
        return EvalRevKept(expr, revEnv, subId, revEpoch, ref known.Value);
    }

    // As above for a term with more captured values.
    private uint EvalRevWide(ExprId expr, in Node node, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        uint number = ShapeNumber(expr.Value);
        ulong support = node.Reads;
        if (BitOperations.PopCount(support) > WideRevApp.Captures || _revAppMark == _lastRevAppMark)
            return EvalRevForCall(expr, in node, revEnv, subId, revEpoch);
        uint sub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        ulong term = ((ulong)(number & ShapeNumbers.Name) << 32) | _generation;
        ref uint top = ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), (nint)(uint)revEnv.Length - 1);
        ref uint kept = ref WideRevAppPlace(term, support, ref top, sub);
        return (int)kept >= 0 ? kept : EvalRevKept(expr, revEnv, subId, revEpoch, ref kept);
    }

    // The place holds the mark of this call, and its value takes the place of the mark.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevKept(ExprId expr, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch, ref uint kept)
    {
        uint pending = kept;
        uint res = EvalRevParts(expr, in TermAt(expr), revEnv, subId, revEpoch);
        // Unless its own parts took the place in the meantime.
        if (kept == pending) kept = res;
        return res;
    }

    // Any other term is remembered for the call only.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevForCall(ExprId expr, in Node node, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        ref RevMemoSlot ms = ref Table.AtField(in _revMemo, (nint)(expr.Value & RevMemoMask));
        if (ms.Epoch == revEpoch && ms.Len == (uint)revEnv.Length)
        {
            if (ms.ExprId == expr.Value) return ms.Val;
            return EvalRevCollision(expr, revEnv, subId);
        }
        uint res = EvalRevParts(expr, in node, revEnv, subId, revEpoch);
        ms = ref Table.AtField(in _revMemo, (nint)(expr.Value & RevMemoMask));
        ms.Epoch = revEpoch;
        ms.ExprId = expr.Value;
        ms.Len = (uint)revEnv.Length;
        ms.Val = res;
        return res;
    }

    // In its callers, which keep little: a program that is not there yet is made by another method.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalRevParts(ExprId expr, in Node node, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        ref readonly ApplicationCode code = ref Table.AtField(in _programs, (nint)(expr.Value & _mask18));
        if (code.Key != ProgramKey(expr))
            return EvalRevUnplanned(expr, in node, revEnv, subId, revEpoch);
        if ((long)code.Operands > 0)
            return GatherRegisterApp(code.Head, code.Operands, revEnv, subId);
        // A plan that lacks a register returns the term to this
        // method. Read such a term by its parts, which ends in the
        // error for the missing variable instead of a loop.
        if (node.Loose <= (uint)revEnv.Length && code.Operands > RevPlanTag && (uint)code.Operands < unchecked((uint)RevPlanSeen1))
            return ExecTelePlan(in _telePlans[(uint)code.Operands], expr, revEnv, subId, revEpoch);
        return EvalRevUnplanned(expr, in node, revEnv, subId, revEpoch);
    }

    private uint EvalRevUnplanned(ExprId expr, in Node node, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        ApplicationCode code = Program(expr, in node);
        if ((long)code.Operands > 0)
            return GatherRegisterApp(code.Head, code.Operands, revEnv, subId);
        if (node.Loose <= (uint)revEnv.Length && (code.Operands == 0 || (code.Operands >= RevPlanSeen1 && code.Operands < RevPlanUncompilable))
            && TryCompileRevAppPlan(expr, code.Operands) is uint revPlanId && revPlanId != 0)
            return ExecTelePlan(in _telePlans[revPlanId], expr, revEnv, subId, revEpoch);
        if (_a.Kind(code.Head) == ExprKind.Const)
            return EvalNeutral(expr, in node, code.Head, in TermAt(code.Head), new RegisterArgs(revEnv, revEpoch), subId);
        ExprId fnExpr = new ExprId(node.A);
        if (_a.Kind(fnExpr) != ExprKind.App)
            return EvalRevApp1(fnExpr, new ExprId(node.B), revEnv, subId, revEpoch);
        // Two arguments need no buffer of expressions or values.
        return _a.Kind(_a.AppFn(fnExpr)) != ExprKind.App
            ? EvalRevApp2(expr, fnExpr, revEnv, subId, revEpoch)
            : EvalRevAppMulti(expr, fnExpr, revEnv, subId, revEpoch);
    }

#else
    private uint EvalRevCompound(ExprId expr, in Node node, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        if (node.Loose == 0)
            return Eval(expr, ValueStore.EmptyEnv, subId);
        switch (node.Tag)
        {
            case ExprKind.App:
            {
                uint rLen = (uint)revEnv.Length;
                int slot = unchecked((int)(((expr.Value * 0x9E3779B1u) ^ (rLen * 0x85EBCA77u)) & RevMemoMask));
                ref RevMemoSlot ms = ref _revMemo[slot];
                if (ms.Epoch == revEpoch && ms.Len == rLen)
                {
                    if (ms.ExprId == expr.Value) return ms.Val;
                    return Eval(expr, MaterializeRevEnv(revEnv, expr), subId);
                }
                ExprId fnExpr = new ExprId(node.A);
                uint res;
#if DIESIS_V2
                ApplicationCode code = Program(expr, in node);
                if ((long)code.Operands > 0)
                    res = RunApplication(code, ValueStore.EmptyEnv, subId, revEnv, reverse: true);
                else
#endif
                if (_a.Kind(fnExpr) != ExprKind.App)
                {
                    res = EvalRevApp1(fnExpr, new ExprId(node.B), revEnv, subId, revEpoch);
                }
                else
                {
                    res = EvalRevAppMulti(expr, fnExpr, revEnv, subId, revEpoch);
                }

                ms = ref _revMemo[slot];
                ms.Epoch = revEpoch;
                ms.ExprId = expr.Value;
                ms.Len = rLen;
                ms.Val = res;
                return res;
            }
#endif
#if DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevMissNonApp(ExprId expr, in Node node, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        switch (node.Tag)
        {
#endif

            case ExprKind.Proj:
            {
                uint rLen = (uint)revEnv.Length;
#if DIESIS_V5
                int slot = (int)(expr.Value & RevMemoMask);
#else
                int slot = unchecked((int)(((expr.Value * 0x9E3779B1u) ^ (rLen * 0x85EBCA77u)) & RevMemoMask));
#endif
                ref RevMemoSlot ms = ref _revMemo[slot];
#if !DIESIS_V5
                if (ms.Epoch == revEpoch && ms.Len == rLen)
                {
                    if (ms.ExprId == expr.Value) return ms.Val;
                    return Eval(expr, MaterializeRevEnv(revEnv, expr), subId);
                }
#endif

                uint target = EvalRev(new ExprId(node.C), revEnv, subId, revEpoch);
                uint res = base.MkProj(new NameId((int)node.A), node.B, target);
                ms = ref _revMemo[slot];
                ms.Epoch = revEpoch;
                ms.ExprId = expr.Value;
                ms.Len = rLen;
                ms.Val = res;
                return res;
            }

            case ExprKind.ForallE:
            {
                ExprId bodyExpr = new ExprId(node.B);
#if DIESIS_V5
                ref readonly Node bn = ref TermAt(bodyExpr);
                if (bn.Loose == 0)
                {
                    uint domVal = EvalRev(new ExprId(node.A), revEnv, subId, revEpoch);
                    uint codVal = Eval(bodyExpr, ValueStore.EmptyEnv, subId);
                    return base.MkForallConst(domVal, codVal);
                }
                if (bn.Tag == ExprKind.BVar && bn.A > 0)
                {
                    uint domVal = EvalRev(new ExprId(node.A), revEnv, subId, revEpoch);
                    CountStep();
                    if (bn.A > (uint)revEnv.Length) return LooseArgument(bn.A - 1);
                    return base.MkForallConst(domVal, revEnv[revEnv.Length - (int)bn.A]);
                }
                if (_a.UsesBVar0(bodyExpr))
                {
                    uint domVal = EvalRev(new ExprId(node.A), revEnv, subId, revEpoch);
                    uint bodyEnv = MaterializeRevEnvForBinderBody(revEnv, bodyExpr, in bn);
                    uint bodySub = (bn.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                    return base.MkForall(domVal, bodyExpr, bodyEnv, bodySub, (bn.Flags & NamesVariable) != 0);
                }
                if (revEnv.Length < 32)
                    return EvalRevForallConst(in node, bodyExpr, revEnv, subId, revEpoch);
#else
                if (_a.IsClosed(bodyExpr))
                {
                    uint domVal = EvalRev(new ExprId(node.A), revEnv, subId, revEpoch);
                    uint codVal = Eval(bodyExpr, ValueStore.EmptyEnv, subId);
                    return base.MkForallConst(domVal, codVal);
                }
#endif
                uint envId = MaterializeRevEnv(revEnv, expr);
                return Eval(expr, envId, subId);
            }

#if DIESIS_V5
            case ExprKind.Lam:
            {
                uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                return EvalRevLambda(expr, revEnv, effSub, (node.Flags & NamesVariable) != 0);
            }
#endif

            default:
            {
                uint envId = MaterializeRevEnv(revEnv, expr);
                return Eval(expr, envId, subId);
            }
        }
    }

#if DIESIS_V5
    // Asks for a function that was made before, see RevLambda.
    [MethodImpl(NativeCode.Inline)]
    private uint EvalRevLambda(ExprId expr, ReadOnlySpan<uint> revEnv, uint sub, bool namesVariable)
    {
        uint number = ShapeNumber(expr.Value);
        ulong support = TermAt(expr).Reads;
        // The top bit says that nothing is claimed about the term. A scratch
        // store numbers its values on its own.
        if ((number & ShapeNumbers.Named) != 0 || BitOperations.PopCount(support) > RevLambdaCaptures || namesVariable || _scratchDepth != 0
            || 64 - BitOperations.LeadingZeroCount(support) > revEnv.Length)
            return EvalRevLambdaSlow(expr, revEnv, sub, namesVariable);
        return KeptRevLambda(expr, number & ShapeNumbers.Name, support, revEnv, sub);
    }

    // The function with this name reads no more than four of the registers, and all of them are there.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint KeptRevLambda(ExprId expr, uint rep, ulong support, ReadOnlySpan<uint> revEnv, uint sub)
    {
        ulong first = 0, second = 0;
        if (support != 0)
        {
            ref uint last = ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), (nint)(uint)revEnv.Length - 1);
            first = Unsafe.Add(ref last, -Bits.Lowest(support));
            if ((support &= support - 1) != 0)
            {
                first |= (ulong)Unsafe.Add(ref last, -Bits.Lowest(support)) << 32;
                if ((support &= support - 1) != 0)
                {
                    second = Unsafe.Add(ref last, -Bits.Lowest(support));
                    if ((support &= support - 1) != 0)
                        second |= (ulong)Unsafe.Add(ref last, -Bits.Lowest(support)) << 32;
                }
            }
        }
        ulong function = ((ulong)rep << 32) | _generation;
        uint hash = (uint)ShapeHash(ShapeHash(rep ^ (sub << 16), first), second);
        nint place = (nint)(hash & _revLambdaMask);
        ref RevLambda slot = ref Table.AtField(in _revLambdas, place);
        if (slot.First == first && slot.Function == function && slot.Second == second && slot.Sub == sub)
            return slot.Lambda;
        uint lambda = EvalRevLambdaSlow(expr, revEnv, sub, namesVariable: false);
        slot = new RevLambda { Function = function, First = first, Second = second, Sub = sub, Lambda = lambda };
        return lambda;
    }

    // The value of a loaded function under its captured values, in the order
    // of its variables, and the substitution, which is empty when it reads no
    // parameter. Functions with one name in ShapeNumbers differ by a renaming
    // that keeps this order, so the same values make them the same function.
    // The name also tells how many values there are. An unused one is zero. A
    // generation ends with the store that numbered the values.
    private struct RevLambda
    {
        // The name of the shape above the generation, then the values in pairs.
        internal ulong Function, First, Second;
        internal uint Sub, Lambda;
    }

    // The value of a loaded application over registers, under the key of
    // RevLambda. It supplies a value and never a judgment.
    private struct RevApp
    {
        internal ulong Term, First, Second;
        internal uint Sub, Value;
    }

    // An entry gets its key before its value. Until then the value is a mark
    // above every value id, which no request takes for an answer. Each request
    // has a mark of its own, so the value goes only into the entry of its key.
    private uint _revAppMark;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint NextPending() => ++_revAppMark | (1u << 31);

    // Another term can take a place in these tables, and then a part that a term shares is
    // evaluated once more. After this many entries a declaration makes no more of them. Its
    // terms are then remembered for the call, where nothing is lost, so the work for the
    // parts of a term never multiplies without end.
    private const uint RevAppsOfDeclaration = 1 << 24;
    private uint _lastRevAppMark = RevAppsOfDeclaration;

    private const int RevAppCaptures = 4;
    private readonly RevApp[] _revApps;

    [InlineArray(Captures)]
    private struct WideRevAppValues
    {
        internal const int Captures = 12;
        private uint _first;
    }

    // The same for more captured values. An unused one is zero.
    private struct WideRevApp
    {
        internal const int Captures = WideRevAppValues.Captures;
        internal WideRevAppValues Values;
        internal ulong Term;
        internal uint Sub, Value;
    }

    private readonly WideRevApp[] _wideRevApps;

    // The value of the entry with this key, or its new mark.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ref uint WideRevAppPlace(ulong term, ulong support, ref uint top, uint sub)
    {
        WideRevApp key = default;
        key.Term = term;
        key.Sub = sub;
        ref uint at = ref Unsafe.As<WideRevAppValues, uint>(ref key.Values);
        do
        {
            at = Unsafe.Add(ref top, -Bits.Lowest(support));
            at = ref Unsafe.Add(ref at, 1);
        } while ((support &= support - 1) != 0);
        ref ulong words = ref Unsafe.As<WideRevApp, ulong>(ref key);
        ulong hash = ShapeHash(ShapeHash(ShapeHash(ShapeHash(0, words), Unsafe.Add(ref words, 1)), Unsafe.Add(ref words, 2)), Unsafe.Add(ref words, 3));
        hash = ShapeHash(ShapeHash(ShapeHash(ShapeHash(hash, Unsafe.Add(ref words, 4)), Unsafe.Add(ref words, 5)), Unsafe.Add(ref words, 6)), Unsafe.Add(ref words, 7));
        ref WideRevApp slot = ref Unsafe.Add(ref Table.First(in _wideRevApps), (nint)((uint)hash & _mask15));
        ref uint a = ref Unsafe.As<WideRevApp, uint>(ref slot);
        ref uint b = ref Unsafe.As<WideRevApp, uint>(ref key);
        // Everything but the value, which is the last word.
        uint same = Vector256.ExtractMostSignificantBits(Vector256.Equals(Vector256.LoadUnsafe(ref a), Vector256.LoadUnsafe(ref b)))
            & (Vector256.ExtractMostSignificantBits(Vector256.Equals(Vector256.LoadUnsafe(ref a, 8), Vector256.LoadUnsafe(ref b, 8))) | 0x80);
        if (same == 0xFF && (int)slot.Value >= 0) return ref slot.Value;
        key.Value = NextPending();
        slot = key;
        return ref slot.Value;
    }

    private const int RevLambdaCaptures = 4;
    private readonly RevLambda[] _revLambdas;

    // The function of a loaded term over the registers. A copy of another
    // term reads them into the frame of its representative, which has the
    // layout that Representative gives it. Any other term, and one whose
    // registers do not reach, takes the frame of its own.
    // Not marked against inlining, which would make each of the last calls keep this frame.
    private uint EvalRevLambdaSlow(ExprId expr, ReadOnlySpan<uint> revEnv, uint sub, bool namesVariable)
    {
        if (!TryNumbered(expr.Value, out uint rep, out ulong support) || !ReferenceEquals(base.Shapes, this))
            return EvalPlainLambda(expr, revEnv, sub, namesVariable);
        if (rep != expr.Value && support != 0)
            return EvalCopiedLambda(expr, revEnv, sub, namesVariable);
        return rep == expr.Value
            ? EvalOwnLambda(expr, revEnv, sub, namesVariable)
            : EvalPlainLambda(expr, revEnv, sub, namesVariable);
    }

    // The term is its own representative, so the store need not ask whether it is a copy.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalOwnLambda(ExprId expr, ReadOnlySpan<uint> revEnv, uint sub, bool namesVariable)
    {
        uint env = ValueStore.EmptyEnv;
        ref readonly Node node = ref TermAt(expr);
        uint loose = node.Loose;
        if (loose != 0 && revEnv.Length != 0)
        {
            if (loose > (uint)revEnv.Length) ThrowLooseBound(revEnv.Length);
            if (loose <= 31)
            {
                // Then every variable that it reads has a bit in the lower half.
                uint support = (uint)node.Reads;
                ReadOnlySpan<uint> read = MemoryMarshal.CreateReadOnlySpan(
                    ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), (nint)(uint)revEnv.Length - (nint)loose), (int)loose);
                env = DenseSupport(loose, support) ? base.TryRegisterFrame(read, support) : base.TryRegisterSparseFrame(read, support);
            }
            if (env == ValueStore.EmptyEnv) env = MaterializeOwnFrame(expr, revEnv);
        }
        return base.MkLam(expr, env, sub, namesVariable, canonical: true);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint MaterializeOwnFrame(ExprId expr, ReadOnlySpan<uint> revEnv)
    {
        ref readonly Node node = ref TermAt(expr);
        uint loose = node.Loose;
        uint support = node.Support;
        return MaterializeRevEnvSlow(revEnv, expr, loose, support, (support & ExprArena.SupportWideBit) != 0 || loose > 31);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalPlainLambda(ExprId expr, ReadOnlySpan<uint> revEnv, uint sub, bool namesVariable)
        => base.MkLam(expr, MaterializeRevEnv(revEnv, expr), sub, namesVariable);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalCopiedLambda(ExprId expr, ReadOnlySpan<uint> revEnv, uint sub, bool namesVariable)
    {
        if (TryNumbered(expr.Value, out uint rep, out ulong support)
            && 64 - BitOperations.LeadingZeroCount(support) <= revEnv.Length)
        {
            ExprId source = new ExprId(rep);
            ref readonly Node node = ref TermNodes.At(_shapeLoaded, rep);
            ulong mask = node.Loose > 64 ? 0UL : ExactSupport(source, in node);
            if (mask != 0)
            {
                uint frame = FrameOfCopy(mask, (int)node.Loose, support, revEnv);
                return base.MkLam(source, frame, sub, namesVariable);
            }
        }
        return EvalPlainLambda(expr, revEnv, sub, namesVariable);
    }

    // Variable k of the representative takes the value that the copy reads
    // through its own k-th variable. Both sets have the same size.
    [MethodImpl(NativeCode.Inline)]
    private uint FrameOfCopy(ulong mask, int length, ulong support, ReadOnlySpan<uint> revEnv)
    {
        Span<uint> frame = _leafScratch.AsSpan(0, 64);
        int last = revEnv.Length - 1;
        if (length <= 8 || BitOperations.PopCount(mask) * 2 >= length)
        {
            // The value of an unread position, DummyVal, is zero.
            frame[..length].Clear();
            for (; mask != 0; mask &= mask - 1, support &= support - 1)
                frame[BitOperations.TrailingZeroCount(mask)] = revEnv[last - BitOperations.TrailingZeroCount(support)];
            return base.EnvFrame(frame[..length]);
        }
        int next = 0;
        for (; mask != 0; mask &= mask - 1, support &= support - 1)
        {
            frame[next++] = (uint)BitOperations.TrailingZeroCount(mask);
            frame[next++] = revEnv[last - BitOperations.TrailingZeroCount(support)];
        }
        return base.EnvFrameSparse(frame[..next]);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevForallConst(in Node node, ExprId bodyExpr, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        uint domVal = EvalRev(new ExprId(node.A), revEnv, subId, revEpoch);
        Span<uint> ext = stackalloc uint[revEnv.Length + 1];
        revEnv.CopyWords(ext);
        ext[revEnv.Length] = ValueStore.DummyVal;
        uint codVal = EvalRev(bodyExpr, ext, subId, revEpoch);
        return base.MkForallConst(domVal, codVal);
    }
#endif

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevApp1(ExprId fnExpr, ExprId arg0Expr, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        uint headVal = EvalRev(fnExpr, revEnv, subId, revEpoch);
        if (base.ValueAt(headVal).Kind == ValKind.Lam)
        {
            Burn();
            ref readonly ValNode lam = ref base.ValueAt(headVal);
            ExprId bodyExpr = _a.BindingBody(new ExprId(lam.A));
            uint lamEnv = lam.B;
            uint lamSub = lam.C;
            uint arg0Val = _a.UsesBVar0(bodyExpr)
                ? EvalRev(arg0Expr, revEnv, subId, revEpoch)
                : ValueStore.DummyVal;
#if DIESIS_V5
            return EvalSingleBind(bodyExpr, lamEnv, lamSub, arg0Val);
#else
            return Eval(bodyExpr, base.EnvPush(lamEnv, arg0Val), lamSub);
#endif
        }
        uint val = EvalRev(arg0Expr, revEnv, subId, revEpoch);
        return base.MkApp1(headVal, val);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevAppMulti(ExprId expr, ExprId fnExpr, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        Unsafe.SkipInit(out Inline32<ExprId> revBufFrame);
        Span<ExprId> revBuf = revBufFrame;
        revBuf[31] = _a.AppArg(expr);
        ref readonly Node fnNode = ref TermAt(fnExpr);
        revBuf[30] = new ExprId(fnNode.B);
        int start = 30;
        ExprId cur = new ExprId(fnNode.A);
        while (true)
        {
            ref readonly Node cn = ref TermAt(cur);
            if (cn.Tag != ExprKind.App) break;
            if (start == 0)
            {
                int count = 33;
                ExprId walk = new ExprId(cn.A);
                while (_a.Kind(walk) == ExprKind.App)
                {
                    count++;
                    walk = _a.AppFn(walk);
                }
                return EvalRevAppLarge(expr, walk, count, revEnv, subId, revEpoch);
            }
            revBuf[--start] = new ExprId(cn.B);
            cur = new ExprId(cn.A);
        }

        ReadOnlySpan<ExprId> argExprs = revBuf[start..];
        int argCount = argExprs.Length;
#if DIESIS_V5
        // Read position pos+i before writing i. Even after a beta
        // reduction the unread suffix remains in front of the writes.
        Span<uint> argVals = System.Runtime.InteropServices.MemoryMarshal.Cast<ExprId, uint>(revBuf[start..]);
#else
        Span<uint> argVals = stackalloc uint[argCount];
#endif

        uint headVal = EvalRev(cur, revEnv, subId, revEpoch);
        int pos = 0;
        while (pos < argCount && base.ValueAt(headVal).Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref base.ValueAt(headVal);
            ExprId lamExpr = new ExprId(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
            while (pos < argCount)
            {
                ref readonly Node ln = ref TermAt(lamExpr);
                if (ln.Tag != ExprKind.Lam) break;
                Burn();
                ExprId bodyExpr = new ExprId(ln.B);
                uint argVal = _a.UsesBVar0(bodyExpr)
                    ? EvalRev(argExprs[pos], revEnv, subId, revEpoch)
                    : ValueStore.DummyVal;
                pos++;
                curEnv = base.EnvPush(curEnv, argVal);
                lamExpr = bodyExpr;
            }
            headVal = Eval(lamExpr, curEnv, lamSub);
        }

        if (pos == argCount) return headVal;
        int rem = argCount - pos;
        if (rem == 1)
            return base.MkApp1(headVal, EvalRev(argExprs[pos], revEnv, subId, revEpoch));
        if (rem == 2)
            return base.MkApp2(headVal,
                EvalRev(argExprs[pos], revEnv, subId, revEpoch),
                EvalRev(argExprs[pos + 1], revEnv, subId, revEpoch));
        for (int i = 0; i < rem; i++)
            argVals[i] = EvalRev(argExprs[pos + i], revEnv, subId, revEpoch);
        return base.MkApp(headVal, argVals[..rem]);
    }

#if DIESIS_V5
    // The head is not a constant and the application has exactly two
    // arguments. Same order of evaluation, charges and beta steps as
    // EvalRevAppMulti, with the argument expressions held in locals.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevApp2(ExprId expr, ExprId fnExpr, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        ref readonly Node fnNode = ref TermAt(fnExpr);
        ExprId arg0 = new ExprId(fnNode.B);
        ExprId arg1 = _a.AppArg(expr);
        uint headVal = EvalRev(new ExprId(fnNode.A), revEnv, subId, revEpoch);
        int pos = 0;
        while (base.ValueAt(headVal).Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref base.ValueAt(headVal);
            ExprId lamExpr = new ExprId(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
            while (pos < 2)
            {
                ref readonly Node ln = ref TermAt(lamExpr);
                if (ln.Tag != ExprKind.Lam) break;
                Burn();
                ExprId bodyExpr = new ExprId(ln.B);
                uint argVal = _a.UsesBVar0(bodyExpr)
                    ? EvalRev(pos == 0 ? arg0 : arg1, revEnv, subId, revEpoch)
                    : ValueStore.DummyVal;
                pos++;
                curEnv = base.EnvPush(curEnv, argVal);
                lamExpr = bodyExpr;
            }
            headVal = Eval(lamExpr, curEnv, lamSub);
            if (pos == 2) return headVal;
        }

        if (pos == 1)
            return base.MkApp1(headVal, EvalRev(arg1, revEnv, subId, revEpoch));
        return base.MkApp2(headVal,
            EvalRev(arg0, revEnv, subId, revEpoch),
            EvalRev(arg1, revEnv, subId, revEpoch));
    }

#endif
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRevAppLarge(ExprId expr, ExprId cur, int count, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        ExprId[] rentedExprs = ArrayPool<ExprId>.Shared.Rent(count);
        uint[] rentedVals = ArrayPool<uint>.Shared.Rent(count);
        try
        {
            Span<ExprId> argExprs = rentedExprs.AsSpan(0, count);
            Span<uint> argVals = rentedVals.AsSpan(0, count);
            ExprId walk = expr;
            for (int i = count - 1; i >= 0; i--)
            {
                ref readonly Node wn = ref TermAt(walk);
                argExprs[i] = new ExprId(wn.B);
                walk = new ExprId(wn.A);
            }

            uint headVal = EvalRev(cur, revEnv, subId, revEpoch);
            int pos = 0;
            while (pos < count && base.ValueAt(headVal).Kind == ValKind.Lam)
            {
                ref readonly ValNode lam = ref base.ValueAt(headVal);
                ExprId lamExpr = new ExprId(lam.A);
                uint curEnv = lam.B;
                uint lamSub = lam.C;
                while (pos < count)
                {
                    ref readonly Node ln = ref TermAt(lamExpr);
                    if (ln.Tag != ExprKind.Lam) break;
                    Burn();
                    ExprId bodyExpr = new ExprId(ln.B);
                    uint argVal = _a.UsesBVar0(bodyExpr)
                        ? EvalRev(argExprs[pos], revEnv, subId, revEpoch)
                        : ValueStore.DummyVal;
                    pos++;
                    curEnv = base.EnvPush(curEnv, argVal);
                    lamExpr = bodyExpr;
                }
                headVal = Eval(lamExpr, curEnv, lamSub);
            }

            if (pos == count) return headVal;
            int rem = count - pos;
            for (int i = 0; i < rem; i++)
                argVals[i] = EvalRev(argExprs[pos + i], revEnv, subId, revEpoch);
            return base.MkApp(headVal, argVals[..rem]);
        }
        finally
        {
            ArrayPool<ExprId>.Shared.Return(rentedExprs);
            ArrayPool<uint>.Shared.Return(rentedVals);
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint Eval(ExprId expr, uint envId, uint subId)
    {
        CountStep();
        ref readonly Node node = ref TermAt(expr);
#if DIESIS_V5
        return node.Tag == ExprKind.BVar ? base.EnvLookup(envId, node.A) : EvalOther(expr, in node, envId, subId);
    }

    // The same for a term that is no variable and that the caller has read. The step is counted.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalOther(ExprId expr, in Node node, uint envId, uint subId)
    {
        if (node.Tag == ExprKind.App) return EvalApp(expr, in node, envId, subId);
#else
        if (node.Tag == ExprKind.App) return EvalCompound(expr, in node, envId, subId);
        if (node.Tag == ExprKind.BVar) return base.EnvLookup(envId, node.A);
#endif
        if (node.Tag == ExprKind.Const) return EvalConst(expr, in node, subId);
        if (node.Tag is ExprKind.Proj or ExprKind.ForallE or ExprKind.LetE)
            return EvalCompound(expr, in node, envId, subId);
#if DIESIS_V5
        if (node.Tag == ExprKind.Lam) return EvalLambda(expr, in node, envId, subId);
#endif
        return EvalLeaf(expr, in node, envId, subId);
    }

#if DIESIS_V5
    // For a method that evaluates in many places and seldom runs. With a copy of the evaluation in each,
    // its frame would be large, and all of it is cleared on every entry.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalApart(ExprId expr, uint envId, uint subId) => Eval(expr, envId, subId);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InstForallApart(uint forallValId, uint argValId) => InstForall(forallValId, argValId);

    // Nearly every literal is a small number that has its value already. It is read
    // where it lies: the literal is a 40-byte struct with a reference, and copied
    // here it gave every evaluation a zeroed frame slot and a vector-register epilog.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalLiteral(ExprId expr)
    {
        ref readonly LiteralValue lit = ref _a.LiteralInPlace(expr);
        uint known = lit.Kind == LiteralKind.Nat && !lit.IsBig ? base.KnownSmallNat(lit.Small) : 0;
        return known != 0 ? known : MakeLiteral(expr);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint MakeLiteral(ExprId expr) => base.MkLiteral(_a.Literal(expr));

#endif
#if DIESIS_V5
    // A function whose term is a copy of another one is made from that
    // representative, over a frame of its own layout. Read the values for it
    // from the full environment. A frame trimmed for the copy would hold the
    // same values and serve nothing else. Zero means that the term stands for
    // itself, that it is not numbered or that a variable has no value. Then
    // the ordinary path makes the function or reports the variable.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint EvalCopiedLambda(ExprId expr, in Node node, uint envId, uint sub)
    {
        ValueChecker? shapes = base.Shapes;
        if (shapes is null || node.Loose == 0 || envId == ValueStore.EmptyEnv || !shapes.MayBeCopy(expr)) return 0;
        ulong packed = shapes.Representative(this, expr, envId);
        return packed == 0 ? 0 : base.MkLam(new ExprId((uint)(packed >> 32)), (uint)packed, sub, (node.Flags & NamesVariable) != 0);
    }

#endif
#if DIESIS_V5
    // Agreement on every free variable gives the same trimmed frame. Compare
    // the two source environments before building that frame again. This
    // supplies only a value, never a type.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalLambda(ExprId expr, in Node node, uint envId, uint subId)
    {
        uint sub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if ((node.Reads >> 11) == 0)
        {
            uint mask = (uint)node.Reads;
            uint prior = base.RecentLambda(expr, sub, envId, mask);
            if (prior != 0) return prior;
            uint copy = EvalCopiedLambda(expr, in node, envId, sub);
            if (copy != 0) return base.RememberLambda(expr, sub, envId, copy);
            uint frame = mask == 0 || envId == ValueStore.EmptyEnv ? ValueStore.EmptyEnv
                : TrimEnvByMask(envId, (int)node.Loose, mask);
            uint val = base.MkLam(expr, frame, sub, (node.Flags & NamesVariable) != 0);
            return base.RememberLambda(expr, sub, envId, val);
        }
        // Agreement of a wide support costs as much as the frame. The same environment needs none.
        uint known = base.RecentLambda(expr, sub, envId);
        if (known != 0) return known;
        uint made = EvalCopiedLambda(expr, in node, envId, sub);
        if (made == 0) made = base.MkLam(expr, TrimEnv(envId, expr), sub, (node.Flags & NamesVariable) != 0);
        return base.RememberLambda(expr, sub, envId, made);
    }

#endif
    private uint EvalLeaf(ExprId expr, in Node node, uint envId, uint subId)
    {
        switch (node.Tag)
        {
            case ExprKind.BVar:
                return base.EnvLookup(envId, node.A);

            case ExprKind.Sort:
                return MkSort(EvalLevel(new LevelId((int)node.A), subId));

            case ExprKind.Const:
            {
                return EvalConst(expr, in node, subId);
            }

            case ExprKind.Lit:
#if DIESIS_V5
                return EvalLiteral(expr);
#else
                return base.MkLiteral(_a.Literal(expr));
#endif

            case ExprKind.FVar:
                return EvalExternalFVar(node.A);

            case ExprKind.MVar:
                return base.MkMVar(node.A);

            case ExprKind.Lam:
            {
#if DIESIS_V5
                return EvalLambda(expr, in node, envId, subId);
#else
                uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                uint trimmed = TrimEnv(envId, expr);
                return base.MkLam(expr, trimmed, effSub, (node.Flags & NamesVariable) != 0);
#endif
            }

            default:
#if DIESIS_V5
                ThrowCannotEvaluate(node.Tag);
                return default;
#else
                throw new TypeCheckException($"Cannot evaluate expression kind {node.Tag}.");
#endif
        }
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalNeutralClosed(ExprId expr, in Node node, ExprId head, in Node headNode, uint sub)
        => EvalNeutral(expr, in node, head, in headNode, new FrameArgs(ValueStore.EmptyEnv), sub);

    // This method holds only the reads of the exact tables and makes no call
    // except in tail position, so it needs no frame. Everything else happens
    // in the methods it hands over to.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalApp(ExprId expr, in Node node, uint envId, uint subId)
    {
        if (node.Loose == 0) return EvalAppClosed(expr, in node, subId);
        if (subId != ValueStore.EmptySub && (node.Flags & ExprTraits.HasLevelParam) != 0)
            return EvalAppUnderLevels(expr, in node, envId, subId);
        ref ValueStore.ExactClosure slots = ref base.ExactClosureSlots;
        nint place = base.ExactClosurePlace(expr, envId);
        if (Table.AfterDoubled(ref slots, place).Expr != expr.Value || Table.AfterDoubled(ref slots, place).StampedEnv != base.Stamped(envId))
            return EvalAppOpen(expr, in node, envId, ValueStore.EmptySub, 0);
        int closure = Table.AfterDoubled(ref slots, place).Closure;
        uint forced = Closures.At(ref Table.First(in base.ClosureUnits), (nint)(uint)closure).Value;
        return forced != 0 ? forced : EvalAppOpen(expr, in node, envId, ValueStore.EmptySub, closure);
    }

    // Apart, because this lookup needs more registers than are free without a frame.
    // Not marked against inlining: the last call of a method so marked is never a jump.
    private uint EvalAppUnderLevels(ExprId expr, in Node node, uint envId, uint subId)
    {
        int place = SubstitutedAppPlace(expr.Value, envId, subId);
        ref readonly SubstitutedApp known = ref SubstitutedAppAt(place);
        if (known.Generation == _mainGeneration)
        {
            if (known.Expr == expr.Value && known.Env == envId && known.Sub == subId) return known.Value;
            if (known.Order == _lastOrder) return EvalAppOpen(expr, in node, envId, subId, 0);
        }
        return EvalAppOpen(expr, in node, envId, subId, _scratchDepth == 0 ? ~place : 0);
    }

    // The caller may hold the closure of the application already.
    private uint EvalApp(ExprId expr, in Node node, uint envId, uint subId, int closure)
    {
        if (closure == 0 || node.Loose == 0) return EvalApp(expr, in node, envId, subId);
        uint forced = Closures.At(ref Table.First(in base.ClosureUnits), closure).Value;
        if (forced != 0) return forced;
        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        return EvalAppOpen(expr, in node, envId, effSub, closure);
    }

    // Most have a value, and most of those at the first place looked at. That needs no frame.
    // Not marked NoInlining, which would forbid to go on by a jump.
    private uint EvalAppClosed(ExprId expr, in Node node, uint subId)
    {
        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        ref readonly ValueStore.Key2ValSlot first = ref base.EvalClosedFirst(expr, effSub);
        return first.KeyA == expr.Value && first.StampedKey == base.Stamped(effSub)
            ? first.Val
            : EvalNewAppClosed(expr, in node, effSub);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalNewAppClosed(ExprId expr, in Node node, uint effSub)
    {
        uint known = base.KnownClosed(expr, effSub);
        if (known != 0) return known;
        EnsureStack();
        ExprId cHead = new ExprId(node.C);
        ref readonly Node cHn = ref TermAt(cHead);
        uint res = cHn.Tag == ExprKind.Const
            ? EvalNeutralClosed(expr, in node, cHead, in cHn, effSub)
            : EvalOtherHead(expr, in node, ValueStore.EmptyEnv, effSub);
        base.PutEvalClosed(expr, effSub, res);
        return res;
    }

    // An open application that no exact entry answered. The substitution is
    // empty unless the term reads it. A positive closure is the node of the
    // term, which has no value yet. Zero asks for that node first. A negative
    // one is the complement of the term's free place among the substituted
    // applications, and then no node is made.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalAppOpen(ExprId expr, in Node node, uint envId, uint effSub, int closure)
    {
        if (closure == 0)
        {
            // Half of the nodes have a value. Only the others are kept over the calls below.
            int made;
            if (effSub == ValueStore.EmptySub)
            {
                made = DemandOpenApplication(expr, in node, envId);
                base.RememberExactClosure(expr, envId, made);
            }
            else made = DemandEnvironment(expr, in node, envId, effSub, create: true);
            uint forced = Closures.At(ref Table.First(in base.ClosureUnits), (nint)(uint)made).Value;
            if (forced != 0) return forced;
            closure = made;
        }

        EnsureStack(ref effSub);
        ref EnvPlan plans = ref Table.Before(in _envPlans);
        nint place = (nint)(expr.Value & _mask18);
        uint result;
        if (Table.After(ref plans, place).Expr == expr.Value)
        {
            if (Table.After(ref plans, place).State > 0)
            {
                result = TryRunEnvPlan(Table.After(ref plans, place).State, envId, effSub);
                if (result != ValueStore.DummyVal)
                {
                    if (closure < 0) KeepSubstitutedApp(~closure, expr, in node, envId, effSub, result);
                    else base.ForceClosure(closure, result);
                    return result;
                }
            }
            else if (Table.After(ref plans, place).State != EnvPlanRefused && ++Table.After(ref plans, place).State == 0)
            {
                result = RunNewEnvPlan(expr, in node, envId, effSub, closure);
                if (result != ValueStore.DummyVal) return result;
            }
        }
        else if (Table.After(ref plans, place).State <= 0) Table.After(ref plans, place) = new EnvPlan { Expr = expr.Value, State = -EnvPlanMisses };

        ExprId head = new ExprId(node.C);
        TermUnit[] loaded = LoadedTerms;
        if (expr.Value < (uint)loaded.Length)
        {
            ref readonly Node hn = ref TermNodes.At(ref MemoryMarshal.GetArrayDataReference(loaded), (nint)head.Value);
            result = hn.Tag == ExprKind.Const
                ? EvalNeutralFrom<FrameArgs, LoadedSyntax>(expr, in node, head, in hn, new FrameArgs(envId), effSub)
                : EvalOtherHead(expr, in node, envId, effSub);
        }
        else
        {
            ref readonly Node hn = ref TermAt(head);
            result = hn.Tag == ExprKind.Const
                ? EvalNeutralAny(expr, in node, head, in hn, new FrameArgs(envId), effSub)
                : EvalOtherHead(expr, in node, envId, effSub);
        }
        if (closure < 0) KeepSubstitutedApp(~closure, expr, in node, envId, effSub, result);
        else base.ForceClosure(closure, result);
        return result;
    }

    // The value of an application that reads universe parameters. Few of
    // them are asked for twice, so a fixed table keeps them under an exact key
    // and spares most a closure. An entry of the running declaration is never
    // replaced. What finds its place taken by one becomes a closure instead,
    // so a declaration evaluates no application twice, however its terms are
    // shared. Value, environment and substitution ids last for a generation
    // of the main store, and a scratch store does not come here.
    // Within a generation each declaration sees another last accepted order.
    // Direct requests all see the same one, which only keeps entries longer.
    private struct SubstitutedApp
    {
        internal uint Expr, Env, Sub, Value, Generation;
        internal int Order;
    }

    private readonly SubstitutedApp[] _substitutedApps;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int SubstitutedAppPlace(uint expr, uint env, uint sub)
        => (int)(BitOperations.Crc32C(BitOperations.Crc32C(unchecked(expr * 0x9E3779B1u), env), sub) & _mask17);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref SubstitutedApp SubstitutedAppAt(int place)
        => ref Unsafe.Add(ref Table.First(in _substitutedApps), (nint)(uint)place);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void KeepSubstitutedApp(int place, ExprId expr, in Node node, uint env, uint sub, uint value)
    {
        ref SubstitutedApp slot = ref SubstitutedAppAt(place);
        uint generation = _generation;
        int order = _lastOrder;
        // Its own arguments may have taken the place since the lookup.
        if (slot.Order == order && slot.Generation == generation)
        {
            KeepAsClosure(expr, in node, env, sub, value);
            return;
        }
        slot.Expr = expr.Value;
        slot.Env = env;
        slot.Sub = sub;
        slot.Value = value;
        slot.Generation = generation;
        slot.Order = order;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void KeepAsClosure(ExprId expr, in Node node, uint env, uint sub, uint value)
        => base.ForceClosure(DemandNode(expr, in node, env, sub, create: true), value);

    // Lets are rare here. Ordinary non-nested let chains run directly without
    // touching closure tables; nested or long let chains switch to memoization so
    // shared let DAGs stay linear.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalLets(ExprId expr, in Node start, uint envId, uint subId)
    {
        if (_letDepth >= 2)
            return EvalLetsMemo(expr, in start, envId, subId);

        EnsureStack();
        _letDepth++;
        try
        {
            ref readonly Node node = ref start;
            int chain = 0;
            do
            {
                ExprId body = new ExprId(node.C);
                uint val = _a.UsesBVar0(body) ? Eval(new ExprId(node.B), envId, subId) : ValueStore.DummyVal;
                envId = base.EnvPush(envId, val);
                expr = body;
                node = ref TermAt(expr);
                if (node.Tag != ExprKind.LetE) break;
                if (++chain >= 4) return EvalLetsMemo(expr, in node, envId, subId);
            } while (true);
            if (node.Tag == ExprKind.App) return EvalApp(expr, in node, envId, subId);
            if (node.Tag is ExprKind.ForallE or ExprKind.Proj) return EvalCompound(expr, in node, envId, subId);
            return EvalLeaf(expr, in node, envId, subId);
        }
        finally
        {
            _letDepth--;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalLetsMemo(ExprId expr, in Node start, uint envId, uint subId)
    {
        EnsureStack();
        ExprId startExpr = expr;
        bool closed = start.Loose == 0;
        uint effSub = (start.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        int closure = 0;
        if (closed)
        {
            uint known = base.KnownClosed(startExpr, effSub);
            if (known != 0) return known;
            envId = ValueStore.EmptyEnv;
        }
        else
        {
            closure = DemandNode(startExpr, in start, envId, effSub, create: true);
            uint forced = base.ClosureAt(closure).Value;
            if (forced != 0) return forced;
        }

        ref readonly Node node = ref TermAt(startExpr);
        uint result;
        while (true)
        {
            ExprId valExpr = new ExprId(node.B);
            ExprId body = new ExprId(node.C);
            uint val = _a.UsesBVar0(body) ? Eval(valExpr, envId, effSub) : ValueStore.DummyVal;
            envId = base.EnvPush(envId, val);
            expr = body;
            node = ref TermAt(expr);
            if (node.Tag != ExprKind.LetE) break;
            if (node.Loose == 0)
            {
                uint innerSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? effSub : ValueStore.EmptySub;
                uint known = base.KnownClosed(expr, innerSub);
                if (known != 0)
                {
                    result = known;
                    goto Store;
                }
            }
        }

        if (node.Tag == ExprKind.App) result = EvalApp(expr, in node, envId, effSub);
        else if (node.Tag is ExprKind.ForallE or ExprKind.Proj) result = EvalCompound(expr, in node, envId, effSub);
        else result = EvalLeaf(expr, in node, envId, effSub);

    Store:
        if (closed) base.PutEvalClosed(startExpr, effSub, result);
        else base.ForceClosure(closure, result);
        return result;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalCompound(ExprId expr, in Node node, uint envId, uint subId)
    {
        if (node.Tag == ExprKind.LetE) return EvalLets(expr, in node, envId, subId);

        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if (node.Loose == 0) return EvalClosedCompound(expr, in node, effSub);
        int closure = DemandNode(expr, in node, envId, effSub, create: true);
        uint forced = base.ClosureAt(closure).Value;
        if (forced != 0) return forced;

        EnsureStack();
        uint result;
        if (node.Tag == ExprKind.Proj)
        {
            uint target = Eval(new ExprId(node.C), envId, effSub);
            result = base.MkProj(new NameId((int)node.A), node.B, target);
        }
        else result = EvalForall(in node, envId, effSub);
        base.ForceClosure(closure, result);
        return result;
    }

    // The same for a term without variables, which has a table of its own.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalClosedCompound(ExprId expr, in Node node, uint effSub)
    {
        uint known = base.KnownClosed(expr, effSub);
        if (known != 0) return known;
        EnsureStack();
        uint result;
        if (node.Tag == ExprKind.Proj)
        {
            uint target = Eval(new ExprId(node.C), ValueStore.EmptyEnv, effSub);
            result = base.MkProj(new NameId((int)node.A), node.B, target);
        }
        else result = EvalForall(in node, ValueStore.EmptyEnv, effSub);
        base.PutEvalClosed(expr, effSub, result);
        return result;
    }
#else
#if DIESIS_GRAPH
    private uint EvalLets(ExprId expr, in Node start, uint envId, uint subId, int closure)
    {
        if (_letDepth >= 2 || closure != 0)
            return EvalLetsMemo(expr, in start, envId, subId, closure);

        _letDepth++;
        try
        {
            int chain = 0;
            uint effSub = (start.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            ref readonly Node node = ref start;
            while (true)
            {
                ExprId valExpr = new ExprId(node.B);
                ExprId body = new ExprId(node.C);
                uint val = ValueStore.DummyVal;
                if (_a.UsesBVar0(body))
                {
                    _evalDepth++;
                    try { val = Eval(valExpr, envId, effSub); }
                    finally { _evalDepth--; }
                }
                envId = base.EnvPush(envId, val);
                expr = body;
                node = ref TermAt(expr);
                if (node.Tag != ExprKind.LetE) break;
                if (++chain >= 4)
                    return EvalLetsMemo(expr, in node, envId, effSub, 0);
            }

            if (node.Tag is ExprKind.App or ExprKind.ForallE or ExprKind.Proj)
            {
                _evalDepth++;
                try { return EvalCompound(expr, in node, envId, effSub); }
                finally { _evalDepth--; }
            }
            return EvalLeaf(expr, in node, envId, effSub);
        }
        finally
        {
            _letDepth--;
        }
    }

    private uint EvalLetsMemo(ExprId expr, in Node start, uint envId, uint subId, int closure)
#else
    private uint EvalLets(ExprId expr, in Node start, uint envId, uint subId)
    {
        if (_letDepth >= 2)
            return EvalLetsMemo(expr, in start, envId, subId);

        _letDepth++;
        try
        {
            int chain = 0;
            uint effSub = (start.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            ref readonly Node node = ref start;
            while (true)
            {
                ExprId valExpr = new ExprId(node.B);
                ExprId body = new ExprId(node.C);
                uint val = ValueStore.DummyVal;
                if (_a.UsesBVar0(body))
                {
                    _evalDepth++;
                    try { val = Eval(valExpr, envId, effSub); }
                    finally { _evalDepth--; }
                }
                envId = base.EnvPush(envId, val);
                expr = body;
                node = ref TermAt(expr);
                if (node.Tag != ExprKind.LetE) break;
                if (++chain >= 4)
                    return EvalLetsMemo(expr, in node, envId, effSub);
            }

            if (node.Tag is ExprKind.App or ExprKind.ForallE or ExprKind.Proj)
            {
                _evalDepth++;
                try { return EvalCompound(expr, in node, envId, effSub); }
                finally { _evalDepth--; }
            }
            return EvalLeaf(expr, in node, envId, effSub);
        }
        finally
        {
            _letDepth--;
        }
    }

    private uint EvalLetsMemo(ExprId expr, in Node start, uint envId, uint subId)
#endif
    {
        ExprId startExpr = expr;
        uint startEnvId = envId;
        bool closed = start.Loose == 0;
        uint effSub = (start.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if (closed)
        {
            uint known = base.KnownClosed(startExpr, effSub);
            if (known != 0) return known;
            envId = ValueStore.EmptyEnv;
        }
#if DIESIS_GRAPH
        else if (closure == 0)
        {
            closure = OpenClosure(startExpr, envId, effSub, create: true);
            uint forced = base.ClosureAt(closure).Value;
            if (forced != 0) return forced;
        }
#else
        else if (TryEvalOpen(startExpr, envId, effSub, out uint cachedOpen))
        {
            return cachedOpen;
        }
#endif
        ref readonly Node node = ref TermAt(startExpr);
        uint result;
        while (true)
        {
            ExprId valExpr = new ExprId(node.B);
            ExprId body = new ExprId(node.C);
            uint val = ValueStore.DummyVal;
            if (_a.UsesBVar0(body))
            {
                _evalDepth++;
                try { val = Eval(valExpr, envId, effSub); }
                finally { _evalDepth--; }
            }
            envId = base.EnvPush(envId, val);
            expr = body;
            node = ref TermAt(expr);
            if (node.Tag != ExprKind.LetE) break;
            if (node.Loose == 0)
            {
                uint innerSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? effSub : ValueStore.EmptySub;
                uint known = base.KnownClosed(expr, innerSub);
                if (known != 0)
                {
                    result = known;
                    goto Store;
                }
            }
        }

        if (node.Tag is ExprKind.App or ExprKind.ForallE or ExprKind.Proj)
        {
            _evalDepth++;
            try { result = EvalCompound(expr, in node, envId, effSub); }
            finally { _evalDepth--; }
        }
        else
        {
            result = EvalLeaf(expr, in node, envId, effSub);
        }

    Store:
        if (closed) base.PutEvalClosed(startExpr, effSub, result);
#if DIESIS_GRAPH
        else base.ForceClosure(closure, result);
#else
        else base.PutEvalOpen(startExpr, startEnvId, effSub, result);
#endif
        return result;
    }

    private uint EvalCompound(ExprId expr, in Node start, uint envId, uint subId, int closure = 0)
    {
        if (_evalDepth >= 256 && !RuntimeHelpers.TryEnsureSufficientExecutionStack())
            ThrowEvalDepth();

        if (start.Tag == ExprKind.LetE)
#if DIESIS_GRAPH
            return EvalLets(expr, in start, envId, subId, closure);
#else
            return EvalLets(expr, in start, envId, subId);
#endif

        ref readonly Node node = ref start;
        if (node.Tag is not (ExprKind.App or ExprKind.ForallE or ExprKind.Proj))
            return EvalLeaf(expr, in node, envId, subId);

        bool closed = node.Loose == 0;
        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if (closed)
        {
            uint known = base.KnownClosed(expr, effSub);
            if (known != 0) return known;
        }
#if DIESIS_GRAPH
        else if (closure == 0)
        {
            closure = OpenClosure(expr, envId, effSub, create: true);
            uint forced = base.ClosureAt(closure).Value;
            if (forced != 0) return forced;
        }
#else
        else if (TryEvalOpen(expr, envId, effSub, out uint cachedOpen))
        {
            return cachedOpen;
        }
#endif
        _evalDepth++;
        try
        {
            uint result;
            if (node.Tag == ExprKind.App)
            {
#if DIESIS_V2
                ApplicationCode code = _programs[expr.Value & (uint)(_programs.Length - 1)];
                if (code.Key == ProgramKey(expr) && code.Operands != 0)
                    result = RunApplication(code, envId, subId, default, reverse: false);
                else
#endif
                {
                    ExprId head = new ExprId(node.C);
                    ref readonly Node hn = ref TermAt(head);
                    result = hn.Tag == ExprKind.Const
                        ? EvalNeutral(expr, in node, head, in hn, envId, subId)
                        : EvalOtherHead(expr, in node, envId, subId);
                }
            }
            else if (node.Tag == ExprKind.Proj)
            {
                uint target = Eval(new ExprId(node.C), envId, subId);
                result = base.MkProj(new NameId((int)node.A), node.B, target);
            }
            else result = EvalForall(in node, envId, subId);

            if (closed) base.PutEvalClosed(expr, effSub, result);
#if DIESIS_GRAPH
            else base.ForceClosure(closure, result);
#else
            else base.PutEvalOpen(expr, envId, effSub, result);
#endif
            return result;
        }
        finally
        {
            _evalDepth--;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ThrowEvalDepth()
    {
        if (_earlyDeadline != long.MaxValue) throw EarlyAbandoned.Instance;
        throw new BudgetExceededException(
            "The type checker ran out of stack space: the recursion is too deep for this thread.");
    }
#endif

    [MethodImpl(NativeCode.Inline)]
    private uint EvalForall(in Node node, uint envId, uint subId)
    {
        uint domVal = Eval(new ExprId(node.A), envId, subId);
        ExprId bodyExpr = new ExprId(node.B);
        if (!_a.UsesBVar0(bodyExpr))
        {
#if DIESIS_V5
            ref readonly Node bn = ref TermAt(bodyExpr);
            uint codVal;
            if (bn.Loose == 0) codVal = Eval(bodyExpr, ValueStore.EmptyEnv, subId);
            else if (bn.Tag == ExprKind.BVar)
            {
                CountStep();
                codVal = base.EnvLookup(envId, bn.A - 1);
            }
            else codVal = Eval(bodyExpr, base.EnvPush(envId, ValueStore.DummyVal), subId);
#else
            uint codVal = Eval(bodyExpr, base.EnvPush(envId, ValueStore.DummyVal), subId);
#endif
            return base.MkForallConst(domVal, codVal);
        }
        else
        {
            uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
            uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            return base.MkForall(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalOtherHead(ExprId expr, in Node rootNode, uint envId, uint subId)
    {
        ExprId fnExpr = new ExprId(rootNode.A);
        if (_a.Kind(fnExpr) == ExprKind.App)
        {
#if DIESIS_V5
            if (_a.Kind(_a.AppFn(fnExpr)) != ExprKind.App)
                return EvalApp2(expr, fnExpr, envId, subId);
#endif
            return EvalAppMulti(expr, fnExpr, envId, subId);
        }
        uint headVal = Eval(fnExpr, envId, subId);
        ExprId arg0Expr = new ExprId(rootNode.B);
        if (base.ValueAt(headVal).Kind != ValKind.Lam)
            return base.MkApp1(headVal, Eval(arg0Expr, envId, subId));
        Burn();
        ref readonly ValNode lam = ref base.ValueAt(headVal);
        ExprId bodyExpr = _a.BindingBody(new ExprId(lam.A));
        uint lamEnv = lam.B;
        uint lamSub = lam.C;
        uint arg0Val = _a.UsesBVar0(bodyExpr) ? Eval(arg0Expr, envId, subId) : ValueStore.DummyVal;
#if DIESIS_V5
        return EvalSingleBind(bodyExpr, lamEnv, lamSub, arg0Val);
#else
        return Eval(bodyExpr, base.EnvPush(lamEnv, arg0Val), lamSub);
#endif
    }

#if DIESIS_V5
    // A neutral head cannot consume or discard arguments. Share one
    // left-to-right spine walk between closures and telescope registers,
    // keeping the memo epoch and traversal charges of each source.
    // A child of a loaded node is loaded. The caller decides once, from the
    // root of an application, where the whole spine and its arguments lie.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref readonly Node ChildNode<TSyntax>(ValueChecker checker, uint raw, ref TermUnit loadedBase) where TSyntax : struct
        => ref (typeof(TSyntax) == typeof(LoadedSyntax)
            ? ref TermNodes.At(ref loadedBase, (nint)raw)
            : ref checker._a[new ExprId(raw)]);

    private interface IArguments
    {
        uint Read<TSyntax>(ValueChecker checker, uint raw, uint sub, ref TermUnit loadedBase) where TSyntax : struct;
        uint Large(ValueChecker checker, ExprId expr, ExprId fn, uint sub);
        void VisitHeadAndArgs(ValueChecker checker, int arity);
    }

    private readonly struct FrameArgs(uint env) : IArguments
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public uint Read<TSyntax>(ValueChecker checker, uint raw, uint sub, ref TermUnit loadedBase) where TSyntax : struct
        {
            ref readonly Node an = ref ChildNode<TSyntax>(checker, raw, ref loadedBase);
            ExprKind tag = an.Tag;
            if (tag == ExprKind.BVar) return checker.EnvLookup(env, an.A);
            if (tag == ExprKind.App) return checker.EvalApp(new ExprId(raw), in an, env, sub);
            if (tag == ExprKind.Const) return checker.EvalConst(new ExprId(raw), in an, sub);
            if (tag is ExprKind.Proj or ExprKind.ForallE or ExprKind.LetE)
                return checker.EvalCompound(new ExprId(raw), in an, env, sub);
            if (tag == ExprKind.Lam) return checker.EvalLambda(new ExprId(raw), in an, env, sub);
            return checker.EvalLeaf(new ExprId(raw), in an, env, sub);
        }
        public uint Large(ValueChecker checker, ExprId expr, ExprId fn, uint sub)
            => checker.EvalAppMulti(expr, fn, env, sub);
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void VisitHeadAndArgs(ValueChecker checker, int arity)
        {
            checker.CountSteps(arity + 1);
        }
    }

    private readonly ref struct RegisterArgs(ReadOnlySpan<uint> registers, uint epoch) : IArguments
    {
        private readonly ReadOnlySpan<uint> _registers = registers;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public uint Read<TSyntax>(ValueChecker checker, uint raw, uint sub, ref TermUnit loadedBase) where TSyntax : struct
        {
            ref readonly Node an = ref ChildNode<TSyntax>(checker, raw, ref loadedBase);
            if (an.Tag == ExprKind.BVar)
            {
                if (an.A >= (uint)_registers.Length) return LooseArgument(an.A);
                return Unsafe.Add(ref MemoryMarshal.GetReference(_registers), _registers.Length - 1 - (int)an.A);
            }
            if (an.Tag == ExprKind.Const)
            {
                checker.CountStep();
                return checker.EvalConst(new ExprId(raw), in an, sub);
            }
            return checker.EvalRevCompound(new ExprId(raw), in an, _registers, sub, epoch);
        }
        public uint Large(ValueChecker checker, ExprId expr, ExprId fn, uint sub)
            => checker.EvalRevAppMulti(expr, fn, _registers, sub, epoch);
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void VisitHeadAndArgs(ValueChecker checker, int arity)
        {
            // EvalRev charges a constant head twice plus one step per argument.
            checker.CountSteps(arity + 2);
        }
    }
#else
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalArg(uint raw, uint env, uint sub)
        => Eval(new ExprId(raw), env, sub);
#endif

    // A constant evaluates to a neutral head even when it has a definition.
    // Its arguments all run, left to right. Reuse their slots for the values.
    // On overflow fall back before charging any head or argument traversal.
#if DIESIS_V5
    // Resolve the arity and the head in the caller's frame. Each arity then
    // needs one call that takes operands instead of the nodes holding them.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalNeutral<T>(ExprId expr, in Node node, ExprId head, in Node headNode, T source, uint sub)
        where T : struct, IArguments, allows ref struct
        => expr.Value < (uint)LoadedTerms.Length
            ? EvalNeutralFrom<T, LoadedSyntax>(expr, in node, head, in headNode, source, sub)
            : EvalNeutralAny(expr, in node, head, in headNode, source, sub);

    // Terms made while checking are rare here. Keep their copy out of line.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalNeutralAny<T>(ExprId expr, in Node node, ExprId head, in Node headNode, T source, uint sub)
        where T : struct, IArguments, allows ref struct
        => EvalNeutralFrom<T, AnySyntax>(expr, in node, head, in headNode, source, sub);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalNeutralFrom<T, TSyntax>(ExprId expr, in Node node, ExprId head, in Node headNode, T source, uint sub)
        where T : struct, IArguments, allows ref struct where TSyntax : struct
    {
        // The head comes first. Its value is the only thing that lives over that
        // call, while the nodes of the spine are read after it and stay in registers.
        uint fn = EvalConst(head, in headNode, sub);
        ref TermUnit loadedBase = ref Table.First(in LoadedTerms);
        if (node.A == node.C)
        {
            source.VisitHeadAndArgs(this, 1);
            return EvalNeutral1<T, TSyntax>(fn, node.B, source, sub);
        }
        ref readonly Node prev = ref ChildNode<TSyntax>(this, node.A, ref loadedBase);
        if (prev.A == node.C)
        {
            source.VisitHeadAndArgs(this, 2);
            return EvalNeutral2<T, TSyntax>(fn, prev.B, node.B, source, sub);
        }
        ref readonly Node before = ref ChildNode<TSyntax>(this, prev.A, ref loadedBase);
        if (before.A == node.C)
        {
            source.VisitHeadAndArgs(this, 3);
            return EvalNeutral3<T, TSyntax>(fn, before.B, prev.B, node.B, source, sub);
        }
        ref readonly Node fourth = ref ChildNode<TSyntax>(this, before.A, ref loadedBase);
        if (fourth.A == node.C)
        {
            source.VisitHeadAndArgs(this, 4);
            return EvalNeutral4<T, TSyntax>(fn, fourth.B, before.B, prev.B, node.B, source, sub);
        }
        return EvalNeutralSpine8<T, TSyntax>(expr, in node, in prev, in before, in fourth, fn, source, sub, ref loadedBase);
    }

    // Up to four arguments stay in registers with no stack buffer or cookie.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalNeutral1<T, TSyntax>(uint fn, uint raw0, T source, uint sub)
        where T : struct, IArguments, allows ref struct where TSyntax : struct
    {
        ref TermUnit loadedBase = ref Table.First(in LoadedTerms);
        uint a = source.Read<TSyntax>(this, raw0, sub, ref loadedBase);
        return base.InternApp1(fn, a, headClosed: true);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalNeutral2<T, TSyntax>(uint fn, uint raw0, uint raw1, T source, uint sub)
        where T : struct, IArguments, allows ref struct where TSyntax : struct
    {
        ref TermUnit loadedBase = ref Table.First(in LoadedTerms);
        uint a = source.Read<TSyntax>(this, raw0, sub, ref loadedBase);
        uint b = source.Read<TSyntax>(this, raw1, sub, ref loadedBase);
        return base.InternApp2(fn, a, b, headClosed: true);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalNeutral3<T, TSyntax>(uint fn, uint raw0, uint raw1, uint raw2, T source, uint sub)
        where T : struct, IArguments, allows ref struct where TSyntax : struct
    {
        ref TermUnit loadedBase = ref Table.First(in LoadedTerms);
        uint a = source.Read<TSyntax>(this, raw0, sub, ref loadedBase);
        uint b = source.Read<TSyntax>(this, raw1, sub, ref loadedBase);
        uint c = source.Read<TSyntax>(this, raw2, sub, ref loadedBase);
        return base.InternApp3(fn, a, b, c, headClosed: true);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalNeutral4<T, TSyntax>(uint fn, uint raw0, uint raw1, uint raw2, uint raw3, T source, uint sub)
        where T : struct, IArguments, allows ref struct where TSyntax : struct
    {
        ref TermUnit loadedBase = ref Table.First(in LoadedTerms);
        uint a = source.Read<TSyntax>(this, raw0, sub, ref loadedBase);
        uint b = source.Read<TSyntax>(this, raw1, sub, ref loadedBase);
        uint c = source.Read<TSyntax>(this, raw2, sub, ref loadedBase);
        uint d = source.Read<TSyntax>(this, raw3, sub, ref loadedBase);
        return base.InternApp4(fn, a, b, c, d, headClosed: true);
    }

    // Five to eight arguments cover the bulk of wider typeclass spines in a
    // 32-byte frame rather than zeroing a 128-byte buffer.
    private uint EvalNeutralSpine8<T, TSyntax>(ExprId expr, in Node node, in Node prev, in Node before, in Node fourth, uint fn, T source, uint sub, ref TermUnit loadedBase)
        where T : struct, IArguments, allows ref struct where TSyntax : struct
    {
        ref readonly Node fifth = ref ChildNode<TSyntax>(this, fourth.A, ref loadedBase);
        if (fifth.A == node.C)
        {
            uint raw0 = fifth.B, raw1 = fourth.B, raw2 = before.B, raw3 = prev.B, raw4 = node.B;
            source.VisitHeadAndArgs(this, 5);
            uint a0 = source.Read<TSyntax>(this, raw0, sub, ref loadedBase);
            uint a1 = source.Read<TSyntax>(this, raw1, sub, ref loadedBase);
            uint a2 = source.Read<TSyntax>(this, raw2, sub, ref loadedBase);
            uint a3 = source.Read<TSyntax>(this, raw3, sub, ref loadedBase);
            uint a4 = source.Read<TSyntax>(this, raw4, sub, ref loadedBase);
            return base.InternApp5(fn, a0, a1, a2, a3, a4, headClosed: true);
        }
        ref readonly Node sixth = ref ChildNode<TSyntax>(this, fifth.A, ref loadedBase);
        if (sixth.A == node.C)
        {
            uint raw0 = sixth.B, raw1 = fifth.B, raw2 = fourth.B, raw3 = before.B, raw4 = prev.B, raw5 = node.B;
            source.VisitHeadAndArgs(this, 6);
            uint a0 = source.Read<TSyntax>(this, raw0, sub, ref loadedBase);
            uint a1 = source.Read<TSyntax>(this, raw1, sub, ref loadedBase);
            uint a2 = source.Read<TSyntax>(this, raw2, sub, ref loadedBase);
            uint a3 = source.Read<TSyntax>(this, raw3, sub, ref loadedBase);
            uint a4 = source.Read<TSyntax>(this, raw4, sub, ref loadedBase);
            uint a5 = source.Read<TSyntax>(this, raw5, sub, ref loadedBase);
            return base.InternApp6(fn, a0, a1, a2, a3, a4, a5, headClosed: true);
        }
        ref readonly Node seventh = ref ChildNode<TSyntax>(this, sixth.A, ref loadedBase);
        if (seventh.A == node.C)
        {
            uint raw0 = seventh.B, raw1 = sixth.B, raw2 = fifth.B, raw3 = fourth.B, raw4 = before.B, raw5 = prev.B, raw6 = node.B;
            source.VisitHeadAndArgs(this, 7);
            uint a0 = source.Read<TSyntax>(this, raw0, sub, ref loadedBase);
            uint a1 = source.Read<TSyntax>(this, raw1, sub, ref loadedBase);
            uint a2 = source.Read<TSyntax>(this, raw2, sub, ref loadedBase);
            uint a3 = source.Read<TSyntax>(this, raw3, sub, ref loadedBase);
            uint a4 = source.Read<TSyntax>(this, raw4, sub, ref loadedBase);
            uint a5 = source.Read<TSyntax>(this, raw5, sub, ref loadedBase);
            uint a6 = source.Read<TSyntax>(this, raw6, sub, ref loadedBase);
            return base.InternApp7(fn, a0, a1, a2, a3, a4, a5, a6, headClosed: true);
        }
        ref readonly Node eighth = ref ChildNode<TSyntax>(this, seventh.A, ref loadedBase);
        if (eighth.A == node.C)
        {
            uint raw0 = eighth.B, raw1 = seventh.B, raw2 = sixth.B, raw3 = fifth.B, raw4 = fourth.B, raw5 = before.B, raw6 = prev.B, raw7 = node.B;
            source.VisitHeadAndArgs(this, 8);
            uint a0 = source.Read<TSyntax>(this, raw0, sub, ref loadedBase);
            uint a1 = source.Read<TSyntax>(this, raw1, sub, ref loadedBase);
            uint a2 = source.Read<TSyntax>(this, raw2, sub, ref loadedBase);
            uint a3 = source.Read<TSyntax>(this, raw3, sub, ref loadedBase);
            uint a4 = source.Read<TSyntax>(this, raw4, sub, ref loadedBase);
            uint a5 = source.Read<TSyntax>(this, raw5, sub, ref loadedBase);
            uint a6 = source.Read<TSyntax>(this, raw6, sub, ref loadedBase);
            uint a7 = source.Read<TSyntax>(this, raw7, sub, ref loadedBase);
            return base.InternApp8(fn, a0, a1, a2, a3, a4, a5, a6, a7, headClosed: true);
        }
        return EvalNeutralSpine<T, TSyntax>(expr, in node, in prev, in before, in fourth, in fifth, in sixth, in seventh, in eighth, fn, source, sub, ref loadedBase);
    }

    // Nine to thirty-two arguments. Its own frame keeps the 128-byte stack
    // buffer off the shorter paths.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalNeutralSpine<T, TSyntax>(
        ExprId expr, in Node node, in Node prev, in Node before, in Node fourth,
        in Node fifth, in Node sixth, in Node seventh, in Node eighth,
        uint fn, T source, uint sub, ref TermUnit loadedBase)
        where T : struct, IArguments, allows ref struct where TSyntax : struct
    {
        Unsafe.SkipInit(out Spine32Val argBuf);
        Span<uint> args = argBuf;
        ref uint argBase = ref MemoryMarshal.GetReference(args);
        Unsafe.Add(ref argBase, 31) = node.B;
        Unsafe.Add(ref argBase, 30) = prev.B;
        Unsafe.Add(ref argBase, 29) = before.B;
        Unsafe.Add(ref argBase, 28) = fourth.B;
        Unsafe.Add(ref argBase, 27) = fifth.B;
        Unsafe.Add(ref argBase, 26) = sixth.B;
        Unsafe.Add(ref argBase, 25) = seventh.B;
        Unsafe.Add(ref argBase, 24) = eighth.B;
        int first = 24;
        ref readonly Node current = ref ChildNode<TSyntax>(this, eighth.A, ref loadedBase);
        while (true)
        {
            if (first == 0) return source.Large(this, expr, new ExprId(node.A), sub);
            Unsafe.Add(ref argBase, --first) = current.B;
            if (current.A == node.C) break;
            current = ref ChildNode<TSyntax>(this, current.A, ref loadedBase);
        }
        int arity = args.Length - first;
        source.VisitHeadAndArgs(this, arity);
        var key = new ValueStore.SpineHash(fn, arity);
        for (int i = first; i < args.Length; i++)
        {
            uint value = source.Read<TSyntax>(this, Unsafe.Add(ref argBase, i), sub, ref loadedBase);
            Unsafe.Add(ref argBase, i) = value;
            key.Add(value);
        }
        return base.InternSpine(fn, args[first..], key, headClosed: true);
    }
#else
    private uint EvalNeutral(ExprId expr, in Node node, ExprId head, in Node headNode, uint env, uint sub)
    {
        uint fn;
        if (node.A == node.C)
        {
            CountStep();
            fn = EvalConst(head, in headNode, sub);
            return base.MkApp1(fn, EvalArg(node.B, env, sub));
        }
        ref readonly Node prev = ref TermAt(new ExprId(node.A));
        if (prev.A == node.C)
        {
            CountStep();
            fn = EvalConst(head, in headNode, sub);
            return base.MkApp2(fn, EvalArg(prev.B, env, sub), EvalArg(node.B, env, sub));
        }
        ref readonly Node before = ref TermAt(new ExprId(prev.A));
        if (before.A == node.C)
        {
            CountStep();
            fn = EvalConst(head, in headNode, sub);
            Span<uint> three = stackalloc uint[3];
            three[0] = EvalArg(before.B, env, sub);
            three[1] = EvalArg(prev.B, env, sub);
            three[2] = EvalArg(node.B, env, sub);
            return base.MkApp(fn, three);
        }
        Span<uint> args = stackalloc uint[32];
        int first = args.Length;
        args[--first] = node.B;
        args[--first] = prev.B;
        ref readonly Node current = ref before;
        while (true)
        {
            if (first == 0) return EvalAppMulti(expr, new ExprId(node.A), env, sub);
            args[--first] = current.B;
            if (current.A == node.C) break;
            current = ref TermAt(new ExprId(current.A));
        }
        CountStep();
        fn = EvalConst(head, in headNode, sub);
        for (int i = first; i < args.Length; i++) args[i] = EvalArg(args[i], env, sub);
        return base.MkApp(fn, args[first..]);
    }
#endif

#if DIESIS_V5
    // Closure-side twin of EvalRevApp2.
    private uint EvalApp2(ExprId expr, ExprId fnExpr, uint envId, uint subId)
    {
        ref readonly Node fnNode = ref TermAt(fnExpr);
        ExprId arg0 = new ExprId(fnNode.B);
        ExprId arg1 = _a.AppArg(expr);
        uint headVal = Eval(new ExprId(fnNode.A), envId, subId);
        int pos = 0;
        while (base.ValueAt(headVal).Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref base.ValueAt(headVal);
            ExprId lamExpr = new ExprId(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
            while (pos < 2)
            {
                ref readonly Node ln = ref TermAt(lamExpr);
                if (ln.Tag != ExprKind.Lam) break;
                Burn();
                ExprId bodyExpr = new ExprId(ln.B);
                uint argVal = _a.UsesBVar0(bodyExpr)
                    ? Eval(pos == 0 ? arg0 : arg1, envId, subId)
                    : ValueStore.DummyVal;
                pos++;
                curEnv = base.EnvPush(curEnv, argVal);
                lamExpr = bodyExpr;
            }
            headVal = Eval(lamExpr, curEnv, lamSub);
            if (pos == 2) return headVal;
        }

        if (pos == 1) return base.MkApp1(headVal, Eval(arg1, envId, subId));
        return base.MkApp2(headVal, Eval(arg0, envId, subId), Eval(arg1, envId, subId));
    }

#endif
    private uint EvalAppMulti(ExprId expr, ExprId fnExpr, uint envId, uint subId)
    {
        Unsafe.SkipInit(out Inline32<ExprId> revBufFrame);
        Span<ExprId> revBuf = revBufFrame;
        revBuf[31] = _a.AppArg(expr);
        ref readonly Node fnNode = ref TermAt(fnExpr);
        revBuf[30] = new ExprId(fnNode.B);
        int start = 30;
        ExprId cur = new ExprId(fnNode.A);
        while (true)
        {
            ref readonly Node cn = ref TermAt(cur);
            if (cn.Tag != ExprKind.App) break;
            if (start == 0)
            {
                int count = 33;
                ExprId walk = new ExprId(cn.A);
                while (_a.Kind(walk) == ExprKind.App)
                {
                    count++;
                    walk = _a.AppFn(walk);
                }
                return EvalAppLarge(expr, walk, count, envId, subId);
            }
            revBuf[--start] = new ExprId(cn.B);
            cur = new ExprId(cn.A);
        }

        ReadOnlySpan<ExprId> argExprs = revBuf[start..];
        int argCount = argExprs.Length;
#if DIESIS_V5
        // Read position pos+i before writing i. Even after a beta
        // reduction the unread suffix remains in front of the writes.
        Span<uint> argVals = System.Runtime.InteropServices.MemoryMarshal.Cast<ExprId, uint>(revBuf[start..]);
#else
        Span<uint> argVals = stackalloc uint[argCount];
#endif

        uint headVal = Eval(cur, envId, subId);
        int pos = 0;

        while (pos < argCount && base.ValueAt(headVal).Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref base.ValueAt(headVal);
            ExprId lamExpr = new ExprId(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
            while (pos < argCount)
            {
                ref readonly Node ln = ref TermAt(lamExpr);
                if (ln.Tag != ExprKind.Lam) break;
                Burn();
                ExprId bodyExpr = new ExprId(ln.B);
                uint argVal = _a.UsesBVar0(bodyExpr)
                    ? Eval(argExprs[pos], envId, subId)
                    : ValueStore.DummyVal;
                pos++;
                curEnv = base.EnvPush(curEnv, argVal);
                lamExpr = bodyExpr;
            }
            headVal = Eval(lamExpr, curEnv, lamSub);
        }

        if (pos == argCount) return headVal;
        int rem = argCount - pos;
        if (rem == 1) return base.MkApp1(headVal, Eval(argExprs[pos], envId, subId));
        if (rem == 2) return base.MkApp2(headVal, Eval(argExprs[pos], envId, subId), Eval(argExprs[pos + 1], envId, subId));
        for (int i = 0; i < rem; i++)
            argVals[i] = Eval(argExprs[pos + i], envId, subId);
        return base.MkApp(headVal, argVals[..rem]);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalAppLarge(ExprId expr, ExprId cur, int count, uint envId, uint subId)
    {
        ExprId[] rentedExprs = ArrayPool<ExprId>.Shared.Rent(count);
        uint[] rentedVals = ArrayPool<uint>.Shared.Rent(count);
        try
        {
            Span<ExprId> argExprs = rentedExprs.AsSpan(0, count);
            Span<uint> argVals = rentedVals.AsSpan(0, count);
            ExprId walk = expr;
            for (int i = count - 1; i >= 0; i--)
            {
                ref readonly Node wn = ref TermAt(walk);
                argExprs[i] = new ExprId(wn.B);
                walk = new ExprId(wn.A);
            }

            uint headVal = Eval(cur, envId, subId);
            int pos = 0;

            while (pos < count && base.ValueAt(headVal).Kind == ValKind.Lam)
            {
                ref readonly ValNode lam = ref base.ValueAt(headVal);
                ExprId lamExpr = new ExprId(lam.A);
                uint curEnv = lam.B;
                uint lamSub = lam.C;
                while (pos < count)
                {
                    ref readonly Node ln = ref TermAt(lamExpr);
                    if (ln.Tag != ExprKind.Lam) break;
                    Burn();
                    ExprId bodyExpr = new ExprId(ln.B);
                    uint argVal = _a.UsesBVar0(bodyExpr)
                        ? Eval(argExprs[pos], envId, subId)
                        : ValueStore.DummyVal;
                    pos++;
                    curEnv = base.EnvPush(curEnv, argVal);
                    lamExpr = bodyExpr;
                }
                headVal = Eval(lamExpr, curEnv, lamSub);
            }

            if (pos == count) return headVal;
            int rem = count - pos;
            for (int i = 0; i < rem; i++)
                argVals[i] = Eval(argExprs[pos + i], envId, subId);
            return base.MkApp(headVal, argVals[..rem]);
        }
        finally
        {
            ArrayPool<ExprId>.Shared.Return(rentedExprs);
            ArrayPool<uint>.Shared.Return(rentedVals);
        }
    }

    // ---- value application & binder instantiation ------------------------

#if DIESIS_V5
    // Evaluate a single-binder body without pushing an environment node for
    // variables, closed terms, direct projections or single-level constant calls.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalSingleBind(ExprId bodyExpr, uint env, uint sub, uint argVal)
    {
        ref readonly Node bn = ref TermAt(bodyExpr);
        if (bn.Tag == ExprKind.BVar)
        {
            CountTraverse();
            return bn.A == 0 ? argVal : base.EnvLookup(env, bn.A - 1);
        }
        // Every other way recurses. The argument has a place in memory, which the
        // plans below read it from, so it marks the depth as well.
        EnsureStack(ref argVal);
        if (bn.Loose == 0)
        {
            CountStep();
            return EvalOther(bodyExpr, in bn, ValueStore.EmptyEnv, sub);
        }
        if (env == ValueStore.EmptyEnv)
        {
            if (bn.Tag == ExprKind.Proj)
            {
                ref readonly Node tn = ref TermAt(new ExprId(bn.C));
                if (tn.Tag == ExprKind.BVar && tn.A == 0)
                {
                    CountTraverse();
                    CountTraverse();
                    return base.MkProj(new NameId((int)bn.A), bn.B, argVal);
                }
            }
            else if (bn.Tag == ExprKind.App)
            {
                ApplicationCode appCode = Program(bodyExpr, in bn);
                if ((long)appCode.Operands > 0)
                    return RunApplication(appCode, ValueStore.EmptyEnv, sub, new ReadOnlySpan<uint>(in argVal), reverse: true);
                if (appCode.Operands > RevPlanTag && appCode.Operands < RevPlanSeen1)
                    return ExecTelePlan(in _telePlans[(uint)appCode.Operands], bodyExpr, new ReadOnlySpan<uint>(in argVal), sub, 0);
                if (bn.Loose <= 1 && (appCode.Operands == 0 || (appCode.Operands >= RevPlanSeen1 && appCode.Operands < RevPlanUncompilable))
                    && TryCompileRevAppPlan(bodyExpr, appCode.Operands) is uint planId && planId != 0)
                    return ExecTelePlan(in _telePlans[planId], bodyExpr, new ReadOnlySpan<uint>(in argVal), sub, 0);
            }
        }
        uint bound = ExprArena.UsesBVar0(in bn) ? argVal : ValueStore.DummyVal;
        uint inner = base.EnvPush(env, bound);
        CountStep();
        return EvalOther(bodyExpr, in bn, inner, sub);
    }

#endif
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint Apply1(uint fnVal, uint argVal)
    {
        ref readonly ValNode n = ref base.ValueAt(fnVal);
        if (n.Kind == ValKind.Lam)
        {
            ExprId bodyExpr = _a.BindingBody(new ExprId(n.A));
            uint lamEnv = n.B;
            uint lamSub = n.C;
#if DIESIS_V5
            return EvalSingleBind(bodyExpr, lamEnv, lamSub, argVal);
#else
            uint bound = _a.UsesBVar0(bodyExpr) ? argVal : ValueStore.DummyVal;
            return Eval(bodyExpr, base.EnvPush(lamEnv, bound), lamSub);
#endif
        }

        return base.MkApp1(fnVal, argVal);
    }

    private uint ApplyMany(uint fnVal, ReadOnlySpan<uint> args)
    {
        if (args.Length == 0) return fnVal;

        int pos = 0;
        while (pos < args.Length && base.ValueAt(fnVal).Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref base.ValueAt(fnVal);
            ExprId lamExpr = new ExprId(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
#if DIESIS_V4
            if (curEnv == ValueStore.EmptyEnv && args.Length - pos >= 2)
            {
                CallCode code = Call(lamExpr, args.Length - pos);
                if (code.Count >= 2)
                {
#if DIESIS_V5
                    ref readonly Node bn = ref TermAt(code.Body);
                    if (bn.Tag == ExprKind.BVar)
                    {
                        CountTraverse();
                        if (bn.A >= (uint)code.Count) ThrowLooseBound(bn.A);
                        fnVal = args[pos + code.Count - 1 - (int)bn.A];
                        pos += code.Count;
                        continue;
                    }
                    if (bn.Loose == 0)
                    {
                        pos += code.Count;
                        fnVal = Eval(code.Body, ValueStore.EmptyEnv, lamSub);
                        continue;
                    }
                    if (bn.Tag == ExprKind.Proj)
                    {
                        ref readonly Node tn = ref TermAt(new ExprId(bn.C));
                        if (tn.Tag == ExprKind.BVar && tn.A < (uint)code.Count)
                        {
                            CountTraverse();
                            CountTraverse();
                            fnVal = base.MkProj(new NameId((int)bn.A), bn.B, args[pos + code.Count - 1 - (int)tn.A]);
                            pos += code.Count;
                            continue;
                        }
                    }
                    else if (bn.Tag == ExprKind.App)
                    {
                        ApplicationCode appCode = Program(code.Body, in bn);
                        if ((long)appCode.Operands > 0)
                        {
                            fnVal = RunApplication(appCode, ValueStore.EmptyEnv, lamSub,
                                args.Slice(pos, code.Count), reverse: true);
                            pos += code.Count;
                            continue;
                        }
                        if (appCode.Operands > RevPlanTag && appCode.Operands < RevPlanSeen1)
                        {
                            fnVal = ExecTelePlan(in _telePlans[(uint)appCode.Operands], code.Body,
                                args.Slice(pos, code.Count), lamSub, 0);
                            pos += code.Count;
                            continue;
                        }
                        if (bn.Loose <= (uint)code.Count && (appCode.Operands == 0 || (appCode.Operands >= RevPlanSeen1 && appCode.Operands < RevPlanUncompilable))
                            && TryCompileRevAppPlan(code.Body, appCode.Operands) is uint planId && planId != 0)
                        {
                            fnVal = ExecTelePlan(in _telePlans[planId], code.Body, args.Slice(pos, code.Count), lamSub, 0);
                            pos += code.Count;
                            continue;
                        }
                    }
#endif
                    curEnv = BindCall(code, args[pos..]);
                    pos += code.Count;
                    fnVal = Eval(code.Body, curEnv, lamSub);
                    continue;
                }
            }
#endif
            while (pos < args.Length)
            {
                ref readonly Node ln = ref TermAt(lamExpr);
                if (ln.Tag != ExprKind.Lam) break;
                ExprId bodyExpr = new ExprId(ln.B);
                uint bound = _a.UsesBVar0(bodyExpr) ? args[pos] : ValueStore.DummyVal;
                pos++;
                curEnv = base.EnvPush(curEnv, bound);
                lamExpr = bodyExpr;
            }
            fnVal = Eval(lamExpr, curEnv, lamSub);
        }

        if (pos == args.Length) return fnVal;
        int rem = args.Length - pos;
        if (rem == 1) return base.MkApp1(fnVal, args[pos]);
        if (rem == 2) return base.MkApp2(fnVal, args[pos], args[pos + 1]);
        return base.MkApp(fnVal, args[pos..]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ForceLamDomain(uint lamValId)
    {
        uint cached = base.BinderWord(lamValId);
        if (cached != 0) return cached - 1;
        return ForceLamDomainSlow(lamValId);
    }

    [MethodImpl(NativeCode.Inline)]
    private uint ForceLamDomainSlow(uint lamValId)
    {
        ref readonly ValNode lam = ref base.ValueAt(lamValId);
        ExprId domExpr = _a.BindingDomain(new ExprId(lam.A));
        uint lamEnv = lam.B;
        uint lamSub = lam.C;
        uint domVal = Eval(domExpr, lamEnv, lamSub);
        base.BinderWord(lamValId) = domVal + 1;
        return domVal;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsForallKind(ValKind k)
        => k is ValKind.Forall or ValKind.ForallConst or ValKind.ForallLam;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ForallDomain(uint forallValId)
    {
        ref readonly ValNode n = ref base.ValueAt(forallValId);
        return n.Kind == ValKind.ForallConst ? n.A : base.BinderWord(forallValId);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool ForallUsesArg(uint forallValId)
    {
        ref readonly ValNode n = ref base.ValueAt(forallValId);
        if (n.Kind == ValKind.ForallConst) return false;
        return _a.UsesBVar0(new ExprId(n.A));
    }

    [MethodImpl(NativeCode.Inline)]
    private uint InstForall(uint forallValId, uint argValId)
    {
        ref readonly ValNode n = ref base.ValueAt(forallValId);
        if (n.Kind == ValKind.ForallConst)
            return n.B;

        if (base.TryGetInstForall(forallValId, argValId, out uint cached))
            return cached;

        uint result;
        switch (n.Kind)
        {
            case ValKind.Forall:
            {
                ExprId bodyExpr = new ExprId(n.A);
                uint bodyEnv = n.B;
                uint bodySub = n.C;
#if DIESIS_V5
                result = EvalSingleBind(bodyExpr, bodyEnv, bodySub, argValId);
#else
                uint bound = _a.UsesBVar0(bodyExpr) ? argValId : ValueStore.DummyVal;
                result = Eval(bodyExpr, base.EnvPush(bodyEnv, bound), bodySub);
#endif
                break;
            }

            case ValKind.ForallLam:
            {
                ExprId bodyExpr = new ExprId(n.A);
                uint bodyEnv = n.B;
                uint bodySub = n.C;
                uint bound = _a.UsesBVar0(bodyExpr) ? argValId : ValueStore.DummyVal;
                if (TypesNeedNotChain) (bodyExpr, bound) = WithWrittenType(base.BinderWord(forallValId), bound, bodyExpr, check: false);
                result = Infer(bodyExpr, base.EnvPush(bodyEnv, bound), bodySub, checkMode: false);
                break;
            }

            default:
#if DIESIS_V5
                ThrowNotForall(n.Kind);
                return 0;
#else
                throw new InvalidOperationException($"Expected a Forall value, found {n.Kind}.");
#endif
        }

        base.PutInstForall(forallValId, argValId, result);
        return result;
    }
}
