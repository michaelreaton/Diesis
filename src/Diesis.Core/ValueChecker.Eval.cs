using System;
using System.Buffers;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;

namespace Diesis;

internal sealed partial class ValueChecker
{
    // Exact arbitrary-width loose-BVar bitsets for expressions with LooseBVars > 31
    // (where ExprArena.SupportMask sets SupportWideBit). Cleared whenever the session resets.
    private readonly Dictionary<uint, ulong[]> _wideSupport = new();

    private ulong[] GetWideSupport(ExprId expr)
    {
        if (_wideSupport.TryGetValue(expr.Value, out ulong[]? cached))
            return cached;

        ref readonly Node node = ref _a[expr];
        uint loose = node.LooseBVars;
        if (loose == 0)
        {
            ulong[] empty = [];
            _wideSupport[expr.Value] = empty;
            return empty;
        }

        int words = (int)((loose + 63u) >> 6);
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

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool EnvsAgreeOnExprSupport(ExprId expr, uint envA, uint envB)
    {
        if (envA == envB) return true;
        uint sup = _a.SupportMask(expr);
        if ((sup & ExprArena.SupportWideBit) == 0)
            return _store.EnvsAgreeOnSupport(envA, envB, sup);
        return _store.EnvsAgreeOnWideSupport(envA, envB, GetWideSupport(expr));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryEvalOpen(ExprId expr, uint envId, uint subId, out uint val)
        => _store.TryGetEvalOpenCandidate(expr, envId, subId, out val, out uint candidate)
            && EnvsAgreeOnExprSupport(expr, envId, candidate);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryInferCheckOpen(ExprId expr, uint envId, uint subId, out ValueStore.InferCheckOpenSlot found)
#if DIESIS_GRAPH
    {
        int id = OpenClosure(expr, envId, subId, create: false);
        ref readonly ValueStore.Closure n = ref _store.Graph[id];
        found = new ValueStore.InferCheckOpenSlot
        {
            TypeVal = n.CheckedType, MaxConstOrder = n.MaxOrder, UParamSetId = n.Parameters,
        };
        return n.CheckedType != 0;
    }
#else
        => _store.TryGetInferCheckOpenCandidate(expr, envId, subId, out found)
            && EnvsAgreeOnExprSupport(expr, envId, found.EnvId);
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryInferOnlyOpen(ExprId expr, uint envId, uint subId, out uint typeVal)
        => _store.TryGetInferOnlyOpenCandidate(expr, envId, subId, _visibleBelow, out typeVal, out uint candidate)
            && EnvsAgreeOnExprSupport(expr, envId, candidate);

    // ---- environment trimming --------------------------------------------

    private uint TrimEnv(uint envId, ExprId expr)
    {
        if (envId == ValueStore.EmptyEnv) return ValueStore.EmptyEnv;
#if DIESIS_V5
        ref readonly Node syntax = ref _a[expr];
        uint loose = syntax.LooseBVars;
        if (loose == 0) return ValueStore.EmptyEnv;
        uint support = _a.SupportAt(expr.Value, syntax.Flags);
#else
        uint loose = _a.LooseBVars(expr);
        if (loose == 0) return ValueStore.EmptyEnv;

        uint support = _a.SupportMask(expr);
#endif
        if ((support & ExprArena.SupportWideBit) != 0 || loose > 31)
            return TrimEnvWide(envId, expr, (int)loose, bitOffset: 0);

        return TrimEnvByMask(envId, (int)loose, support);
    }

    private uint TrimEnvForBinderBody(uint envId, ExprId bodyExpr)
    {
        if (envId == ValueStore.EmptyEnv) return ValueStore.EmptyEnv;
#if DIESIS_V5
        ref readonly Node syntax = ref _a[bodyExpr];
        uint loose = syntax.LooseBVars;
        if (loose <= 1) return ValueStore.EmptyEnv;
        uint bodySupport = _a.SupportAt(bodyExpr.Value, syntax.Flags);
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

    private uint TrimEnvByMask(uint envId, int needed, uint mask)
    {
#if DIESIS_V5
        if (DenseSupport((uint)needed, mask))
        {
            uint frame = _store.TryProjectFrame(envId, needed, mask);
            if (frame != ValueStore.EmptyEnv) return frame;
        }
        return TrimEnvByMaskSlow(envId, needed, mask);
    }

    private uint TrimEnvByMaskSlow(uint envId, int needed, uint mask)
    {
#endif
        Span<uint> slots = stackalloc uint[needed];
        int lastUsed = -1;
        int usedCount = 0;
        uint cur = envId;
        int idx = 0;
        while (idx < needed)
        {
            ref readonly EnvNode n = ref _store.Envs[cur];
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
#if DIESIS_V5
                    ThrowLooseBound(idx + avail);
#else
                    throw new TypeCheckException($"Loose bound variable #{idx + avail} reached inference; the term is not closed.");
#endif
                for (int k = 0; k < rem; k++)
                {
                    if (((mask >> (idx + k)) & 1u) != 0)
                    {
                        slots[idx + k] = _store.EnvPool[start + k];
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
                        if (!_store.TryLookupSparseFrame(in n, (uint)k, out uint v))
#if DIESIS_V5
                            ThrowLooseBound(idx + k);
#else
                            throw new TypeCheckException($"Loose bound variable #{idx + k} reached inference; the term is not closed.");
#endif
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
            return _store.EnvFrameSparse(pairs);
        }
        return _store.EnvFrame(slots[..(lastUsed + 1)]);
    }

    private uint TrimEnvWide(uint envId, ExprId expr, int needed, int bitOffset)
    {
        ulong[] bits = GetWideSupport(expr);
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
        Span<uint> buf = rented is null ? stackalloc uint[bufLen] : rented.AsSpan(0, bufLen);
        try
        {
            int writePos = 0;
            uint cur = envId;
            int idx = 0;
            int limit = lastUsed + 1;
            while (idx < limit)
            {
                ref readonly EnvNode n = ref _store.Envs[cur];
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
                                buf[writePos++] = _store.EnvPool[start + k];
                            }
                        }
                        else
                        {
                            buf[idx + k] = used ? _store.EnvPool[start + k] : ValueStore.DummyVal;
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
                            if (!_store.TryLookupSparseFrame(in n, (uint)k, out uint v))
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

            return useSparse ? _store.EnvFrameSparse(buf[..writePos]) : _store.EnvFrame(buf);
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
    private uint MaterializeRevEnv(ReadOnlySpan<uint> revEnv, ExprId expr)
    {
        int n = revEnv.Length;
        if (n == 0) return ValueStore.EmptyEnv;
#if DIESIS_V5
        ref readonly Node syntax = ref _a[expr];
        uint loose = syntax.LooseBVars;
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
        uint support = _a.SupportAt(expr.Value, syntax.Flags);
#else
        uint support = _a.SupportMask(expr);
#endif
        bool wide = (support & ExprArena.SupportWideBit) != 0 || loose > 31;
#if DIESIS_V5
        if (!wide && DenseSupport(loose, support))
        {
            uint frame = _store.TryRegisterFrame(revEnv[^(int)loose..], support);
            if (frame != ValueStore.EmptyEnv) return frame;
        }
        return MaterializeRevEnvSlow(revEnv, expr, loose, support, wide);
    }

    private uint MaterializeRevEnvSlow(ReadOnlySpan<uint> revEnv, ExprId expr, uint loose, uint support, bool wide)
    {
        int n = revEnv.Length;
#endif
        ulong[]? wideBits = wide ? GetWideSupport(expr) : null;
        int count = (int)loose;
        int usedCount = 0;
        int lastUsed = -1;
        for (int k = 0; k < count; k++)
        {
            bool used = wide
                ? ((k >> 6) < wideBits!.Length && ((wideBits[k >> 6] >> (k & 63)) & 1UL) != 0)
                : (((support >> k) & 1u) != 0);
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
        Span<uint> buf = rented is null ? stackalloc uint[bufLen] : rented.AsSpan(0, bufLen);
        try
        {
            int p = 0;
            for (int k = 0; k <= lastUsed; k++)
            {
                bool used = wide
                    ? ((k >> 6) < wideBits!.Length && ((wideBits[k >> 6] >> (k & 63)) & 1UL) != 0)
                    : (((support >> k) & 1u) != 0);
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
            return useSparse ? _store.EnvFrameSparse(buf[..p]) : _store.EnvFrame(buf);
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
        return EvalLevelSlow(level, subId);
    }

    private LevelId EvalLevelSlow(LevelId level, uint subId)
    {
        if (_store.TryGetLevelSubst(subId, level, out LevelId cached))
            return cached;

        ref readonly LevelSubNode sub = ref _store.Subs[subId];
        LevelId res = _lv.InstantiateParams(level, sub.Params, _store.LevelListSpan(sub.LevelListId));
        _store.PutLevelSubst(subId, level, res);
        return res;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalConst(ExprId expr, in Node node, uint subId)
    {
        uint sub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if (_store.TryGetEvalConst(expr, sub, out uint value)) return value;
        return EvalConstSlow(expr, new NameId((int)node.A), sub);
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
#endif
    private uint EvalConstSlow(ExprId expr, NameId name, uint sub)
        => _store.PutEvalConst(expr, sub, _store.MkConst(name, EvalConstLevelList(expr, sub)));

    private uint EvalConstLevelList(ExprId constExpr, uint subId)
    {
        uint srcListId = _a.ConstLevelsId(constExpr);
        if (srcListId == 0) return ValueStore.EmptyLevelList;

        if (subId == ValueStore.EmptySub)
        {
            if (_store.TryGetIdentLevelList(srcListId, out uint identCached))
                return identCached;
            uint identId = _store.InternLevelList(_a.ConstLevels(constExpr));
            _store.PutIdentLevelList(srcListId, identId);
            return identId;
        }

        if (_store.TryGetLevelListSubst(subId, srcListId, out uint cached))
            return cached;

        ReadOnlySpan<LevelId> src = _a.ConstLevels(constExpr);
        int len = src.Length;
        if (len == 1)
        {
            LevelId mapped = EvalLevel(src[0], subId);
            ReadOnlySpan<LevelId> single = new ReadOnlySpan<LevelId>(in mapped);
            uint dstId = _store.InternLevelList(single);
            _store.PutLevelListSubst(subId, srcListId, dstId);
            return dstId;
        }
        LevelId[]? rented = len <= 16 ? null : ArrayPool<LevelId>.Shared.Rent(len);
        Span<LevelId> dst = rented is null ? stackalloc LevelId[len] : rented.AsSpan(0, len);
        try
        {
            for (int i = 0; i < len; i++)
                dst[i] = EvalLevel(src[i], subId);

            uint dstId = _store.InternLevelList(dst);
            _store.PutLevelListSubst(subId, srcListId, dstId);
            return dstId;
        }
        finally
        {
            if (rented is not null) ArrayPool<LevelId>.Shared.Return(rented);
        }
    }

    /// <summary>
    /// Match one path through the pattern, checking leaf arguments on the way.
    /// If two children need descent, leave the whole comparison to the memoized
    /// evaluator. Following both here can expand a shared type exponentially.
    /// </summary>
    private bool MatchesValRev(uint actualVal, ExprId pattern, ReadOnlySpan<uint> revEnv, uint subId)
    {
        while (true)
        {
            ref readonly Node pn = ref _a[pattern];
            ref readonly ValNode vn = ref _store.Nodes[actualVal];
            switch (pn.Tag)
            {
                case ExprKind.App:
                {
                    if (vn.Kind != ValKind.NeuApp) return false;
#if DIESIS_V2
                    ApplicationCode code = Program(pattern, in pn);
                    if (code.Operands != 0) return MatchApplication(code, in vn, revEnv, subId);
#endif
                    int spineStart = (int)vn.B;
                    int pos = (int)vn.C;
                    ExprId walk = pattern;
                    bool descend = false;
                    while (true)
                    {
                        ref readonly Node wn = ref _a[walk];
                        if (wn.Tag != ExprKind.App) break;
                        if (pos == 0) return false;
                        uint actual = _store.SpinePool[spineStart + --pos];
                        ExprId arg = new ExprId(wn.B);
                        ref readonly Node child = ref _a[arg];
                        if (child.Tag is ExprKind.App or ExprKind.Proj or ExprKind.ForallE)
                        {
                            if (descend) return false;
                            descend = true;
                            pattern = arg;
                            actualVal = actual;
                        }
                        else if (!MatchesLeaf(actual, arg, in child, revEnv, subId))
                            return false;
                        walk = new ExprId(wn.A);
                    }
                    if (pos != 0) return false;
                    if (descend)
                    {
                        if (!MatchesLeaf(vn.A, walk, in _a[walk], revEnv, subId)) return false;
                    }
                    else
                    {
                        actualVal = vn.A;
                        pattern = walk;
                    }
                    break;
                }
                case ExprKind.Proj:
                    if (vn.Kind != ValKind.NeuProj || vn.A != pn.A || vn.B != pn.B) return false;
                    actualVal = vn.C;
                    pattern = new ExprId(pn.C);
                    break;
                case ExprKind.ForallE:
                {
                    if (vn.Kind != ValKind.ForallConst) return false;
                    ExprId body = new ExprId(pn.B);
                    ref readonly Node bn = ref _a[body];
#if DIESIS_V5
                    // An arrow's codomain is under one extra binder. A direct
                    // reference to an earlier parameter is still a leaf.
                    if (bn.Tag == ExprKind.BVar)
                    {
                        if (bn.A == 0 || bn.A > (uint)revEnv.Length
                            || revEnv[revEnv.Length - (int)bn.A] != vn.B)
                            return false;
                    }
                    else
#endif
                    if (bn.LooseBVars != 0 || !MatchesLeaf(vn.B, body, in bn, ReadOnlySpan<uint>.Empty, subId))
                        return false;
                    actualVal = vn.A;
                    pattern = new ExprId(pn.A);
                    break;
                }
                default:
                    return MatchesLeaf(actualVal, pattern, in pn, revEnv, subId);
            }
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool MatchesLeaf(uint actualVal, ExprId pattern, in Node pn, ReadOnlySpan<uint> revEnv, uint subId)
    {
        if (pn.Tag == ExprKind.BVar)
            return pn.A < (uint)revEnv.Length && actualVal == revEnv[revEnv.Length - 1 - (int)pn.A];

        ref readonly ValNode vn = ref _store.Nodes[actualVal];
        if (pn.Tag == ExprKind.Const)
        {
            if (vn.Kind != ValKind.NeuConst || vn.A != pn.A) return false;
            if (pn.B == 0) return vn.B == ValueStore.EmptyLevelList;
            return EvalConst(pattern, in pn, subId) == actualVal;
        }
        return pn.Tag == ExprKind.Sort && vn.Kind == ValKind.Sort
            && vn.A == (uint)EvalLevel(new LevelId((int)pn.A), subId).Value;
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
        CountTraverse();
        ref readonly Node node = ref _a[expr];
        if (node.Tag == ExprKind.BVar)
        {
            if (node.A >= (uint)revEnv.Length) return LooseArgument(node.A);
            return revEnv[revEnv.Length - 1 - (int)node.A];
        }
        if (node.Tag == ExprKind.Const)
        {
            CountTraverse();
            return EvalConst(expr, in node, subId);
        }
        return EvalRevCompound(expr, in node, revEnv, subId, revEpoch);
    }

    private static uint LooseArgument(uint idx)
        => throw new TypeCheckException($"Loose bound variable #{idx} reached inference; the term is not closed.");

    private uint EvalRevCompound(ExprId expr, in Node node, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        if (node.LooseBVars == 0)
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

#if DIESIS_V5
                // Keep the ordinary per-call collision fallback above. For
                // small exact supports we can also reuse a previous call's
                // result by comparing every register read by this subtree.
                // This is evaluation only and does not verify the arguments.
                uint mask = (uint)node.Flags >> 4;
                uint first = 0, last = 0, sub = uint.MaxValue;
                if ((node.Flags & ExprTraits.InlineSupportOverflow) == 0 && BitOperations.PopCount(mask) is 1 or 2
                    && node.LooseBVars <= rLen && _scratchDepth == 0)
                {
                    first = revEnv[revEnv.Length - 1 - BitOperations.TrailingZeroCount(mask)];
                    last = revEnv[revEnv.Length - (int)node.LooseBVars];
                    sub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                    if (ms.ExprId == expr.Value && ms.Sub == sub && ms.First == first && ms.Last == last && ms.Epoch != 0)
                    {
                        ms.Epoch = revEpoch;
                        ms.Len = rLen;
                        return ms.Val;
                    }
                }
#endif
                ExprId fnExpr = new ExprId(node.A);
                uint res;
#if DIESIS_V2
                ApplicationCode code = Program(expr, in node);
                if (code.Operands != 0)
                    res = RunApplication(code, ValueStore.EmptyEnv, subId, revEnv, reverse: true);
#if DIESIS_V5
                else if (_a.Kind(code.Head) == ExprKind.Const)
                    res = EvalNeutral(expr, in node, code.Head, in _a[code.Head],
                        new RegisterArgs(revEnv, revEpoch), subId);
#endif
                else
#endif
                if (_a.Kind(fnExpr) != ExprKind.App)
                {
                    uint headVal = EvalRev(fnExpr, revEnv, subId, revEpoch);
                    ExprId arg0Expr = new ExprId(node.B);
                    if (_store.Nodes[headVal].Kind == ValKind.Lam)
                    {
                        Burn();
                        ref readonly ValNode lam = ref _store.Nodes[headVal];
                        ExprId bodyExpr = _a.BindingBody(new ExprId(lam.A));
                        uint lamEnv = lam.B;
                        uint lamSub = lam.C;
                        uint arg0Val = _a.UsesBVar0(bodyExpr)
                            ? EvalRev(arg0Expr, revEnv, subId, revEpoch)
                            : ValueStore.DummyVal;
                        res = Eval(bodyExpr, _store.EnvPush(lamEnv, arg0Val), lamSub);
                    }
                    else
                    {
                        uint arg0Val = EvalRev(arg0Expr, revEnv, subId, revEpoch);
                        res = _store.MkApp1(headVal, arg0Val);
                    }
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
#if DIESIS_V5
                // Scratch ids, loose references and wider supports are valid
                // only within this call. Invalidate any earlier reusable key.
                ms.First = first;
                ms.Last = last;
                ms.Sub = sub;
#endif
                return res;
            }

            case ExprKind.Proj:
            {
                uint rLen = (uint)revEnv.Length;
                int slot = unchecked((int)(((expr.Value * 0x9E3779B1u) ^ (rLen * 0x85EBCA77u)) & RevMemoMask));
                ref RevMemoSlot ms = ref _revMemo[slot];
                if (ms.Epoch == revEpoch && ms.Len == rLen)
                {
                    if (ms.ExprId == expr.Value) return ms.Val;
                    return Eval(expr, MaterializeRevEnv(revEnv, expr), subId);
                }

                uint target = EvalRev(new ExprId(node.C), revEnv, subId, revEpoch);
                uint res = _store.MkProj(new NameId((int)node.A), node.B, target);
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
                if (_a.LooseBVars(bodyExpr) == 0)
                {
                    uint domVal = EvalRev(new ExprId(node.A), revEnv, subId, revEpoch);
                    uint codVal = Eval(bodyExpr, ValueStore.EmptyEnv, subId);
                    return _store.MkForallConst(domVal, codVal);
                }
                uint envId = MaterializeRevEnv(revEnv, expr);
                return Eval(expr, envId, subId);
            }

            default:
            {
                uint envId = MaterializeRevEnv(revEnv, expr);
                return Eval(expr, envId, subId);
            }
        }
    }

    private uint EvalRevAppMulti(ExprId expr, ExprId fnExpr, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        Span<ExprId> revBuf = stackalloc ExprId[32];
        revBuf[31] = _a.AppArg(expr);
        ref readonly Node fnNode = ref _a[fnExpr];
        revBuf[30] = new ExprId(fnNode.B);
        int start = 30;
        ExprId cur = new ExprId(fnNode.A);
        while (true)
        {
            ref readonly Node cn = ref _a[cur];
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
        while (pos < argCount && _store.Nodes[headVal].Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref _store.Nodes[headVal];
            ExprId lamExpr = new ExprId(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
            while (pos < argCount)
            {
                ref readonly Node ln = ref _a[lamExpr];
                if (ln.Tag != ExprKind.Lam) break;
                Burn();
                ExprId bodyExpr = new ExprId(ln.B);
                uint argVal = _a.UsesBVar0(bodyExpr)
                    ? EvalRev(argExprs[pos], revEnv, subId, revEpoch)
                    : ValueStore.DummyVal;
                pos++;
                curEnv = _store.EnvPush(curEnv, argVal);
                lamExpr = bodyExpr;
            }
            headVal = Eval(lamExpr, curEnv, lamSub);
        }

        if (pos == argCount) return headVal;
        int rem = argCount - pos;
        if (rem == 1)
            return _store.MkApp1(headVal, EvalRev(argExprs[pos], revEnv, subId, revEpoch));
        if (rem == 2)
            return _store.MkApp2(headVal,
                EvalRev(argExprs[pos], revEnv, subId, revEpoch),
                EvalRev(argExprs[pos + 1], revEnv, subId, revEpoch));
        for (int i = 0; i < rem; i++)
            argVals[i] = EvalRev(argExprs[pos + i], revEnv, subId, revEpoch);
        return _store.MkApp(headVal, argVals[..rem]);
    }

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
                ref readonly Node wn = ref _a[walk];
                argExprs[i] = new ExprId(wn.B);
                walk = new ExprId(wn.A);
            }

            uint headVal = EvalRev(cur, revEnv, subId, revEpoch);
            int pos = 0;
            while (pos < count && _store.Nodes[headVal].Kind == ValKind.Lam)
            {
                ref readonly ValNode lam = ref _store.Nodes[headVal];
                ExprId lamExpr = new ExprId(lam.A);
                uint curEnv = lam.B;
                uint lamSub = lam.C;
                while (pos < count)
                {
                    ref readonly Node ln = ref _a[lamExpr];
                    if (ln.Tag != ExprKind.Lam) break;
                    Burn();
                    ExprId bodyExpr = new ExprId(ln.B);
                    uint argVal = _a.UsesBVar0(bodyExpr)
                        ? EvalRev(argExprs[pos], revEnv, subId, revEpoch)
                        : ValueStore.DummyVal;
                    pos++;
                    curEnv = _store.EnvPush(curEnv, argVal);
                    lamExpr = bodyExpr;
                }
                headVal = Eval(lamExpr, curEnv, lamSub);
            }

            if (pos == count) return headVal;
            int rem = count - pos;
            for (int i = 0; i < rem; i++)
                argVals[i] = EvalRev(argExprs[pos + i], revEnv, subId, revEpoch);
            return _store.MkApp(headVal, argVals[..rem]);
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
        CountTraverse();
        ref readonly Node node = ref _a[expr];
        if (node.Tag == ExprKind.App) return EvalCompound(expr, in node, envId, subId);
        if (node.Tag == ExprKind.BVar) return _store.EnvLookup(envId, node.A);
        if (node.Tag == ExprKind.Const) return EvalConst(expr, in node, subId);
        if (node.Tag is ExprKind.Proj or ExprKind.ForallE or ExprKind.LetE)
            return EvalCompound(expr, in node, envId, subId);
        return EvalLeaf(expr, in node, envId, subId);
    }

    private uint EvalLeaf(ExprId expr, in Node node, uint envId, uint subId)
    {
        switch (node.Tag)
        {
            case ExprKind.BVar:
                return _store.EnvLookup(envId, node.A);

            case ExprKind.Sort:
                return _store.MkSort(EvalLevel(new LevelId((int)node.A), subId));

            case ExprKind.Const:
            {
                return EvalConst(expr, in node, subId);
            }

            case ExprKind.Lit:
                return _store.MkLiteral(_a.Literal(expr));

            case ExprKind.FVar:
                return EvalExternalFVar(node.A);

            case ExprKind.MVar:
                return _store.MkMVar(node.A);

            case ExprKind.Lam:
            {
#if DIESIS_V5
                // Agreement on every free variable gives the same trimmed
                // frame. Compare the two source environments before building
                // that frame again. This supplies only a value, never a type.
                if ((node.Flags & ExprTraits.InlineSupportOverflow) == 0)
                {
                    uint sub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                    uint mask = (uint)node.Flags >> 4;
                    uint prior = _store.RecentLambda(expr, sub, envId, mask);
                    if (prior != 0) return prior;
                    uint frame = mask == 0 || envId == ValueStore.EmptyEnv ? ValueStore.EmptyEnv
                        : TrimEnvByMask(envId, (int)node.LooseBVars, mask);
                    uint val = _store.MkLam(expr, frame, sub, (node.Flags & NamesVariable) != 0);
                    return _store.RememberLambda(expr, sub, envId, val);
                }
#endif
                uint trimmed = TrimEnv(envId, expr);
                uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                return _store.MkLam(expr, trimmed, effSub, (node.Flags & NamesVariable) != 0);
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

    private uint EvalCompound(ExprId expr, in Node start, uint envId, uint subId, int closure = 0)
    {
        if (_evalDepth >= 256 && !RuntimeHelpers.TryEnsureSufficientExecutionStack())
            ThrowEvalDepth();

        ref readonly Node node = ref start;
        while (node.Tag == ExprKind.LetE)
        {
            ExprId body = new ExprId(node.C);
            uint val = ValueStore.DummyVal;
            if (_a.UsesBVar0(body))
            {
                _evalDepth++;
                try { val = Eval(new ExprId(node.B), envId, subId); }
                finally { _evalDepth--; }
            }
            envId = _store.EnvPush(envId, val);
            expr = body;
            node = ref _a[expr];
        }
        if (node.Tag is not (ExprKind.App or ExprKind.ForallE or ExprKind.Proj))
            return EvalLeaf(expr, in node, envId, subId);

        bool closed = node.LooseBVars == 0;
        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if (closed)
        {
            if (_store.TryGetEvalClosed(expr, effSub, out uint cached)) return cached;
        }
#if DIESIS_GRAPH
        else if (closure == 0)
        {
#if DIESIS_V5
            closure = DemandNode(expr, in node, envId, effSub, create: true);
#else
            closure = OpenClosure(expr, envId, effSub, create: true);
#endif
            uint forced = _store.Graph[closure].ValuePlusOne;
            if (forced != 0) return forced - 1;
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
                if (code.Key == expr.Value + 1 && code.Operands != 0)
                    result = RunApplication(code, envId, subId, default, reverse: false);
                else
#endif
                {
                    ExprId head = new ExprId(node.C);
                    ref readonly Node hn = ref _a[head];
                    result = hn.Tag == ExprKind.Const
#if DIESIS_V5
                        ? EvalNeutral(expr, in node, head, in hn, new FrameArgs(envId), subId)
#else
                        ? EvalNeutral(expr, in node, head, in hn, envId, subId)
#endif
                        : EvalOtherHead(expr, in node, envId, subId);
                }
            }
            else if (node.Tag == ExprKind.Proj)
            {
                uint target = Eval(new ExprId(node.C), envId, subId);
                result = _store.MkProj(new NameId((int)node.A), node.B, target);
            }
            else result = EvalForall(in node, envId, subId);

            if (closed) _store.PutEvalClosed(expr, effSub, result);
#if DIESIS_GRAPH
            else _store.ForceClosure(closure, result);
#else
            else _store.PutEvalOpen(expr, envId, effSub, result);
#endif
            return result;
        }
        finally
        {
            _evalDepth--;
        }
    }

#if DIESIS_V5
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
#else
    [MethodImpl(MethodImplOptions.NoInlining)]
#endif
    private void ThrowEvalDepth()
    {
        if (_earlyDeadline != long.MaxValue) throw EarlyAbandoned.Instance;
        throw new BudgetExceededException(
            "The type checker ran out of stack space: the recursion is too deep for this thread.");
    }

    private uint EvalForall(in Node node, uint envId, uint subId)
    {
        uint domVal = Eval(new ExprId(node.A), envId, subId);
        ExprId bodyExpr = new ExprId(node.B);
        if (!_a.UsesBVar0(bodyExpr))
        {
            uint codVal = Eval(bodyExpr, _store.EnvPush(envId, ValueStore.DummyVal), subId);
            return _store.MkForallConst(domVal, codVal);
        }
        else
        {
            uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
            uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            return _store.MkForall(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
        }
    }

    private uint EvalOtherHead(ExprId expr, in Node rootNode, uint envId, uint subId)
    {
        ExprId fnExpr = new ExprId(rootNode.A);
        if (_a.Kind(fnExpr) == ExprKind.App)
            return EvalAppMulti(expr, fnExpr, envId, subId);
        uint headVal = Eval(fnExpr, envId, subId);
        ExprId arg0Expr = new ExprId(rootNode.B);
        if (_store.Nodes[headVal].Kind != ValKind.Lam)
            return _store.MkApp1(headVal, Eval(arg0Expr, envId, subId));
        Burn();
        ref readonly ValNode lam = ref _store.Nodes[headVal];
        ExprId bodyExpr = _a.BindingBody(new ExprId(lam.A));
        uint lamEnv = lam.B;
        uint lamSub = lam.C;
        uint arg0Val = _a.UsesBVar0(bodyExpr) ? Eval(arg0Expr, envId, subId) : ValueStore.DummyVal;
        return Eval(bodyExpr, _store.EnvPush(lamEnv, arg0Val), lamSub);
    }

#if DIESIS_V5
    // A neutral head cannot consume or discard arguments. Share one
    // left-to-right spine walk between closures and telescope registers,
    // keeping the memo epoch and traversal charges of each source.
    private interface IArguments
    {
        uint Read(ValueChecker checker, uint raw, uint sub);
        uint Large(ValueChecker checker, ExprId expr, ExprId fn, uint sub);
        void VisitHead(ValueChecker checker);
    }

    private readonly struct FrameArgs(uint env) : IArguments
    {
        public uint Read(ValueChecker checker, uint raw, uint sub) => checker.Eval(new ExprId(raw), env, sub);
        public uint Large(ValueChecker checker, ExprId expr, ExprId fn, uint sub)
            => checker.EvalAppMulti(expr, fn, env, sub);
        public void VisitHead(ValueChecker checker) => checker.CountTraverse();
    }

    private readonly ref struct RegisterArgs(ReadOnlySpan<uint> registers, uint epoch) : IArguments
    {
        private readonly ReadOnlySpan<uint> _registers = registers;

        public uint Read(ValueChecker checker, uint raw, uint sub)
            => checker.EvalRev(new ExprId(raw), _registers, sub, epoch);
        public uint Large(ValueChecker checker, ExprId expr, ExprId fn, uint sub)
            => checker.EvalRevAppMulti(expr, fn, _registers, sub, epoch);
        public void VisitHead(ValueChecker checker)
        {
            // EvalRev charges a constant once itself and once for Eval.
            checker.CountTraverse();
            checker.CountTraverse();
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
    private uint EvalNeutral<T>(ExprId expr, in Node node, ExprId head, in Node headNode, T source, uint sub)
        where T : struct, IArguments, allows ref struct
    {
        uint fn;
        if (node.A == node.C)
        {
            source.VisitHead(this);
            fn = EvalConst(head, in headNode, sub);
            return _store.InternApp1(fn, source.Read(this, node.B, sub));
        }
        ref readonly Node prev = ref _a[new ExprId(node.A)];
        if (prev.A == node.C)
        {
            source.VisitHead(this);
            fn = EvalConst(head, in headNode, sub);
            return _store.InternApp2(fn, source.Read(this, prev.B, sub), source.Read(this, node.B, sub));
        }
        return EvalNeutralSpine(expr, in node, in prev, head, in headNode, source, sub);
    }

    // Three or more arguments. Its own frame keeps the stack buffer and
    // the cookie that guards it off the one- and two-argument paths.
    private uint EvalNeutralSpine<T>(ExprId expr, in Node node, in Node prev, ExprId head, in Node headNode, T source, uint sub)
        where T : struct, IArguments, allows ref struct
    {
        uint fn;
        Span<uint> args = stackalloc uint[32];
        int first = args.Length;
        args[--first] = node.B;
        args[--first] = prev.B;
        ref readonly Node current = ref _a[new ExprId(prev.A)];
        while (true)
        {
            if (first == 0) return source.Large(this, expr, new ExprId(node.A), sub);
            args[--first] = current.B;
            if (current.A == node.C) break;
            current = ref _a[new ExprId(current.A)];
        }
        source.VisitHead(this);
        fn = EvalConst(head, in headNode, sub);
        var key = new ValueStore.SpineHash(fn, args.Length - first);
        for (int i = first; i < args.Length; i++)
        {
            uint value = source.Read(this, args[i], sub);
            args[i] = value;
            key.Add(value);
        }
        return _store.InternSpine(fn, args[first..], key);
    }
#else
    private uint EvalNeutral(ExprId expr, in Node node, ExprId head, in Node headNode, uint env, uint sub)
    {
        uint fn;
        if (node.A == node.C)
        {
            CountTraverse();
            fn = EvalConst(head, in headNode, sub);
            return _store.MkApp1(fn, EvalArg(node.B, env, sub));
        }
        ref readonly Node prev = ref _a[new ExprId(node.A)];
        if (prev.A == node.C)
        {
            CountTraverse();
            fn = EvalConst(head, in headNode, sub);
            return _store.MkApp2(fn, EvalArg(prev.B, env, sub), EvalArg(node.B, env, sub));
        }
        ref readonly Node before = ref _a[new ExprId(prev.A)];
        if (before.A == node.C)
        {
            CountTraverse();
            fn = EvalConst(head, in headNode, sub);
            Span<uint> three = stackalloc uint[3];
            three[0] = EvalArg(before.B, env, sub);
            three[1] = EvalArg(prev.B, env, sub);
            three[2] = EvalArg(node.B, env, sub);
            return _store.MkApp(fn, three);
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
            current = ref _a[new ExprId(current.A)];
        }
        CountTraverse();
        fn = EvalConst(head, in headNode, sub);
        for (int i = first; i < args.Length; i++) args[i] = EvalArg(args[i], env, sub);
        return _store.MkApp(fn, args[first..]);
    }
#endif

    private uint EvalAppMulti(ExprId expr, ExprId fnExpr, uint envId, uint subId)
    {
        Span<ExprId> revBuf = stackalloc ExprId[32];
        revBuf[31] = _a.AppArg(expr);
        ref readonly Node fnNode = ref _a[fnExpr];
        revBuf[30] = new ExprId(fnNode.B);
        int start = 30;
        ExprId cur = new ExprId(fnNode.A);
        while (true)
        {
            ref readonly Node cn = ref _a[cur];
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

        while (pos < argCount && _store.Nodes[headVal].Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref _store.Nodes[headVal];
            ExprId lamExpr = new ExprId(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
            while (pos < argCount)
            {
                ref readonly Node ln = ref _a[lamExpr];
                if (ln.Tag != ExprKind.Lam) break;
                Burn();
                ExprId bodyExpr = new ExprId(ln.B);
                uint argVal = _a.UsesBVar0(bodyExpr)
                    ? Eval(argExprs[pos], envId, subId)
                    : ValueStore.DummyVal;
                pos++;
                curEnv = _store.EnvPush(curEnv, argVal);
                lamExpr = bodyExpr;
            }
            headVal = Eval(lamExpr, curEnv, lamSub);
        }

        if (pos == argCount) return headVal;
        int rem = argCount - pos;
        if (rem == 1) return _store.MkApp1(headVal, Eval(argExprs[pos], envId, subId));
        if (rem == 2) return _store.MkApp2(headVal, Eval(argExprs[pos], envId, subId), Eval(argExprs[pos + 1], envId, subId));
        for (int i = 0; i < rem; i++)
            argVals[i] = Eval(argExprs[pos + i], envId, subId);
        return _store.MkApp(headVal, argVals[..rem]);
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
                ref readonly Node wn = ref _a[walk];
                argExprs[i] = new ExprId(wn.B);
                walk = new ExprId(wn.A);
            }

            uint headVal = Eval(cur, envId, subId);
            int pos = 0;

            while (pos < count && _store.Nodes[headVal].Kind == ValKind.Lam)
            {
                ref readonly ValNode lam = ref _store.Nodes[headVal];
                ExprId lamExpr = new ExprId(lam.A);
                uint curEnv = lam.B;
                uint lamSub = lam.C;
                while (pos < count)
                {
                    ref readonly Node ln = ref _a[lamExpr];
                    if (ln.Tag != ExprKind.Lam) break;
                    Burn();
                    ExprId bodyExpr = new ExprId(ln.B);
                    uint argVal = _a.UsesBVar0(bodyExpr)
                        ? Eval(argExprs[pos], envId, subId)
                        : ValueStore.DummyVal;
                    pos++;
                    curEnv = _store.EnvPush(curEnv, argVal);
                    lamExpr = bodyExpr;
                }
                headVal = Eval(lamExpr, curEnv, lamSub);
            }

            if (pos == count) return headVal;
            int rem = count - pos;
            for (int i = 0; i < rem; i++)
                argVals[i] = Eval(argExprs[pos + i], envId, subId);
            return _store.MkApp(headVal, argVals[..rem]);
        }
        finally
        {
            ArrayPool<ExprId>.Shared.Return(rentedExprs);
            ArrayPool<uint>.Shared.Return(rentedVals);
        }
    }

    // ---- value application & binder instantiation ------------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint Apply1(uint fnVal, uint argVal)
    {
        ref readonly ValNode n = ref _store.Nodes[fnVal];
        if (n.Kind == ValKind.Lam)
        {
            ExprId bodyExpr = _a.BindingBody(new ExprId(n.A));
            uint lamEnv = n.B;
            uint lamSub = n.C;
            uint bound = _a.UsesBVar0(bodyExpr) ? argVal : ValueStore.DummyVal;
            return Eval(bodyExpr, _store.EnvPush(lamEnv, bound), lamSub);
        }

        return _store.MkApp1(fnVal, argVal);
    }

    private uint ApplyMany(uint fnVal, ReadOnlySpan<uint> args)
    {
        if (args.Length == 0) return fnVal;

        int pos = 0;
        while (pos < args.Length && _store.Nodes[fnVal].Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref _store.Nodes[fnVal];
            ExprId lamExpr = new ExprId(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
#if DIESIS_V4
            if (curEnv == ValueStore.EmptyEnv && args.Length - pos >= 2)
            {
                CallCode code = Call(lamExpr, args.Length - pos);
                if (code.Count >= 2)
                {
                    curEnv = BindCall(code, args[pos..]);
                    pos += code.Count;
                    fnVal = Eval(code.Body, curEnv, lamSub);
                    continue;
                }
            }
#endif
            while (pos < args.Length)
            {
                ref readonly Node ln = ref _a[lamExpr];
                if (ln.Tag != ExprKind.Lam) break;
                ExprId bodyExpr = new ExprId(ln.B);
                uint bound = _a.UsesBVar0(bodyExpr) ? args[pos] : ValueStore.DummyVal;
                pos++;
                curEnv = _store.EnvPush(curEnv, bound);
                lamExpr = bodyExpr;
            }
            fnVal = Eval(lamExpr, curEnv, lamSub);
        }

        if (pos == args.Length) return fnVal;
        int rem = args.Length - pos;
        if (rem == 1) return _store.MkApp1(fnVal, args[pos]);
        if (rem == 2) return _store.MkApp2(fnVal, args[pos], args[pos + 1]);
        return _store.MkApp(fnVal, args[pos..]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ForceLamDomain(uint lamValId)
    {
        uint cached = _store.BinderWord(lamValId);
        if (cached != 0) return cached - 1;
        return ForceLamDomainSlow(lamValId);
    }

    private uint ForceLamDomainSlow(uint lamValId)
    {
        ref readonly ValNode lam = ref _store.Nodes[lamValId];
        ExprId domExpr = _a.BindingDomain(new ExprId(lam.A));
        uint lamEnv = lam.B;
        uint lamSub = lam.C;
        uint domVal = Eval(domExpr, lamEnv, lamSub);
        _store.BinderWord(lamValId) = domVal + 1;
        return domVal;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsForallKind(ValKind k)
        => k is ValKind.Forall or ValKind.ForallConst or ValKind.ForallLam;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ForallDomain(uint forallValId)
    {
        ref readonly ValNode n = ref _store.Nodes[forallValId];
        return n.Kind == ValKind.ForallConst ? n.A : _store.BinderWord(forallValId);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool ForallUsesArg(uint forallValId)
    {
        ref readonly ValNode n = ref _store.Nodes[forallValId];
        if (n.Kind == ValKind.ForallConst) return false;
        return _a.UsesBVar0(new ExprId(n.A));
    }

    private uint InstForall(uint forallValId, uint argValId)
    {
        ref readonly ValNode n = ref _store.Nodes[forallValId];
        if (n.Kind == ValKind.ForallConst)
            return n.B;

        if (_store.TryGetInstForall(forallValId, argValId, out uint cached))
            return cached;

        uint result;
        switch (n.Kind)
        {
            case ValKind.Forall:
            {
                ExprId bodyExpr = new ExprId(n.A);
                uint bodyEnv = n.B;
                uint bodySub = n.C;
                uint bound = _a.UsesBVar0(bodyExpr) ? argValId : ValueStore.DummyVal;
                result = Eval(bodyExpr, _store.EnvPush(bodyEnv, bound), bodySub);
                break;
            }

            case ValKind.ForallLam:
            {
                ExprId bodyExpr = new ExprId(n.A);
                uint bodyEnv = n.B;
                uint bodySub = n.C;
                uint bound = _a.UsesBVar0(bodyExpr) ? argValId : ValueStore.DummyVal;
                result = Infer(bodyExpr, _store.EnvPush(bodyEnv, bound), bodySub, checkMode: false);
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

        _store.PutInstForall(forallValId, argValId, result);
        return result;
    }
}
