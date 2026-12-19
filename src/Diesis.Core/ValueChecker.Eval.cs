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
        uint loose = _a.LooseBVars(expr);
        if (loose == 0) return true;
        uint sup = _a.SupportMask(expr);
        if ((sup & ExprArena.SupportWideBit) == 0)
            return _store.EnvsAgreeOnSupport(envA, envB, sup);
        return _store.EnvsAgreeOnWideSupport(envA, envB, GetWideSupport(expr));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryEvalOpen(ExprId expr, uint envId, uint subId, out uint val)
    {
        uint sup = _a.SupportMask(expr);
        int status = _store.TryGetEvalOpenWide(expr, envId, subId, sup, out val, out uint candEnv);
        if (status == 1) return true;
        if (status == 2 && _store.EnvsAgreeOnWideSupport(envId, candEnv, GetWideSupport(expr)))
            return true;
        val = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryInferCheckOpen(ExprId expr, uint envId, uint subId, uint support, out ValueStore.InferCheckOpenSlot found)
    {
        int status = _store.TryGetInferCheckOpenWide(expr, envId, subId, support, out found);
        if (status == 1) return true;
        if (status == 2 && _store.EnvsAgreeOnWideSupport(envId, found.EnvId, GetWideSupport(expr)))
            return true;
        found = default;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryInferOnlyOpen(ExprId expr, uint envId, uint subId, uint support, out uint typeVal)
    {
        int status = _store.TryGetInferOnlyOpenWide(expr, envId, subId, support, _visibleBelow, out typeVal, out uint candEnv);
        if (status == 1) return true;
        if (status == 2 && _store.EnvsAgreeOnWideSupport(envId, candEnv, GetWideSupport(expr)))
            return true;
        typeVal = 0;
        return false;
    }

    // ---- environment trimming --------------------------------------------

    private uint TrimEnv(uint envId, ExprId expr)
    {
        if (envId == ValueStore.EmptyEnv) return ValueStore.EmptyEnv;
        uint loose = _a.LooseBVars(expr);
        if (loose == 0) return ValueStore.EmptyEnv;

        uint support = _a.SupportMask(expr);
        if ((support & ExprArena.SupportWideBit) != 0 || loose > 31)
            return TrimEnvWide(envId, expr, (int)loose, bitOffset: 0);

        return TrimEnvByMask(envId, (int)loose, support);
    }

    private uint TrimEnvForBinderBody(uint envId, ExprId bodyExpr)
    {
        if (envId == ValueStore.EmptyEnv) return ValueStore.EmptyEnv;
        uint loose = _a.LooseBVars(bodyExpr);
        if (loose <= 1) return ValueStore.EmptyEnv;

        uint bodySupport = _a.SupportMask(bodyExpr);
        uint envSupport = ((bodySupport & ~ExprArena.SupportWideBit) >> 1) | (bodySupport & ExprArena.SupportWideBit);
        uint needed = loose - 1;
        if ((envSupport & ExprArena.SupportWideBit) != 0 || needed > 31)
            return TrimEnvWide(envId, bodyExpr, (int)needed, bitOffset: 1);

        return TrimEnvByMask(envId, (int)needed, envSupport);
    }

    private uint TrimEnvByMask(uint envId, int needed, uint mask)
    {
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
                    throw new TypeCheckException($"Loose bound variable #{idx + avail} reached inference; the term is not closed.");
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
                        throw new TypeCheckException($"Loose bound variable #{idx + avail} reached inference; the term is not closed.");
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
                                throw new TypeCheckException($"Loose bound variable #{idx + k} reached inference; the term is not closed.");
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
        uint loose = _a.LooseBVars(expr);
        if (loose == 0) return ValueStore.EmptyEnv;
        if (loose > (uint)n)
            throw new TypeCheckException($"Loose bound variable #{n} reached inference; the term is not closed.");

        uint support = _a.SupportMask(expr);
        bool wide = (support & ExprArena.SupportWideBit) != 0 || loose > 31;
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
    /// Pure read-only structural pattern match: returns true only when
    /// <c>EvalRev(pattern, revEnv, subId)</c> is provably the exact same <c>ValId</c> as
    /// <paramref name="actualVal"/>, without allocating any values or probing any intern table.
    /// </summary>
    private bool MatchesValRev(uint actualVal, ExprId pattern, ReadOnlySpan<uint> revEnv, uint subId)
    {
        ref readonly Node pn = ref _a[pattern];
        switch (pn.Tag)
        {
            case ExprKind.BVar:
            {
                uint idx = pn.A;
                return idx < (uint)revEnv.Length && actualVal == revEnv[revEnv.Length - 1 - (int)idx];
            }

            case ExprKind.Sort:
            {
                ref readonly ValNode vn = ref _store.Nodes[actualVal];
                if (vn.Kind != ValKind.Sort) return false;
                LevelId mapped = EvalLevel(new LevelId((int)pn.A), subId);
                return vn.A == (uint)mapped.Value;
            }

            case ExprKind.Const:
            {
                ref readonly ValNode vn = ref _store.Nodes[actualVal];
                if (vn.Kind != ValKind.NeuConst || vn.A != pn.A) return false;
                uint srcListId = pn.B;
                if (srcListId == 0) return vn.B == ValueStore.EmptyLevelList;
                // Constants are interned, so a remembered evaluation of this node under the same
                // effective substitution is exactly the value EvalRev would build.
                uint constSub = (pn.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                if (_store.TryGetEvalConst(pattern, constSub, out uint known)) return known == actualVal;
                ReadOnlySpan<LevelId> src = _a.ConstLevels(pattern);
                ReadOnlySpan<LevelId> dst = _store.LevelListSpan(vn.B);
                if (src.Length != dst.Length) return false;
                if (subId == ValueStore.EmptySub)
                {
                    for (int i = 0; i < src.Length; i++)
                        if (src[i] != dst[i]) return false;
                    return true;
                }
                for (int i = 0; i < src.Length; i++)
                    if (EvalLevel(src[i], subId) != dst[i]) return false;
                return true;
            }

            case ExprKind.App:
            {
                ref readonly ValNode vn = ref _store.Nodes[actualVal];
                if (vn.Kind != ValKind.NeuApp) return false;
                int spineStart = (int)vn.B;
                int pos = (int)vn.C;
                ExprId walk = pattern;
                while (true)
                {
                    ref readonly Node wn = ref _a[walk];
                    if (wn.Tag != ExprKind.App) break;
                    if (pos == 0) return false;
                    pos--;
                    if (!MatchesValRev(_store.SpinePool[spineStart + pos], new ExprId(wn.B), revEnv, subId))
                        return false;
                    walk = new ExprId(wn.A);
                }
                if (pos != 0) return false;
                return MatchesValRev(vn.A, walk, revEnv, subId);
            }

            case ExprKind.Proj:
            {
                ref readonly ValNode vn = ref _store.Nodes[actualVal];
                if (vn.Kind != ValKind.NeuProj || vn.A != pn.A || vn.B != pn.B) return false;
                return MatchesValRev(vn.C, new ExprId(pn.C), revEnv, subId);
            }

            case ExprKind.ForallE:
            {
                ref readonly ValNode vn = ref _store.Nodes[actualVal];
                if (vn.Kind != ValKind.ForallConst) return false;
                ExprId bodyExpr = new ExprId(pn.B);
                if (_a.LooseBVars(bodyExpr) != 0) return false;
                return MatchesValRev(vn.A, new ExprId(pn.A), revEnv, subId)
                    && MatchesValRev(vn.B, bodyExpr, ReadOnlySpan<uint>.Empty, subId);
            }

            default:
                return false;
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
        }
        return ep;
    }

    /// <summary>
    /// Fast evaluation against a reversed stack argument slice (<c>revEnv[revEnv.Length - 1 - k] == BVar(k)</c>)
    /// without allocating any <see cref="EnvNode"/> for leaves, applications, or projections,
    /// using an L1-resident memo stamped by <paramref name="revEpoch"/> to preserve DAG sharing.
    /// </summary>
    private uint EvalRev(ExprId expr, ReadOnlySpan<uint> revEnv, uint subId, uint revEpoch)
    {
        CountTraverse();
        ref readonly Node node = ref _a[expr];
        if (node.LooseBVars == 0)
            return Eval(expr, ValueStore.EmptyEnv, subId);

        switch (node.Tag)
        {
            case ExprKind.BVar:
            {
                uint idx = node.A;
                if (idx >= (uint)revEnv.Length)
                    throw new TypeCheckException($"Loose bound variable #{idx} reached inference; the term is not closed.");
                return revEnv[revEnv.Length - 1 - (int)idx];
            }

            case ExprKind.App:
            {
                uint rLen = (uint)revEnv.Length;
                int slot = unchecked((int)(((expr.Value * 0x9E3779B1u) ^ (rLen * 0x85EBCA77u)) & RevMemoMask));
                ref RevMemoSlot ms = ref _revMemo[slot];
                if (ms.Epoch == revEpoch && ms.ExprId == expr.Value && ms.Len == rLen)
                    return ms.Val;

                ExprId fnExpr = new ExprId(node.A);
                uint res;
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
                return res;
            }

            case ExprKind.Proj:
            {
                uint rLen = (uint)revEnv.Length;
                int slot = unchecked((int)(((expr.Value * 0x9E3779B1u) ^ (rLen * 0x85EBCA77u)) & RevMemoMask));
                ref RevMemoSlot ms = ref _revMemo[slot];
                if (ms.Epoch == revEpoch && ms.ExprId == expr.Value && ms.Len == rLen)
                    return ms.Val;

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
        Span<uint> argVals = stackalloc uint[argCount];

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

    private uint Eval(ExprId expr, uint envId, uint subId)
    {
        CountTraverse();
        ref readonly Node node = ref _a[expr];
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
                uint trimmed = TrimEnv(envId, expr);
                uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                return _store.MkLam(expr, trimmed, effSub, (node.Flags & NamesVariable) != 0);
            }

            default:
                return EvalCompound(expr, envId, subId);
        }
    }

    private uint EvalCompound(ExprId expr, uint envId, uint subId)
    {
        if (++_evalDepth > 256)
        {
            if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            {
                _evalDepth--;
                if (_earlyDeadline != long.MaxValue) throw EarlyAbandoned.Instance;
                throw new BudgetExceededException(
                    "The type checker ran out of stack space: the recursion is too deep for this thread.");
            }
        }
        try
        {
            while (true)
            {
                ref readonly Node node = ref _a[expr];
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
                        uint trimmed = TrimEnv(envId, expr);
                        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                        return _store.MkLam(expr, trimmed, effSub, (node.Flags & NamesVariable) != 0);
                    }

                    case ExprKind.ForallE:
                    {
                        bool closed = node.LooseBVars == 0;
                        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                        if (closed)
                        {
                            if (_store.TryGetEvalClosed(expr, effSub, out uint cached)) return cached;
                        }
                        else if (TryEvalOpen(expr, envId, effSub, out uint cachedOpen))
                        {
                            return cachedOpen;
                        }

                        uint domVal = Eval(new ExprId(node.A), envId, subId);
                        ExprId bodyExpr = new ExprId(node.B);
                        uint result;
                        if (!_a.UsesBVar0(bodyExpr))
                        {
                            uint codVal = Eval(bodyExpr, _store.EnvPush(envId, ValueStore.DummyVal), subId);
                            result = _store.MkForallConst(domVal, codVal);
                        }
                        else
                        {
                            uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
                            uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                            result = _store.MkForall(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
                        }

                        if (closed) _store.PutEvalClosed(expr, effSub, result);
                        else _store.PutEvalOpen(expr, envId, effSub, result);
                        return result;
                    }

                    case ExprKind.LetE:
                    {
                        ExprId bodyExpr = new ExprId(node.C);
                        uint val = _a.UsesBVar0(bodyExpr) ? Eval(new ExprId(node.B), envId, subId) : ValueStore.DummyVal;
                        envId = _store.EnvPush(envId, val);
                        expr = bodyExpr;
                        continue;
                    }

                    case ExprKind.Proj:
                    {
                        bool closed = node.LooseBVars == 0;
                        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
                        if (closed)
                        {
                            if (_store.TryGetEvalClosed(expr, effSub, out uint cached)) return cached;
                        }
                        else if (TryEvalOpen(expr, envId, effSub, out uint cachedOpen))
                        {
                            return cachedOpen;
                        }

                        uint target = Eval(new ExprId(node.C), envId, subId);
                        uint res = _store.MkProj(new NameId((int)node.A), node.B, target);
                        if (closed) _store.PutEvalClosed(expr, effSub, res);
                        else _store.PutEvalOpen(expr, envId, effSub, res);
                        return res;
                    }

                    case ExprKind.App:
                        return EvalApp(expr, envId, subId);

                    default:
                        throw new TypeCheckException($"Cannot evaluate expression kind {node.Tag}.");
                }
            }
        }
        finally
        {
            _evalDepth--;
        }
    }

    private uint EvalApp(ExprId expr, uint envId, uint subId)
    {
        ref readonly Node rootNode = ref _a[expr];
        bool closed = rootNode.LooseBVars == 0;
        uint effSub = (rootNode.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if (closed)
        {
            if (_store.TryGetEvalClosed(expr, effSub, out uint cached)) return cached;
        }
        else if (TryEvalOpen(expr, envId, effSub, out uint cachedOpen))
        {
            return cachedOpen;
        }

        ExprId head = new ExprId(rootNode.C);
        ref readonly Node headNode = ref _a[head];
        uint result;
        if (headNode.Tag == ExprKind.Const)
        {
            result = EvalNeutral(expr, in rootNode, head, in headNode, envId, subId);
        }
        else
        {
            result = EvalOtherHead(expr, in rootNode, envId, subId);
        }

        if (closed) _store.PutEvalClosed(expr, effSub, result);
        else _store.PutEvalOpen(expr, envId, effSub, result);
        return result;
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

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalArg(uint raw, uint env, uint sub)
    {
        ExprId expr = new ExprId(raw);
        ref readonly Node n = ref _a[expr];
        if (n.Tag != ExprKind.BVar) return Eval(expr, env, sub);
        CountTraverse();
        return _store.EnvLookup(env, n.A);
    }

    // A constant evaluates to a neutral head even when it has a definition.
    // Its arguments all run, left to right. Reuse their slots for the values.
    // On overflow fall back before charging any head or argument traversal.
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
        Span<uint> args = stackalloc uint[32];
        int first = args.Length;
        ref readonly Node current = ref node;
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
        Span<uint> argVals = stackalloc uint[argCount];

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
        uint cached = _store.Nodes[lamValId].D;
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
        _store.Nodes[lamValId].D = domVal + 1;
        return domVal;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsForallKind(ValKind k)
        => k is ValKind.Forall or ValKind.ForallConst or ValKind.ForallLam;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ForallDomain(uint forallValId)
    {
        ref readonly ValNode n = ref _store.Nodes[forallValId];
        return n.Kind == ValKind.ForallConst ? n.A : n.D;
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
                throw new InvalidOperationException($"Expected a Forall value, found {n.Kind}.");
        }

        _store.PutInstForall(forallValId, argValId, result);
        return result;
    }
}
