// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text;

namespace Diesis;

internal sealed partial class ValueChecker
{
    // ---- weak head normal form -------------------------------------------

#if DIESIS_V5
    private const int ClosedScratchSwitchSteps = 8_192;
#else
    private const int ClosedScratchSwitchSteps = 1_024;
#endif
    private const int NestedScratchSwitchSteps = 32_768;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int ScratchSwitchSteps()
        => _scratchDepth == 0
            ? ClosedScratchSwitchSteps
            : NestedScratchSwitchSteps << Math.Min((_scratchDepth - 1) * 2, 8);

#if DIESIS_V5
    // Fused cheap WhnfCore + DeltaTarget: performs one Nodes lookup and one
    // FindConstant lookup instead of calling ReduceCoreValue then DeltaTarget.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint WhnfCoreCheapAndDelta(uint val, out ConstantInfo? delta, ConstantInfo? headInfo = null)
    {
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref ValNode node = ref Unsafe.Add(ref nodesRef, (nuint)val);
        ValKind k = node.Kind;
        if (k == ValKind.NeuApp)
        {
            uint known = node.Memo.WhnfCorePlus1;
            if (known != 0)
            {
                uint r = known - 1;
                // A reduced application may have a different head. Reuse
                // the visible declaration only for the original value.
                delta = r == val && headInfo is not null
                    ? headInfo.IsDeltaCandidate && _store.LevelListLen[_store.Nodes[node.A].B] == headInfo.LevelParams.Length
                        ? headInfo : null
                    : DeltaTarget(r);
                return r;
            }
            ref readonly ValNode head = ref Unsafe.Add(ref nodesRef, (nuint)node.A);
            if (head.Kind == ValKind.NeuConst)
            {
                ConstantInfo? info = headInfo ?? FindConstant(new NameId((int)head.A));
                if (info is null || info.Kind is not (ConstantKind.Recursor or ConstantKind.Quot))
                {
                    if (!_absentRead) node.Memo.WhnfCorePlus1 = val + 1;
                    delta = info is not null && info.IsDeltaCandidate
                        && Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.LevelListLen), (nint)head.B) == info.LevelParams.Length
                        ? info : null;
                    return val;
                }
                uint r = ReduceCoreLoop(val, cheapProj: true, info);
                delta = DeltaTarget(r);
                return r;
            }
            if (head.Kind != ValKind.NeuProj)
            {
                if (!_absentRead) node.Memo.WhnfCorePlus1 = val + 1;
                delta = null;
                return val;
            }
            uint rp = ReduceCoreLoop(val, cheapProj: true, null);
            delta = DeltaTarget(rp);
            return rp;
        }
        if (k == ValKind.NeuConst)
        {
            ConstantInfo? info = headInfo ?? FindConstant(new NameId((int)node.A));
            delta = info is not null && info.IsDeltaCandidate
                && Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.LevelListLen), (nint)node.B) == info.LevelParams.Length
                ? info : null;
            return val;
        }
        if (k == ValKind.NeuProj)
        {
            uint known = node.Memo.WhnfCorePlus1;
            uint r = known != 0 ? known - 1 : ReduceCoreLoop(val, cheapProj: true, null);
            delta = DeltaTarget(r);
            return r;
        }
        delta = null;
        return val;
    }
#endif

    // Evaluation has already contracted beta and let redexes. Only
    // applications and projections have a rule in TryWhnfCoreStep.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint WhnfCore(uint val, bool cheapProj = false)
    {
#if DIESIS_V5
        // The memo shares the node's record. Index the store once.
        ref readonly ValNode node = ref Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)val);
        if (node.Kind is not (ValKind.NeuApp or ValKind.NeuProj))
            return val;
        uint known = node.Memo.WhnfCorePlus1;
        if (known != 0) return known - 1;
#else
        if (_store.Nodes[val].Kind is not (ValKind.NeuApp or ValKind.NeuProj))
            return val;
#endif
        return ReduceCoreValue(val, cheapProj);
    }

    private uint ReduceCoreValue(uint val, bool cheapProj)
    {
#if !DIESIS_V5
        uint cached = _store.Memos[val].WhnfCorePlus1;
        if (cached != 0) return cached - 1;
        uint cur = val;
        bool usedCheapProj = false;
        bool isClosed = !_store.IsOpen(val);
        int switchSteps = ScratchSwitchSteps();
        int startGen = _scratchGen;
        long startFuel = _fuelBurned;
        while (true)
        {
            if (isClosed)
            {
                if (_scratchGen != startGen)
                {
                    startGen = _scratchGen;
                    startFuel = _fuelBurned;
                }
                else if ((_fuelBurned - startFuel) >= switchSteps)
                {
                    cur = ReduceClosedInScratch(cur, includeDelta: false, cheapProj, out bool scratchCheapProj);
                    if (scratchCheapProj) usedCheapProj = true;
                    break;
                }
            }

            if (!TryWhnfCoreStep(cur, cheapProj, out uint next, ref usedCheapProj))
                break;

            cur = next;
        }

        if (!usedCheapProj && !_absentRead)
        {
            _store.Memos[val].WhnfCorePlus1 = cur + 1;
            _store.Memos[cur].WhnfCorePlus1 = cur + 1;
        }
        return cur;
#else
        // Evaluation has already consumed all beta redexes. An ordinary
        // constant application cannot take a core step. Only eliminators
        // and projection heads need the reduction loop and scratch logic.
        ConstantInfo? firstHeadInfo = null;
        ref ValNode nodesRef = ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref ValNode app = ref Unsafe.Add(ref nodesRef, (nuint)val);
        if (app.Kind == ValKind.NeuApp)
        {
            ref readonly ValNode head = ref Unsafe.Add(ref nodesRef, (nuint)app.A);
            if (head.Kind == ValKind.NeuConst)
            {
                firstHeadInfo = FindConstant(new NameId((int)head.A));
                if (firstHeadInfo is null || firstHeadInfo.Kind is not (ConstantKind.Recursor or ConstantKind.Quot))
                {
                    if (!_absentRead) app.Memo.WhnfCorePlus1 = val + 1;
                    return val;
                }
            }
            else if (head.Kind != ValKind.NeuProj)
            {
                if (!_absentRead) app.Memo.WhnfCorePlus1 = val + 1;
                return val;
            }
        }
        return ReduceCoreLoop(val, cheapProj, firstHeadInfo);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ReduceCoreLoop(uint val, bool cheapProj, ConstantInfo? firstHeadInfo)
    {
        uint cur = val;
        bool usedCheapProj = false;
        bool isClosed = !_store.IsOpen(val);
        int switchSteps = ScratchSwitchSteps();
        int startGen = _scratchGen;
        long startFuel = _fuelBurned;
        while (true)
        {
            if (cur != val)
            {
                uint curCached = Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)cur).Memo.WhnfCorePlus1;
                if (curCached != 0)
                {
                    cur = curCached - 1;
                    break;
                }
            }
            if (isClosed)
            {
                if (_scratchGen != startGen)
                {
                    startGen = _scratchGen;
                    startFuel = _fuelBurned;
                }
                else if ((_fuelBurned - startFuel) >= switchSteps)
                {
                    cur = ReduceClosedInScratch(cur, includeDelta: false, cheapProj, out bool scratchCheapProj);
                    if (scratchCheapProj) usedCheapProj = true;
                    break;
                }
            }

            if (!TryWhnfCoreStep(cur, cheapProj, out uint next, ref usedCheapProj, firstHeadInfo))
                break;
            firstHeadInfo = null;

            cur = next;
        }

        if (!usedCheapProj && !_absentRead)
        {
            ref ValNode nodesRef = ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes);
            Unsafe.Add(ref nodesRef, (nuint)val).Memo.WhnfCorePlus1 = cur + 1;
            Unsafe.Add(ref nodesRef, (nuint)cur).Memo.WhnfCorePlus1 = cur + 1;
        }
        return cur;
#endif
    }

    // Full reduction can also unfold a bare constant. Arithmetic rules
    // only apply to applications.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint Whnf(uint val)
    {
#if DIESIS_V5
        ref readonly ValNode node = ref Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)val);
        if (node.Kind is not (ValKind.NeuConst or ValKind.NeuApp or ValKind.NeuProj))
            return val;
        uint known = node.Memo.WhnfPlus1;
        if (known != 0) return known - 1;
#else
        if (_store.Nodes[val].Kind is not (ValKind.NeuConst or ValKind.NeuApp or ValKind.NeuProj))
            return val;
#endif
        return ReduceValue(val);
    }

    private uint ReduceValue(uint val)
    {
#if !DIESIS_V5
        uint cached = _store.Memos[val].WhnfPlus1;
        if (cached != 0) return cached - 1;
#endif

#if DIESIS_V5
        // Every value the reduction passes through has the same weak head
        // normal form as the start. Remember them all with it, so a later
        // chain that joins this one anywhere stops at the junction.
        int chainBase = _chainTop;
        try
        {
            return ReduceChain(val, chainBase);
        }
        finally
        {
            _chainTop = chainBase;
        }
    }

    private uint ReduceChain(uint val, int chainBase)
    {
        int chainEnd = chainBase;
#endif
        uint cur = val;
#if DIESIS_V5
        bool isOpen = _store.IsOpen(val);
        int switchSteps = isOpen ? 0 : ScratchSwitchSteps();
        int startGen = isOpen ? 0 : _scratchGen;
        long startFuel = isOpen ? 0 : _fuelBurned;
        while (true)
        {
            uint curCached = _store.Memos[cur].WhnfPlus1;
            if (curCached != 0)
            {
                cur = curCached - 1;
                break;
            }

            if (!isOpen)
            {
                if (_scratchGen != startGen)
                {
                    startGen = _scratchGen;
                    startFuel = _fuelBurned;
                }
                else if ((_fuelBurned - startFuel) >= switchSteps)
                {
                    cur = ReduceClosedInScratch(cur, includeDelta: true, cheapProj: false, out _);
                    break;
                }
            }

            if (!TryWhnfStep(cur, out uint next))
                break;

            NoteChain(ref chainEnd, cur, val);
            cur = next;
        }
#else
        if (_store.IsOpen(val))
        {
            while (true)
            {
                uint core = WhnfCore(cur, cheapProj: false);
                cur = core;
                uint curCached = _store.Memos[cur].WhnfPlus1;
                if (curCached != 0)
                {
                    cur = curCached - 1;
                    break;
                }

                if (!TryReduceNatOp(cur, out uint next)
                    && !TryUnfoldHead(cur, out next))
                    break;

                cur = next;
            }
        }
        else
        {
            int switchSteps = ScratchSwitchSteps();
            int startGen = _scratchGen;
            long startFuel = _fuelBurned;
            bool unusedCheap = false;
            while (true)
            {
                uint curCached = _store.Memos[cur].WhnfPlus1;
                if (curCached != 0)
                {
                    cur = curCached - 1;
                    break;
                }

                if (_scratchGen != startGen)
                {
                    startGen = _scratchGen;
                    startFuel = _fuelBurned;
                }
                else if ((_fuelBurned - startFuel) >= switchSteps)
                {
                    cur = ReduceClosedInScratch(cur, includeDelta: true, cheapProj: false, out _);
                    break;
                }

                if (!TryWhnfCoreStep(cur, cheapProj: false, out uint next, ref unusedCheap)
                    && !TryReduceNatOp(cur, out next)
                    && !TryUnfoldHead(cur, out next))
                    break;

                cur = next;
            }
        }
#endif

        if (!_absentRead)
        {
            _store.Memos[val].WhnfPlus1 = cur + 1;
            _store.Memos[cur].WhnfPlus1 = cur + 1;
#if DIESIS_V5
            uint[] chain = _chain;
            for (int i = chainBase; i < chainEnd; i++)
                _store.Memos[chain[i]].WhnfPlus1 = cur + 1;
#endif
        }
        return cur;
    }

#if DIESIS_V5
    // Unified single-lookup full WHNF step: reads ValNode and ConstantInfo once
    // and dispatches directly by ConstantKind, exiting stuck constructors,
    // inductives, axioms, opaques and locals without redundant table lookups.
    private bool TryWhnfStep(uint cur, out uint next)
    {
        Burn();
        ref ValNode nodesRef = ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref ValNode n = ref Unsafe.Add(ref nodesRef, (nuint)cur);
        if (n.Kind != ValKind.NeuApp) return TryWhnfStepOther(cur, out next);

        uint head = n.A;
        int spineStart = (int)n.B;
        int spineLen = (int)n.C;
        ref readonly ValNode hn = ref Unsafe.Add(ref nodesRef, (nuint)head);

        if (hn.Kind == ValKind.NeuConst)
        {
            NameId name = new((int)hn.A);
            ConstantInfo? info = FindConstant(name);
            if (info is null) { next = cur; return false; }

            // Tested first: most steps unfold a definition.
            if (info.Kind is ConstantKind.Definition or ConstantKind.Theorem)
            {
                if (_nat is not null && spineLen == 2 && IsAcceleratedNatOp(name)
                    && ReduceBinary(name, spineStart, out next))
                    return true;
                uint delta = n.Memo.DeltaOrDomain;
                if (delta == 1) { next = cur; return false; }
                if (MayReduceCasesFull(info)
                    && TryReduceCasesWithInfo(cur, head, info, hn.B, spineStart, spineLen, out next))
                    return true;
                if (delta >= 2)
                {
                    next = delta - 2;
                    return true;
                }
                if (!info.IsDeltaCandidate || _store.LevelListLen[hn.B] != info.LevelParams.Length)
                {
                    if (!_absentRead) n.Memo.DeltaOrDomain = 1;
                    next = cur;
                    return false;
                }
                ExprId defRoot = info.Value!.Value;
                if (_a[defRoot].Tag == ExprKind.Lam)
                {
                    if (TryProjectArgument(info, spineStart, spineLen, fuseFull: true, out next, out bool skipDeltaMemo))
                    {
                        if (!skipDeltaMemo && !_absentRead)
                            Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)cur).Memo.DeltaOrDomain = next + 2;
                        return true;
                    }
                    if (TryUnfoldIntoCases(info, defRoot, hn.B, spineStart, spineLen, out next))
                        return true;
                }
                next = UnfoldVisible(cur, info, hn.B, spineStart, spineLen, tryProj: false);
                return true;
            }

            switch (info.Kind)
            {
                case ConstantKind.Constructor:
                    if (_nat is not null && spineLen == 1 && name == _nat.Succ
                        && ReduceSuccessor(spineStart, out next))
                        return true;
                    next = cur;
                    return false;

                case ConstantKind.Recursor:
                {
                    uint wc = n.Memo.WhnfCorePlus1;
                    if (wc != 0)
                    {
                        if (wc - 1 == cur) { next = cur; return false; }
                        next = wc - 1;
                        return true;
                    }
                    RecursorMeta? rec = _owner.FindRecursor(name);
                    if (rec is not null && spineLen >= rec.Arity
                        && TryReduceRec(head, spineStart, spineLen, rec, out next, info))
                        return true;
                    if (!_absentRead)
                        Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)cur).Memo.WhnfCorePlus1 = cur + 1;
                    next = cur;
                    return false;
                }

                case ConstantKind.Quot:
                {
                    uint wc = n.Memo.WhnfCorePlus1;
                    if (wc != 0)
                    {
                        if (wc - 1 == cur) { next = cur; return false; }
                        next = wc - 1;
                        return true;
                    }
                    (int major, int fn) = VisibleQuotPositions(name);
                    if (major >= 0 && spineLen > major
                        && TryReduceQuot(major, fn, spineStart, spineLen, out next))
                        return true;
                    if (!_absentRead)
                        Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)cur).Memo.WhnfCorePlus1 = cur + 1;
                    next = cur;
                    return false;
                }

                default:
                    next = cur;
                    return false;
            }
        }

        if (hn.Kind == ValKind.NeuProj)
        {
            uint wc = n.Memo.WhnfCorePlus1;
            if (wc != 0)
            {
                if (wc - 1 == cur) { next = cur; return false; }
                next = wc - 1;
                return true;
            }
            uint headRed = WhnfCore(head, cheapProj: false);
            if (headRed != head)
            {
                next = ApplySpineFromPool(headRed, spineStart, spineLen);
                return true;
            }
            if (!_absentRead)
                Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)cur).Memo.WhnfCorePlus1 = cur + 1;
        }

        next = cur;
        return false;
    }

    // Anything but an application. The switch and what it calls stay out of the way of the step above.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryWhnfStepOther(uint cur, out uint next)
    {
        ref ValNode n = ref _store.Nodes[cur];
        switch (n.Kind)
        {
            case ValKind.NeuConst:
            {
                uint delta = n.Memo.DeltaOrDomain;
                if (delta != 0)
                {
                    if (delta == 1) { next = cur; return false; }
                    next = delta - 2;
                    return true;
                }
                ConstantInfo? info = FindConstant(new NameId((int)n.A));
                if (info is null || !info.IsDeltaCandidate || _store.LevelListLen[n.B] != info.LevelParams.Length)
                {
                    if (!_absentRead) n.Memo.DeltaOrDomain = 1;
                    next = cur;
                    return false;
                }
                next = UnfoldVisible(cur, info, n.B, 0, 0, tryProj: false);
                return true;
            }

            case ValKind.NeuProj:
            {
                uint wc = n.Memo.WhnfCorePlus1;
                if (wc != 0)
                {
                    if (wc - 1 == cur) { next = cur; return false; }
                    next = wc - 1;
                    return true;
                }
                NameId structName = new((int)n.A);
                uint fieldIdx = n.B;
                uint target = n.C;
                if (ReadField(target, structName, fieldIdx, out next))
                    return true;
                if (!_absentRead)
                    Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)cur).Memo.WhnfCorePlus1 = cur + 1;
                next = cur;
                return false;
            }

            default:
                next = cur;
                return false;
        }
    }
#endif

#if DIESIS_V5
    // Intermediate values of the reductions in progress, innermost last.
    // Each frame owns the entries from its base to its own end. A nested
    // reduction restores the top even when a speculative check unwinds.
    // A full buffer only stops caching. Reduction still runs to completion.
    private readonly uint[] _chain = new uint[4096];
    private int _chainTop;

    internal int ChainDepthForTesting => _chainTop;
    internal int ChainCapacityForTesting => _chain.Length;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void NoteChain(ref int end, uint value, uint start)
    {
        uint[] chain = _chain;
        if (value == start || (uint)end >= (uint)chain.Length) return;
        chain[end++] = value;
        _chainTop = end;
    }
#endif

#if DIESIS_V5
    private bool TryWhnfCoreStep(uint cur, bool cheapProj, out uint next, ref bool usedCheapProj, ConstantInfo? knownHeadInfo = null)
#else
    private bool TryWhnfCoreStep(uint cur, bool cheapProj, out uint next, ref bool usedCheapProj)
#endif
    {
        Burn();
        ref readonly ValNode n = ref _store.Nodes[cur];
        switch (n.Kind)
        {
            case ValKind.NeuProj:
            {
                NameId structName = new NameId((int)n.A);
                uint fieldIdx = n.B;
                uint target = n.C;
#if DIESIS_V5
                if (!cheapProj)
                {
                    if (ReadField(target, structName, fieldIdx, out next)) return true;
                    next = cur;
                    return false;
                }
#elif DIESIS_V3
                if (!cheapProj && TryProjectDefinition(target, structName, fieldIdx, out next))
                    return true;
#endif
                uint targetRed = cheapProj ? WhnfCore(target, cheapProj: true) : Whnf(target);
                if (TryConstructorField(targetRed, structName, fieldIdx, out uint fieldVal))
                {
                    next = fieldVal;
                    return true;
                }
                if (cheapProj) usedCheapProj = true;
                next = cur;
                return false;
            }

            case ValKind.NeuApp:
            {
                uint head = n.A;
                int spineStart = (int)n.B;
                int spineLen = (int)n.C;
                ValKind hk = _store.Nodes[head].Kind;

                if (hk == ValKind.NeuProj)
                {
                    uint headRed = WhnfCore(head, cheapProj);
                    if (headRed != head)
                    {
                        next = ApplySpineFromPool(headRed, spineStart, spineLen);
                        return true;
                    }
                    if (cheapProj) usedCheapProj = true;
                    next = cur;
                    return false;
                }

                if (hk == ValKind.NeuConst)
                {
#if DIESIS_V5
                    // Single visibility lookup dispatching directly on ConstantKind.
                    NameId name = new((int)_store.Nodes[head].A);
                    ConstantInfo? info = knownHeadInfo ?? FindConstant(name);
                    if (info is not null)
                    {
                        if (info.Kind == ConstantKind.Recursor)
                        {
                            RecursorMeta? rec = _owner.FindRecursor(name);
                            if (rec is not null && spineLen >= rec.Arity
                                && TryReduceRec(head, spineStart, spineLen, rec, out uint recRed, info))
                            {
                                next = recRed;
                                return true;
                            }
                        }
                        else if (info.Kind == ConstantKind.Quot)
                        {
                            (int major, int fn) = VisibleQuotPositions(name);
                            if (major >= 0 && spineLen > major
                                && TryReduceQuot(major, fn, spineStart, spineLen, out uint quotRed))
                            {
                                next = quotRed;
                                return true;
                            }
                        }
                    }
#else
                    if (TryReduceRec(head, spineStart, spineLen, out uint recRed))
                    {
                        next = recRed;
                        return true;
                    }

                    if (TryReduceQuot(head, spineStart, spineLen, out uint quotRed))
                    {
                        next = quotRed;
                        return true;
                    }
#endif
                }

                next = cur;
                return false;
            }

            default:
                next = cur;
                return false;
        }
    }

    /// <summary>
    /// Continues a long closed reduction entirely inside the value kernel using a pair of compact
    /// scratch <see cref="ValueStore"/> spaces. Whenever the active scratch space reaches four
    /// times its post-compaction live set (minimum 131,072 nodes), the single live root <c>sCur</c>
    /// is copied into the other scratch space (collapsing already-reduced sub-values to their
    /// cached WHNF) and a reset reclaims the old store by clearing value slots and advancing epochs.
    /// Triggering depends solely on the closed term's own reduction step count (never on session
    /// store size, retention budget, thread count, or declaration order).
    /// </summary>
    private uint ReduceClosedInScratch(uint rootVal, bool includeDelta, bool cheapProj, out bool usedCheapProj)
    {
        usedCheapProj = false;
        ValueStore scratchA = RentScratchStore();
        ValueStore scratchB = RentScratchStore();

        ValueStore mainStore = _store;
        uint savedDepth = _depth;
        uint savedProp = _propValPlus1;
        uint savedNat = _natConstValPlus1;
        uint savedStr = _stringConstValPlus1;
        uint savedTrue = _boolTrueValPlus1;
        uint savedFalse = _boolFalseValPlus1;
        uint savedZero = _natZeroValPlus1;
        uint savedSucc = _natSuccValPlus1;

        try
        {
            _scratchDepth++;
            uint sCur = CopyClosedValue(mainStore, scratchA, rootVal, followWhnf: includeDelta);
            _store = scratchA;
            _depth = 0;
            ClearStoreValCaches();

            int compactAtVal = Math.Max(131_072, Math.Max(_store.ValueCount, _store.EnvCount) * 4);
            int compactAtPool = Math.Max(262_144, Math.Max(_store.SpinePoolCount, _store.EnvPoolCount) * 4);
            while (true)
            {
                if (_store.ValueCount >= compactAtVal
                    || _store.EnvCount >= compactAtVal
                    || _store.SpinePoolCount >= compactAtPool
                    || _store.EnvPoolCount >= compactAtPool)
                {
                    ValueStore nextSpace = ReferenceEquals(_store, scratchA) ? scratchB : scratchA;
                    nextSpace.ResetForCompaction();
                    sCur = CopyClosedValue(_store, nextSpace, sCur, followWhnf: includeDelta);
                    _store.ResetForCompaction();
                    _store = nextSpace;
                    ClearStoreValCaches();
                    compactAtVal = Math.Max(131_072, Math.Max(_store.ValueCount, _store.EnvCount) * 4);
                    compactAtPool = Math.Max(262_144, Math.Max(_store.SpinePoolCount, _store.EnvPoolCount) * 4);
                }

                if (includeDelta)
                {
                    uint curCached = _store.Memos[sCur].WhnfPlus1;
                    if (curCached != 0)
                    {
                        sCur = curCached - 1;
                        break;
                    }
#if DIESIS_V5
                    if (TryWhnfStep(sCur, out uint stepNext))
                    {
                        sCur = stepNext;
                        continue;
                    }
                    break;
#endif
                }

                if (TryWhnfCoreStep(sCur, cheapProj, out uint coreNext, ref usedCheapProj))
                {
                    sCur = coreNext;
                    continue;
                }

                if (!includeDelta)
                    break;

#if !DIESIS_V5
                if (TryReduceNatOp(sCur, out uint natRed))
                {
                    sCur = natRed;
                    continue;
                }

                if (TryUnfoldHead(sCur, out uint unfolded))
                {
                    sCur = unfolded;
                    continue;
                }
#endif

                break;
            }

            ValueStore finalSpace = _store;
            _store = mainStore;
            return CopyClosedValue(finalSpace, mainStore, sCur, followWhnf: includeDelta);
        }
        finally
        {
            _scratchGen++;
            _scratchDepth--;
            _store = mainStore;
            _depth = savedDepth;
            _propValPlus1 = savedProp;
            _natConstValPlus1 = savedNat;
            _stringConstValPlus1 = savedStr;
            _boolTrueValPlus1 = savedTrue;
            _boolFalseValPlus1 = savedFalse;
            _natZeroValPlus1 = savedZero;
            _natSuccValPlus1 = savedSucc;
            NextRevEpoch();

            ReturnScratchStore(scratchA);
            ReturnScratchStore(scratchB);
        }
    }

    private ValueStore RentScratchStore()
    {
        if (_scratchPool.TryPop(out ValueStore? store))
        {
            store.ResetForCompaction();
            return store;
        }
        return new ValueStore(initialCapacity: 2_048, maxValues: _maxValues, cacheShift: _scratchDepth == 0 ? 1 : 3);
    }

    private void ReturnScratchStore(ValueStore store)
    {
        if (_scratchPool.Count < 4)
        {
            store.ResetForCompaction();
            _scratchPool.Push(store);
        }
    }

    private void ClearStoreValCaches()
    {
        _propValPlus1 = 0;
        _natConstValPlus1 = 0;
        _stringConstValPlus1 = 0;
        _boolTrueValPlus1 = 0;
        _boolFalseValPlus1 = 0;
        _natZeroValPlus1 = 0;
        _natSuccValPlus1 = 0;
        NextRevEpoch();
    }

    private uint CopyClosedValue(ValueStore src, ValueStore dst, uint rootVal, bool followWhnf)
    {
        _copyValMemo.Clear();
        _copyHeadMemo.Clear();
        _copyEnvMemo.Clear();
        _copyEnvPushStack.Clear();
        try
        {
            return CopyClosedValCore(src, dst, rootVal, followWhnf);
        }
        finally
        {
            _copyValMemo.Clear();
            _copyHeadMemo.Clear();
            _copyEnvMemo.Clear();
            _copyEnvPushStack.Clear();
        }
    }

    /// <summary>
    /// Copies a closed value from one store to another, replacing each value met on the way
    /// by the reduct the source store remembers for it.
    /// </summary>
    /// <remarks>
    /// The head of an application (<paramref name="asHead"/>) is the one place a value is not
    /// replaced by its reduct, only copied. An application is built without reducing it, and
    /// no rule looks at an application whose head is a function or another application: with
    /// the head <c>f</c> replaced by the function it unfolds to, <c>f a</c> became a redex
    /// that stayed one for good, was remembered as the weak head normal form of the term
    /// reduced, and a valid declaration was refused or not according to whether an earlier
    /// declaration of the session had unfolded <c>f</c>. Copied as it is, the head is reduced
    /// by the rules that reduce it everywhere else. The two kinds of copy of one value differ,
    /// so each has its own memo.
    /// </remarks>
    private uint CopyClosedValCore(ValueStore src, ValueStore dst, uint valId, bool followWhnf, bool asHead = false)
    {
        if (valId == ValueStore.DummyVal) return ValueStore.DummyVal;
        Dictionary<uint, uint> memo = asHead ? _copyHeadMemo : _copyValMemo;
        if (memo.TryGetValue(valId, out uint mapped)) return mapped;

        if (asHead)
        {
            // Copied as it is, and reduced where it stands by the rules for a head.
        }
        else if (followWhnf)
        {
            uint whnf = src.Memos[valId].WhnfPlus1;
            if (whnf != 0 && whnf - 1 != valId)
            {
                uint target = CopyClosedValCore(src, dst, whnf - 1, followWhnf: true);
                _copyValMemo[valId] = target;
                return target;
            }
        }
        else
        {
            uint whnfCore = src.Memos[valId].WhnfCorePlus1;
            if (whnfCore != 0 && whnfCore - 1 != valId)
            {
                uint target = CopyClosedValCore(src, dst, whnfCore - 1, followWhnf: false);
                _copyValMemo[valId] = target;
                return target;
            }
        }

        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            throw new BudgetExceededException(
                "The type checker ran out of stack space: the recursion is too deep for this thread.");

        ValNode n = src.Nodes[valId];
        uint res;
        switch (n.Kind)
        {
            case ValKind.Sort:
                res = dst.MkSort(new LevelId((int)n.A));
                break;

            case ValKind.LitNatSmall:
                res = dst.MkNatSmall(((ulong)n.B << 32) | n.A);
                break;

            case ValKind.LitRef:
                res = dst.MkLiteral(src.RefLiterals[(int)n.A]);
                break;

            case ValKind.NeuConst:
            {
                NameId name = new NameId((int)n.A);
                res = n.B == ValueStore.EmptyLevelList
                    ? dst.MkConstMono(name)
                    : dst.MkConst(name, CopyLevelListBetween(src, dst, n.B));
                break;
            }

            case ValKind.NeuProj:
                res = dst.MkProj(new NameId((int)n.A), n.B, CopyClosedValCore(src, dst, n.C, followWhnf));
                break;

            case ValKind.NeuApp:
            {
                uint head = CopyClosedValCore(src, dst, n.A, followWhnf, asHead: true);
                int start = (int)n.B;
                int len = (int)n.C;
                if (len == 1)
                {
                    res = dst.MkApp1(head, CopyClosedValCore(src, dst, src.SpinePool[start], followWhnf));
                }
                else
                {
                    uint[]? rented = len <= 64 ? null : ArrayPool<uint>.Shared.Rent(len);
                    Unsafe.SkipInit(out Inline64<uint> argsFrame);
                    Span<uint> args = rented is null ? argsFrame[..len] : rented.AsSpan(0, len);
                    try
                    {
                        for (int i = 0; i < len; i++)
                            args[i] = CopyClosedValCore(src, dst, src.SpinePool[start + i], followWhnf);
                        res = dst.MkApp(head, args);
                    }
                    finally
                    {
                        if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
                    }
                }
                break;
            }

            case ValKind.Lam:
                res = dst.MkLam(
                    new ExprId(n.A),
                    CopyClosedEnvCore(src, dst, n.B, followWhnf),
                    CopySubBetween(src, dst, n.C),
                    namesVariable: n.IsOpen);
                break;

            case ValKind.Forall:
                res = dst.MkForall(
                    CopyClosedValCore(src, dst, src.BinderWord(valId), followWhnf),
                    new ExprId(n.A),
                    CopyClosedEnvCore(src, dst, n.B, followWhnf),
                    CopySubBetween(src, dst, n.C),
                    namesVariable: n.IsOpen);
                break;

            case ValKind.ForallConst:
                res = dst.MkForallConst(
                    CopyClosedValCore(src, dst, n.A, followWhnf),
                    CopyClosedValCore(src, dst, n.B, followWhnf));
                break;

            case ValKind.ForallLam:
                res = dst.MkForallLam(
                    CopyClosedValCore(src, dst, src.BinderWord(valId), followWhnf),
                    new ExprId(n.A),
                    CopyClosedEnvCore(src, dst, n.B, followWhnf),
                    CopySubBetween(src, dst, n.C),
                    namesVariable: n.IsOpen);
                break;

            default:
                throw new InvalidOperationException($"Unexpected value kind {n.Kind} during closed scratch compaction.");
        }

        ValMemo srcMemo = src.Memos[valId];
        if (srcMemo.WhnfPlus1 == valId + 1) dst.Memos[res].WhnfPlus1 = res + 1;
        if (srcMemo.WhnfCorePlus1 == valId + 1) dst.Memos[res].WhnfCorePlus1 = res + 1;
        if ((n.Kind is ValKind.NeuConst or ValKind.NeuApp) && srcMemo.DeltaOrDomain == 1)
            dst.Memos[res].DeltaOrDomain = 1;

        memo[valId] = res;
        return res;
    }

    private uint CopyClosedEnvCore(ValueStore src, ValueStore dst, uint envId, bool followWhnf)
    {
        if (envId == ValueStore.EmptyEnv) return ValueStore.EmptyEnv;
        if (_copyEnvMemo.TryGetValue(envId, out uint mapped)) return mapped;

        int stackBase = _copyEnvPushStack.Count;
        uint cur = envId;
        uint baseDst;
        while (true)
        {
            if (cur == ValueStore.EmptyEnv)
            {
                baseDst = ValueStore.EmptyEnv;
                break;
            }
            if (_copyEnvMemo.TryGetValue(cur, out uint hit))
            {
                baseDst = hit;
                break;
            }

            EnvNode en = src.Envs[cur];
            if (!en.IsFrame)
            {
                _copyEnvPushStack.Add(cur);
                cur = en.A;
                continue;
            }

            int start = (int)en.A;
            if (!en.IsSparse)
            {
                int len = (int)en.B;
                uint[]? rented = len <= 64 ? null : ArrayPool<uint>.Shared.Rent(len);
                Unsafe.SkipInit(out Inline64<uint> bufFrame);
                Span<uint> buf = rented is null ? bufFrame[..len] : rented.AsSpan(0, len);
                try
                {
                    for (int i = 0; i < len; i++)
                        buf[i] = CopyClosedValCore(src, dst, src.EnvPool[start + i], followWhnf);
                    baseDst = dst.EnvFrame(buf);
                }
                finally
                {
                    if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
                }
            }
            else
            {
                int pairs = (int)en.B;
                int len = pairs * 2;
                uint[]? rented = len <= 64 ? null : ArrayPool<uint>.Shared.Rent(len);
                Unsafe.SkipInit(out Inline64<uint> bufFrame);
                Span<uint> buf = rented is null ? bufFrame[..len] : rented.AsSpan(0, len);
                try
                {
                    for (int i = 0; i < pairs; i++)
                    {
                        buf[i * 2] = src.EnvPool[start + i * 2];
                        buf[i * 2 + 1] = CopyClosedValCore(src, dst, src.EnvPool[start + i * 2 + 1], followWhnf);
                    }
                    baseDst = dst.EnvFrameSparse(buf);
                }
                finally
                {
                    if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
                }
            }

            _copyEnvMemo[cur] = baseDst;
            break;
        }

        uint acc = baseDst;
        for (int i = _copyEnvPushStack.Count - 1; i >= stackBase; i--)
        {
            uint pushId = _copyEnvPushStack[i];
            uint valCopy = CopyClosedValCore(src, dst, src.Envs[pushId].B, followWhnf);
            acc = dst.EnvPush(acc, valCopy);
            _copyEnvMemo[pushId] = acc;
        }
        _copyEnvPushStack.RemoveRange(stackBase, _copyEnvPushStack.Count - stackBase);
        return acc;
    }

    private static uint CopyLevelListBetween(ValueStore src, ValueStore dst, uint listId)
        => listId == ValueStore.EmptyLevelList
            ? ValueStore.EmptyLevelList
            : dst.InternLevelList(src.LevelListSpan(listId));

    private static uint CopySubBetween(ValueStore src, ValueStore dst, uint subId)
    {
        if (subId == ValueStore.EmptySub) return ValueStore.EmptySub;
        LevelSubNode sub = src.Subs[subId];
        return dst.InternSub(sub.Params, CopyLevelListBetween(src, dst, sub.LevelListId));
    }

    private uint ApplySpineFromPool(uint fnVal, int spineStart, int spineLen)
    {
        if (spineLen == 1)
            return Apply1(fnVal, _store.SpinePool[spineStart]);
#if DIESIS_V4
        // The pool is append-only during a call. A span keeps its original array
        // alive through Array.Resize. Scratch reduction swaps stores, then returns
        // to this one, and never compacts the suspended store.
        return ApplyMany(fnVal, _store.SpinePool.AsSpan(spineStart, spineLen));
#else
        if (spineLen > 32)
            return ApplySpineFromPoolLarge(fnVal, spineStart, spineLen);

        Span<uint> copy = stackalloc uint[spineLen];
        _store.SpinePool.AsSpan(spineStart, spineLen).CopyTo(copy);
        return ApplyMany(fnVal, copy);
#endif
    }

#if !DIESIS_V4
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ApplySpineFromPoolLarge(uint fnVal, int spineStart, int spineLen)
    {
        uint[] rented = ArrayPool<uint>.Shared.Rent(spineLen);
        try
        {
            Span<uint> copy = rented.AsSpan(0, spineLen);
            _store.SpinePool.AsSpan(spineStart, spineLen).CopyTo(copy);
            return ApplyMany(fnVal, copy);
        }
        finally
        {
            ArrayPool<uint>.Shared.Return(rented);
        }
    }
#endif

    // ---- delta unfolding -------------------------------------------------

#if !DIESIS_V5
    private bool TryUnfoldHead(uint val, out uint result)
    {
#if DIESIS_V3
        // A previous delta step can leave a binder here, even when
        // reduction started from a constant. Check before reading its word.
        if (_store.Nodes[val].Kind is not (ValKind.NeuConst or ValKind.NeuApp))
        {
            result = 0;
            return false;
        }
#endif
        uint cached = _store.Memos[val].DeltaOrDomain;
        if (cached != 0)
        {
            if (cached == 1) { result = 0; return false; }
            result = cached - 2;
            return true;
        }

        ref readonly ValNode n = ref _store.Nodes[val];
        uint headVal;
        int spineStart = 0;
        int spineLen = 0;
        if (n.Kind == ValKind.NeuConst)
        {
            headVal = val;
        }
        else if (n.Kind == ValKind.NeuApp)
        {
            headVal = n.A;
            spineStart = (int)n.B;
            spineLen = (int)n.C;
            if (_store.Nodes[headVal].Kind != ValKind.NeuConst)
            {
                _store.Memos[val].DeltaOrDomain = 1;
                result = 0;
                return false;
            }
        }
        else
        {
            _store.Memos[val].DeltaOrDomain = 1;
            result = 0;
            return false;
        }

        ref readonly ValNode hn = ref _store.Nodes[headVal];
        NameId name = new NameId((int)hn.A);
        uint levelListId = hn.B;
        ConstantInfo? info = FindConstant(name);
        if (info is null || !info.IsDeltaCandidate || _store.LevelListLen[levelListId] != info.LevelParams.Length)
        {
            if (!_absentRead) _store.Memos[val].DeltaOrDomain = 1;
            result = 0;
            return false;
        }

#if DIESIS_V3
        if (spineLen == 0 || !TryProjectArgument(info.Value!.Value, spineStart, spineLen, out result))
#endif
        {
            uint bodyVal = GetConstValue(info, levelListId);
            result = spineLen == 0 ? bodyVal : ApplySpineFromPool(bodyVal, spineStart, spineLen);
        }
        _store.Memos[val].DeltaOrDomain = result + 2;
        return true;
    }
#else
    // A definition whose body applies a cases-shaped definition. Full
    // reduction would unfold the call, build that application with every
    // alternative and the motive, then select one alternative. Select it
    // from the body instead, evaluating arguments lazily directly off the
    // caller's spine slice via EvalRev (zero GetConstValue / BindCall / EnvFrame).
    private readonly struct CasesBody(
        ExprId root, int arity, ConstantInfo? owner, ExprId[]? args, int[]? places,
        NameId callee, uint srcLevelListId, bool hasLevelParam)
    {
        internal readonly ExprId Root = root;
        internal readonly int Arity = arity;
        internal readonly ConstantInfo? Owner = owner;
        internal readonly ExprId[]? Args = args;
        // Which argument of the call an argument is, or -1 if it is written otherwise.
        internal readonly int[]? Places = places;
        internal readonly NameId Callee = callee;
        internal readonly uint SrcLevelListId = srcLevelListId;
        internal readonly bool HasLevelParam = hasLevelParam;
    }

    private readonly CasesBody[] _casesBodies = new CasesBody[16384];

    [MethodImpl(NativeCode.Inline)]
    private bool TryUnfoldIntoCases(
        ConstantInfo info, ExprId root, uint levelListId, int spineStart, int spineLen, out uint result)
    {
        result = 0;
        int slot = (int)(root.Value & (uint)(_casesBodies.Length - 1));
        ref CasesBody body = ref _casesBodies[slot];
        if (body.Root != root || !ReferenceEquals(body.Owner, info))
        {
            CasesBody decoded = DecodeCasesBody(root, info);
            body = decoded;
        }
        if (body.Args is null || spineLen < body.Arity)
            return false;
        ConstantInfo? calleeInfo = FindConstant(body.Callee);
        if (calleeInfo is null || !MayReduceCasesFull(calleeInfo)
            || CasesForInfo(calleeInfo) is not { } code || body.Args.Length < code.MinArity)
            return false;

        return RunUnfoldIntoCases(info, in body, calleeInfo, levelListId, spineStart, spineLen, out result);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool RunUnfoldIntoCases(
        ConstantInfo info, in CasesBody kept, ConstantInfo calleeInfo, uint levelListId,
        int spineStart, int spineLen, out uint result)
    {
        // Another definition may take the place while this one is reduced.
        CasesBody body = kept;
        uint sub = body.HasLevelParam && levelListId != ValueStore.EmptyLevelList
            ? _store.InternSubForConst(info.Name, info.LevelParams, levelListId)
            : ValueStore.EmptySub;
        uint calleeLevels = EvalList(body.SrcLevelListId, sub);
        int argc = body.Args!.Length;
        uint[]? rented = argc <= 16 ? null : ArrayPool<uint>.Shared.Rent(argc);
        Unsafe.SkipInit(out Inline16<uint> valuesFrame);
        Span<uint> values = rented is null ? valuesFrame[..argc] : rented.AsSpan(0, argc);
        values.Clear();
        int tailLen = spineLen - body.Arity;
        uint[]? rentedTail = tailLen <= 16 ? null : ArrayPool<uint>.Shared.Rent(tailLen);
        Unsafe.SkipInit(out Inline16<uint> tailFrame);
        Span<uint> tail = rentedTail is null ? tailFrame[..tailLen] : rentedTail.AsSpan(0, tailLen);
        try
        {
            if (tailLen > 0)
                _store.SpinePool.AsSpan(spineStart + body.Arity, tailLen).CopyWords(tail);
            var args = new SpineBodyCaseArgs(body.Args, body.Places!, spineStart, body.Arity, sub, values);
            return TryReduceCasesCore(calleeInfo, calleeLevels, ref args, tail, out result);
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
            if (rentedTail is not null) ArrayPool<uint>.Shared.Return(rentedTail);
        }
    }

    // Syntax only: peel all leading lambdas and check whether the body directly
    // applies a cases-shaped definition. Cache misses negatively to avoid per-call
    // environment lookups and array allocations on ordinary definitions.
    private CasesBody DecodeCasesBody(ExprId root, ConstantInfo info)
    {
        ExprId body = root;
        int arity = 0;
        while (_a[body].Tag == ExprKind.Lam)
        {
            body = new ExprId(_a[body].B);
            arity++;
        }
        ref readonly Node bn = ref _a[body];
        if (bn.Tag != ExprKind.App)
            return new CasesBody(root, arity, info, null, null, default, 0, false);
        ExprId head = new(bn.C);
        ref readonly Node hn = ref _a[head];
        if (hn.Tag != ExprKind.Const)
            return new CasesBody(root, arity, info, null, null, default, 0, false);

        NameId callee = new((int)hn.A);
        ConstantInfo? calleeInfo = CasesDeclaration(callee);
        if (calleeInfo is null || !calleeInfo.IsDeltaCandidate
            || CasesForInfo(calleeInfo) is not { } calleeCode)
            return new CasesBody(root, arity, info, null, null, default, 0, false);

        int count = 0;
        ExprId walk = body;
        while (_a.Kind(walk) == ExprKind.App)
        {
            walk = _a.AppFn(walk);
            count++;
        }
        if (count < calleeCode.MinArity)
            return new CasesBody(root, arity, info, null, null, default, 0, false);

        var args = new ExprId[count];
        var places = new int[count];
        walk = body;
        for (int i = count - 1; i >= 0; i--)
        {
            args[i] = _a.AppArg(walk);
            ref readonly Node an = ref _a[args[i]];
            places[i] = an.Tag == ExprKind.BVar && an.A < (uint)arity ? arity - 1 - (int)an.A : -1;
            walk = _a.AppFn(walk);
        }
        bool hasLevelParam = (bn.Flags & ExprTraits.HasLevelParam) != 0;
        return new CasesBody(root, arity, info, args, places, callee, hn.B, hasLevelParam);
    }

    private uint UnfoldVisible(uint val, ConstantInfo info, uint levelListId, int spineStart, int spineLen, bool tryProj = true)
    {
        uint result;
        bool skipDeltaMemo = false;
        ExprId defRoot = info.Value!.Value;
        bool appliedLambda = spineLen != 0 && _a[defRoot].Tag == ExprKind.Lam;
        if (!appliedLambda || !tryProj
            || !TryProjectArgument(info, spineStart, spineLen, fuseFull: false, out result, out skipDeltaMemo))
        {
            // The definition is closed. Its leading lambdas bind exactly the
            // consumed prefix, in EvalRev order. Keep the ordinary delta memo
            // on the whole application so repeated calls share this reduction.
            if (appliedLambda && Call(defRoot, spineLen) is { Count: > 0 } code)
            {
                ref readonly Node bn = ref _a[code.Body];
                if (bn.Tag == ExprKind.BVar && bn.A < (uint)code.Count)
                {
                    CountTraverse();
                    result = _store.SpinePool[spineStart + code.Count - 1 - (int)bn.A];
                }
                else
                {
                    uint sub = (bn.Flags & ExprTraits.HasLevelParam) != 0
                        ? _store.InternSubForConst(info.Name, info.LevelParams, levelListId)
                        : ValueStore.EmptySub;
#if DIESIS_V5
                    result = EvalUnfoldBody(defRoot, code, _store.SpinePool.AsSpan(spineStart, code.Count), sub);
#else
                    result = EvalRev(code.Body, _store.SpinePool.AsSpan(spineStart, code.Count), sub, NextRevEpoch());
#endif
                }
                if (code.Count < spineLen)
                    result = ApplySpineFromPool(result, spineStart + code.Count, spineLen - code.Count);
            }
            else
            {
                uint bodyVal = GetConstValue(info, levelListId);
                result = spineLen == 0 ? bodyVal : ApplySpineFromPool(bodyVal, spineStart, spineLen);
            }
        }
        if (!skipDeltaMemo && !_absentRead) _store.Memos[val].DeltaOrDomain = result + 2;
        return result;
    }
#endif

    private uint GetConstValue(ConstantInfo info, uint levelListId)
    {
        if (_store.TryGetConstValue(info.Name, levelListId, out uint cached))
            return cached;

        uint subId = _store.InternSub(info.LevelParams, levelListId);
        uint val = Eval(info.Value!.Value, ValueStore.EmptyEnv, subId);
        _store.PutConstValue(info.Name, levelListId, val);
        return val;
    }

    private uint GetConstType(ConstantInfo info, uint levelListId)
    {
        if (_store.TryGetConstType(info.Name, levelListId, out uint cached))
            return cached;

        uint subId = _store.InternSub(info.LevelParams, levelListId);
        uint val = Eval(info.Type, ValueStore.EmptyEnv, subId);
        _store.PutConstType(info.Name, levelListId, val);
        return val;
    }

    // ---- projection reduction --------------------------------------------

#if DIESIS_V3
#if DIESIS_V5
    // What a definition projects is kept with the definition. It says nothing
    // of values or universes, so every use of the definition may read it.
    // Decoding stays out of line, so callers do not save registers for it.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ProjectionCode ProjectionOf(ConstantInfo info) => info.Projection ?? FindProjection(info);

    // Scratch syntax expires on rollback, so nothing read from it is kept.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ProjectionCode FindProjection(ConstantInfo info)
    {
        ExprId root = info.Value!.Value;
        ProjectionCode code = DecodeProjection(root);
        if (root.Value < (uint)_a.ScratchStart) info.Projection = code;
        return code;
    }

    private ProjectionCode DecodeProjection(ExprId root)
    {
        ExprId body = root;
        int arity = 0;
        for (; _a[body].Tag == ExprKind.Lam; arity++) body = new ExprId(_a[body].B);
        ref readonly Node p = ref _a[body];
        if (p.Tag != ExprKind.Proj) return ProjectionCode.None;
        ref readonly Node source = ref _a[new ExprId(p.C)];
        return source.Tag == ExprKind.BVar && source.A < (uint)arity
            ? new ProjectionCode(arity, arity - 1 - (int)source.A, new NameId((int)p.A), p.B)
            : ProjectionCode.None;
    }
#else
    // Decode syntax only. Never retain values, substitutions or metadata across
    // calls. The same definition can be used at different universe instances.
    private readonly record struct ProjectionCode(uint Key, int Arity, int Source, NameId Structure, uint Field);
    private readonly ProjectionCode[] _projections = new ProjectionCode[16384];

    private ProjectionCode DecodeProjection(ExprId root, int supplied)
    {
        ExprId body = root;
        int arity = 0;
        while (_a[body].Tag == ExprKind.Lam)
        {
            // A partial call need not inspect the rest of a long telescope.
            if (arity == supplied) return default;
            body = new ExprId(_a[body].B);
            arity++;
        }
        ref readonly Node p = ref _a[body];
        if (p.Tag == ExprKind.Proj)
        {
            ref readonly Node source = ref _a[new ExprId(p.C)];
            if (source.Tag == ExprKind.BVar && source.A < (uint)arity)
                return new(root.Value + 1, arity, arity - 1 - (int)source.A, new NameId((int)p.A), p.B);
        }
        return new(root.Value + 1, 0, 0, default, 0);
    }
#endif

#if DIESIS_V5
    private bool TryExtractProjectedField(
        uint target, NameId structure, uint field, bool allowDef, bool allowWhnf,
        ref int restStart, ref int rest, out uint fieldVal, out bool usedWhnf)
    {
        usedWhnf = false;
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode tn = ref Unsafe.Add(ref nodesBase, (nuint)target);
        ValKind tk = tn.Kind;
        ConstantInfo? knownDelta = null;
        if (tk == ValKind.NeuApp)
        {
            ref readonly ValNode hn = ref Unsafe.Add(ref nodesBase, (nuint)tn.A);
            if (hn.Kind == ValKind.NeuConst)
            {
                NameId headName = new((int)hn.A);
                ConstantInfo? headInfo = FindConstant(headName);
                if (headInfo is null) { fieldVal = 0; return false; }
                ConstantKind ck = headInfo.Kind;
                if (ck == ConstantKind.Constructor)
                {
                    ConstructorMeta? meta = _owner.FindConstructor(headName);
                    if (meta is not null && meta.InductiveName == structure
                        && tn.C == meta.NumParams + meta.NumFields && field < meta.NumFields
                        && FindConstant(meta.InductiveName) is not null)
                    {
                        fieldVal = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.SpinePool), (int)tn.B + (int)(meta.NumParams + field));
                        return true;
                    }
                    fieldVal = 0;
                    return false;
                }
                if (ck is ConstantKind.Inductive or ConstantKind.Axiom or ConstantKind.Opaque)
                {
                    fieldVal = 0;
                    return false;
                }
                if (!allowDef) { fieldVal = 0; return false; }
                if (headInfo.IsDeltaCandidate
                    && Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.LevelListLen), (nint)hn.B) == headInfo.LevelParams.Length)
                    knownDelta = headInfo;
            }
            else if (hn.Kind == ValKind.NeuLocal)
            {
                fieldVal = 0;
                return false;
            }
            else if (!allowDef)
            {
                fieldVal = 0;
                return false;
            }
        }
        else if (tk == ValKind.NeuConst)
        {
            NameId headName = new((int)tn.A);
            ConstantInfo? headInfo = FindConstant(headName);
            if (headInfo is null) { fieldVal = 0; return false; }
            ConstantKind ck = headInfo.Kind;
            if (ck is ConstantKind.Constructor or ConstantKind.Inductive or ConstantKind.Axiom or ConstantKind.Opaque)
            {
                fieldVal = 0;
                return false;
            }
            if (!allowDef) { fieldVal = 0; return false; }
            if (headInfo.IsDeltaCandidate
                && Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.LevelListLen), (nint)tn.B) == headInfo.LevelParams.Length)
                knownDelta = headInfo;
        }
        else if (tk == ValKind.LitRef)
        {
            if (TryConstructorField(target, structure, field, out fieldVal))
                return true;
            if (!allowDef) return false;
        }
        else if (tk == ValKind.NeuProj)
        {
            if (!allowDef) { fieldVal = 0; return false; }
        }
        else
        {
            fieldVal = 0;
            return false;
        }

        uint tw = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)target).Memo.WhnfPlus1;
        if (tw != 0)
        {
            if (tw - 1 != target && TryConstructorField(tw - 1, structure, field, out fieldVal))
                return true;
            // Already reduced to WHNF and not a matching constructor.
            fieldVal = 0;
            return false;
        }

        uint td = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Nodes), (nuint)target).Memo.DeltaOrDomain;
        if (td >= 2 && TryConstructorField(td - 2, structure, field, out fieldVal))
            return true;

        // Without arguments to feed the field, the reader below does the same.
        if (knownDelta is not null && (rest > 0 || !allowWhnf))
        {
            if (TryProjectDefinitionWithInfo(target, knownDelta, structure, field, out fieldVal, restStart, rest, allowWhnf, out int consumedRest, out bool defUsedWhnf, out bool stuckRecProj))
            {
                restStart += consumedRest;
                rest -= consumedRest;
                if (defUsedWhnf) usedWhnf = true;
                return true;
            }
            if (stuckRecProj && !_absentRead)
            {
                fieldVal = 0;
                return false;
            }
        }

        if (allowWhnf)
        {
            if (ReadField(target, structure, field, out fieldVal))
            {
                usedWhnf = true;
                return true;
            }
        }
        fieldVal = 0;
        return false;
    }

    // Reads one field of the record a value reduces to. Nearly every record is
    // read once, for one field. The field is taken from the definition that
    // writes the record down, so the other fields are never evaluated.
    private bool ReadField(uint target, NameId structure, uint field, out uint fieldVal)
    {
        uint known = _store.Memos[target].WhnfPlus1;
        if (known != 0) return TryConstructorField(known - 1, structure, field, out fieldVal);
        bool found = ReadFieldView(target, structure, field, keepRecord: default, out RecordView view);
        fieldVal = view.Value;
        return found;
    }

    // A value or, if Meta is set, the constructor application Record written in
    // the definition Info. Its variables are the arguments of the call Owner.
    private struct RecordView
    {
        internal ConstantInfo? Info;
        internal ConstructorMeta? Meta;
        internal uint Value;
        internal uint Owner;
        internal ExprId Record;
    }

    // What a field read of a marked value gave, under an exact key. A value is
    // often read again for the same field, which would build the whole record.
    // Record is one more than a record still written in the call Value, or 0.
    // Value ids last for a generation of the main store. A scratch store does
    // not come here. The place is only a hint, a lost entry costs a reduction.
    private struct FieldRead
    {
        internal uint Target, Field, Generation, Value, Record;
        internal NameId Structure;
    }

    // Beside ValNode.ProjectedBit: a second field was read on its own too.
    private const uint SecondReadBit = 0x40u;
    private readonly FieldRead[] _fieldReads;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref FieldRead FieldReadAt(uint target, uint field)
        => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_fieldReads),
            (nint)(BitOperations.Crc32C(target, field) & (uint)(_fieldReads.Length - 1)));

    // Only a finished read comes here, and none that met an absent constant.
    [MethodImpl(NativeCode.Inline)]
    private void KeepFieldRead(uint target, NameId structure, uint field, in RecordView view)
    {
        if (_absentRead || _scratchDepth != 0) return;
        uint value = view.Value, record = 0;
        if (view.Meta is not null)
        {
            if (view.Record.Value >= (uint)_a.ScratchStart) return;
            value = view.Owner;
            record = view.Record.Value + 1;
        }
        ref FieldRead slot = ref FieldReadAt(target, field);
        slot.Target = target;
        slot.Field = field;
        slot.Generation = _generation;
        slot.Value = value;
        slot.Record = record;
        slot.Structure = structure;
    }

    [MethodImpl(NativeCode.Inline)]
    private bool TryKnownFieldRead(uint target, NameId structure, uint field, NameId keepRecord, ref RecordView view)
    {
        ref FieldRead slot = ref FieldReadAt(target, field);
        if (slot.Target != target || slot.Field != field || slot.Generation != _generation
            || slot.Structure != structure || _scratchDepth != 0)
            return false;
        if (slot.Record == 0)
        {
            view.Value = slot.Value;
            return true;
        }
        uint call = slot.Value;
        ExprId record = new(slot.Record - 1);
        ref readonly ValNode owner = ref _store.Nodes[call];
        uint head = owner.Kind == ValKind.NeuApp ? owner.A : call;
        if (FindConstant(new NameId((int)_store.Nodes[head].A)) is not { } info) return false;
        Burn();
        SelectField(ref view, call, info, record, keepRecord);
        if (view.Meta is null) KeepFieldRead(target, structure, field, in view);
        return true;
    }

    // Takes the steps of Whnf, except that a record is not built. Every value
    // passed is marked. A read of a marked value takes the field an earlier one
    // gave. Without one it steps through the value once more, and the time after
    // reduces it in full and remembers the result. A constant is shared by all
    // its uses, so its record is built at once. No value is stepped through here
    // more than twice.
    // A caller about to read a field of the field itself names the structure in
    // keepRecord, and receives a record of it as syntax if it is written out.
    private bool ReadFieldView(uint target, NameId structure, uint field, NameId keepRecord, out RecordView view)
    {
        view = default;
        uint cur = target;
        long startFuel = _fuelBurned;
        bool stuckHere = false;
        while (true)
        {
            bool again = false;
            ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
            ref ValNode node = ref Unsafe.Add(ref nodesRef, (nuint)cur);
            if (node.Memo.WhnfPlus1 != 0) break;
            if ((node.Meta & ValNode.ProjectedBit) != 0)
            {
                if (TryKnownFieldRead(cur, structure, field, keepRecord, ref view))
                {
                    if (cur != target) KeepFieldRead(target, structure, field, in view);
                    return true;
                }
                if ((node.Meta & SecondReadBit) != 0) break;
                node.Meta |= SecondReadBit;
                again = true;
            }
            if (_fuelBurned != startFuel && _fuelBurned - startFuel >= ScratchSwitchSteps() && !_store.IsOpen(target)) break;

            uint source;
            NameId sourceStructure;
            uint sourceField;
            if (node.Kind == ValKind.NeuProj)
            {
                uint core = node.Memo.WhnfCorePlus1;
                if (core == cur + 1) break;
                node.Meta |= ValNode.ProjectedBit;
                if (core != 0) { cur = core - 1; continue; }
                sourceStructure = new NameId((int)node.A);
                sourceField = node.B;
                source = node.C;
            }
            else
            {
                bool isApp = node.Kind == ValKind.NeuApp;
                if (!isApp && node.Kind != ValKind.NeuConst) break;
                ref readonly ValNode head = ref Unsafe.Add(ref nodesRef, (nuint)(isApp ? node.A : cur));
                ConstantInfo? info = head.Kind == ValKind.NeuConst ? FindConstant(new NameId((int)head.A)) : null;
                if (info is null || !info.IsDeltaCandidate || _store.LevelListLen[head.B] != info.LevelParams.Length)
                {
                    if (info is { Kind: ConstantKind.Constructor } && (_nat is null || info.Name != _nat.Succ)
                        && TryConstructorField(cur, structure, field, out view.Value))
                    {
                        if (!_absentRead)
                        {
                            _store.Memos[cur].WhnfPlus1 = cur + 1;
                            _store.Memos[target].WhnfPlus1 = cur + 1;
                        }
                        return true;
                    }
                    if (!TryWhnfStep(cur, out uint core)) { stuckHere = true; break; }
                    cur = core;
                    continue;
                }

                uint delta = node.Memo.DeltaOrDomain;
                if (delta >= 2) { cur = delta - 2; continue; }
                uint supplied = isApp ? node.C : 0;
                // The place may be taken by another definition while the field is read.
                ref readonly DefProjEntry entry = ref DefProjFor(info);
                CtorDefCode? written = entry.Ctor;
                RecProjCode? recursion = entry.Rec;
                if (written is { HasLet: false } code)
                {
                    if (again && !isApp) break;
                    node.Meta |= ValNode.ProjectedBit;
                    if (code.Arity == supplied && code.Structure == structure && field < (uint)code.Fields.Length
                        && ReferenceEquals(FindConstant(code.CtorInfo.Name), code.CtorInfo)
                        && ReferenceEquals(FindConstant(code.IndInfo.Name), code.IndInfo))
                    {
                        Burn();
                        SelectField(ref view, cur, info, code.Fields[field], keepRecord);
                        KeepFieldRead(cur, structure, field, in view);
                        if (cur != target) KeepFieldRead(target, structure, field, in view);
                        return true;
                    }
                }
                else if (written is not null || recursion is not null)
                {
                    if (TryProjectDefinitionWithInfo(cur, info, structure, field, out view.Value, 0, 0, false,
                        out _, out _, out bool stuck, again))
                    {
                        KeepFieldRead(cur, structure, field, in view);
                        if (cur != target) KeepFieldRead(target, structure, field, in view);
                        return true;
                    }
                    if (stuck && !_absentRead) return false;
                }
                else
                {
                    node.Meta |= ValNode.ProjectedBit;
                    ProjectionCode wrapper = ProjectionOf(info);
                    if (wrapper.Arity != 0 && wrapper.Arity == supplied)
                    {
                        sourceStructure = wrapper.Structure;
                        sourceField = wrapper.Field;
                        source = _store.SpinePool[node.B + (uint)wrapper.Source];
                        goto Read;
                    }
                    if (wrapper.Arity != 0 && wrapper.Arity < supplied)
                    {
                        // The step TryWhnfStep takes, told which field is wanted.
                        Burn();
                        if (TryProjectArgumentHit(wrapper, (int)node.B, (int)supplied, fuseFull: true, structure, field,
                            out uint projected, out bool skipDeltaMemo, out bool isField))
                        {
                            if (isField)
                            {
                                view.Value = projected;
                                KeepFieldRead(cur, structure, field, in view);
                                if (cur != target) KeepFieldRead(target, structure, field, in view);
                                return true;
                            }
                            if (!skipDeltaMemo && !_absentRead) _store.Memos[cur].DeltaOrDomain = projected + 2;
                            cur = projected;
                            continue;
                        }
                    }
                }

                if (!TryWhnfStep(cur, out uint next)) { stuckHere = true; break; }
                cur = next;
                continue;
            }

        Read:
            Burn();
            if (!ReadFieldView(source, sourceStructure, sourceField, structure, out view))
            {
                // The record is not one, so the projection is stuck for good.
                if (!_absentRead)
                {
                    uint projection = _store.MkProj(sourceStructure, sourceField, source);
                    _store.Memos[projection].WhnfPlus1 = projection + 1;
                    _store.Memos[target].WhnfPlus1 = projection + 1;
                }
                return false;
            }
            if (view.Meta is not { } meta)
            {
                cur = view.Value;
                continue;
            }
            if (field >= meta.NumFields)
            {
                view = default;
                return false;
            }
            ExprId at = view.Record;
            for (uint i = meta.NumFields - 1; i != field; i--) at = _a.AppFn(at);
            SelectField(ref view, view.Owner, view.Info!, _a.AppArg(at), keepRecord);
            KeepFieldRead(cur, structure, field, in view);
            if (cur != target) KeepFieldRead(target, structure, field, in view);
            return true;
        }

        // A value found stuck is its own result. Trying it again would double
        // the work at each level when an absent constant forbids remembering.
        uint reduced = stuckHere ? cur : Whnf(cur);
        if (!_absentRead)
        {
            _store.Memos[cur].WhnfPlus1 = reduced + 1;
            _store.Memos[target].WhnfPlus1 = reduced + 1;
        }
        view = default;
        return TryConstructorField(reduced, structure, field, out view.Value);
    }

    // The field of the record the function's body writes down once every argument is
    // bound, without evaluating the other fields. False if the body is anything else.
    private bool TryAppliedField(uint function, int start, int count, NameId structure, uint field, out uint value)
    {
        value = 0;
        ref readonly ValNode lam = ref _store.Nodes[function];
        ExprId body = new(lam.A);
        for (int i = 0; i < count; i++)
        {
            if (_a.Kind(body) != ExprKind.Lam) return false;
            body = _a.BindingBody(body);
        }
        ref readonly Node node = ref _a[body];
        if (node.Tag != ExprKind.App) return false;
        ref readonly Node head = ref _a[new ExprId(node.C)];
        if (head.Tag != ExprKind.Const || FindVisibleConstructor(new NameId((int)head.A)) is not { } meta
            || meta.InductiveName != structure || field >= meta.NumFields
            || !HasArguments(body, meta.NumParams + meta.NumFields))
            return false;

        Burn();
        for (uint i = meta.NumFields - 1; i != field; i--) body = _a.AppFn(body);
        body = _a.AppArg(body);
        uint env = lam.B, sub = lam.C;
        if (env == ValueStore.EmptyEnv && count <= 32)
            value = EvalRev(body, _store.SpinePool.AsSpan(start, count), sub, NextRevEpoch());
        else
        {
            for (int i = 0; i < count; i++) env = _store.EnvPush(env, _store.SpinePool[start + i]);
            value = Eval(body, env, sub);
        }
        return true;
    }

    // Evaluates one field as written in the definition the call unfolds, or keeps it as
    // syntax if it is a complete record of the structure in keepRecord.
    private void SelectField(ref RecordView view, uint call, ConstantInfo info, ExprId selected, NameId keepRecord)
    {
        if (view.Meta is not null) view = default;
        ref readonly ValNode owner = ref _store.Nodes[call];
        bool isApp = owner.Kind == ValKind.NeuApp;
        uint arity = isApp ? owner.C : 0;
        ref readonly Node node = ref _a[selected];
        if (node.Tag == ExprKind.BVar && node.A < arity)
        {
            CountTraverse();
            view.Value = _store.SpinePool[owner.B + arity - 1 - node.A];
            return;
        }
        if (node.Tag == ExprKind.App && !keepRecord.IsAnonymous)
        {
            ref readonly Node head = ref _a[new ExprId(node.C)];
            if (head.Tag == ExprKind.Const && FindVisibleConstructor(new NameId((int)head.A)) is { NumFields: > 0 } meta
                && meta.InductiveName == keepRecord && HasArguments(selected, meta.NumParams + meta.NumFields))
            {
                view.Info = info;
                view.Meta = meta;
                view.Owner = call;
                view.Record = selected;
                return;
            }
        }
        uint sub = (node.Flags & ExprTraits.HasLevelParam) != 0
            ? _store.InternSubForConst(info.Name, info.LevelParams, _store.Nodes[isApp ? owner.A : call].B)
            : ValueStore.EmptySub;
        // This call reads just one field. A flat application and a compiled
        // plan already have all their arguments in this spine. Neither needs
        // the call-local memo for sharing recursive reads of the syntax.
        if (node.Tag == ExprKind.App && node.LooseBVars != 0 && node.LooseBVars <= arity
            && _scratchDepth == 0 && _maxTraverseSteps == TypeChecker.NoLimit
            && _fuelGranted == TypeChecker.NoLimit && _resourceBudget is null)
        {
            ReadOnlySpan<uint> args = _store.SpinePool.AsSpan((int)owner.B, (int)arity);
            ApplicationCode code = Program(selected, in node);
            ulong ops = code.Operands;
            if ((long)ops > 0)
            {
                CountStep();
                view.Value = GatherRegisterApp(code.Head, ops, args, sub);
                return;
            }
            if (ops == 0 || (ops >= RevPlanSeen1 && ops < RevPlanUncompilable))
            {
                uint plan = TryCompileRevAppPlan(selected, ops, immediate: true);
                if (plan != 0) ops = RevPlanTag | plan;
            }
            if (ops > RevPlanTag && ops < RevPlanSeen1)
            {
                CountStep();
                view.Value = ExecTelePlan(in _telePlans[(uint)ops], selected, args, sub, revEpoch: 0);
                return;
            }
        }
        view.Value = arity == 0
            ? Eval(selected, ValueStore.EmptyEnv, sub)
            : EvalRev(selected, _store.SpinePool.AsSpan((int)owner.B, (int)arity), sub, NextRevEpoch());
    }

    [MethodImpl(NativeCode.Inline)]
    private bool HasArguments(ExprId expr, uint count)
    {
        for (; count != 0; count--)
        {
            if (_a.Kind(expr) != ExprKind.App) return false;
            expr = _a.AppFn(expr);
        }
        return _a.Kind(expr) != ExprKind.App;
    }

#if DIESIS_V5
    // Which of the bindings before a record one field reads, itself or through
    // a later binding that it reads. The outermost binding is bit 0. False if
    // there are too many bindings or a set of variables is not exact.
    private bool TryLetsRead(ExprId body, ExprId record, ExprId field, out uint read)
    {
        read = 0;
        Span<uint> values = _leafScratch.AsSpan(0, 16);
        int count = 0;
        for (; body != record; body = new ExprId(_a[body].C))
        {
            if (count == values.Length) return false;
            values[count++] = _a.SupportMask(new ExprId(_a[body].B));
        }
        // Bit 0 of the set is the innermost binding still in scope.
        uint wanted = _a.SupportMask(field);
        while (count-- != 0)
        {
            if ((wanted & ExprArena.SupportWideBit) != 0) return false;
            bool used = (wanted & 1) != 0;
            wanted >>= 1;
            if (!used) continue;
            wanted |= values[count];
            read |= 1u << count;
        }
        return true;
    }
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryProjectArgument(ConstantInfo info, int start, int length, bool fuseFull, out uint result, out bool skipDeltaMemo)
    {
        skipDeltaMemo = false;
        ProjectionCode code = ProjectionOf(info);
        if (code.Arity == 0 || length < code.Arity)
        {
            result = 0;
            return false;
        }
        return TryProjectArgumentHit(code, start, length, fuseFull, default, 0, out result, out skipDeltaMemo, out _);
    }

    // A caller that will only read one field of the result names it in wanted. If the last
    // function applied writes that record down, the field is the result and isField is set.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryProjectArgumentHit(ProjectionCode code, int start, int length, bool fuseFull,
        NameId wanted, uint wantedField, out uint result, out bool skipDeltaMemo, out bool isField)
    {
        skipDeltaMemo = false;
        isField = false;

        int initArity = code.Arity;
        int initSource = code.Source;
        NameId initStruct = code.Structure;
        uint initField = code.Field;

        CountTraverse();
        CountTraverse();
        uint target = _store.SpinePool[start + initSource];
        int restStart = start + initArity;
        int rest = length - initArity;

        // A full reduction goes to the end of the chain in one step.
        if (fuseFull && rest != 0 && _scratchDepth == 0 && TryChainEnd(target, initStruct, initField, rest, out uint end))
        {
            skipDeltaMemo = true;
            if (!wanted.IsAnonymous && _store.Nodes[end].Kind == ValKind.Lam
                && TryAppliedField(end, restStart, rest, wanted, wantedField, out result))
            {
                isField = true;
                return true;
            }
            result = ApplySpineFromPool(end, restStart, rest);
            return true;
        }

        if (TryExtractProjectedField(target, initStruct, initField, allowDef: fuseFull || rest > 0, allowWhnf: fuseFull, ref restStart, ref rest, out uint fieldVal, out bool usedWhnf))
        {
            if (usedWhnf) skipDeltaMemo = true;

            // Chain through consecutive Abbrev (or any visible in full Whnf) projection wrappers
            // such as HAdd.hAdd -> instHAdd -> Add.add -> Int.instAdd -> Int.add without
            // interning intermediate projection or wrapper applications.
            while (rest > 0 || fuseFull || _store.Nodes[fieldVal].Kind == ValKind.NeuApp)
            {
                ref readonly ValNode fn = ref _store.Nodes[fieldVal];
                if (fn.Kind == ValKind.Lam)
                {
                    if (rest == 0) break;
                    if (!wanted.IsAnonymous && TryAppliedField(fieldVal, restStart, rest, wanted, wantedField, out result))
                    {
                        isField = true;
                        return true;
                    }
                    fieldVal = ApplySpineFromPool(fieldVal, restStart, rest);
                    rest = 0;
                    fn = ref _store.Nodes[fieldVal];
                }

                uint fHead;
                int fStart = 0;
                int fLen = 0;
                if (fn.Kind == ValKind.NeuConst)
                {
                    fHead = fieldVal;
                }
                else if (fn.Kind == ValKind.NeuApp && _store.Nodes[fn.A].Kind == ValKind.NeuConst)
                {
                    fHead = fn.A;
                    fStart = (int)fn.B;
                    fLen = (int)fn.C;
                }
                else break;

                ref readonly ValNode hn = ref _store.Nodes[fHead];
                ConstantInfo? nextInfo = FindConstant(new NameId((int)hn.A));
                if (nextInfo is null || !nextInfo.IsDeltaCandidate
                    || (!fuseFull && nextInfo.Reducibility != ReducibilityKind.Abbrev)
                    || _store.LevelListLen[hn.B] != nextInfo.LevelParams.Length)
                    break;

                int combined = fLen + rest;
                ProjectionCode nextCode = ProjectionOf(nextInfo);
                if (nextCode.Arity == 0 || combined < nextCode.Arity)
                    break;

                int nextArity = nextCode.Arity;
                int nextSource = nextCode.Source;
                NameId nextStruct = nextCode.Structure;
                uint nextField = nextCode.Field;

                if (nextArity < fLen)
                {
                    // `fieldVal` already carries trailing args beyond `nextArity` (e.g. Add.add α inst x y).
                    int innerRestStart = fStart + nextArity;
                    int innerRest = fLen - nextArity;
                    if (!fuseFull && innerRest + rest == 0) break;
                    uint nextTarget = _store.SpinePool[fStart + nextSource];
                    if (!TryExtractProjectedField(nextTarget, nextStruct, nextField, allowDef: true, allowWhnf: fuseFull, ref innerRestStart, ref innerRest, out uint nextFieldVal, out bool nextUsedWhnf))
                        break;

                    Burn();
                    if (nextUsedWhnf || nextInfo.Reducibility != ReducibilityKind.Abbrev) skipDeltaMemo = true;
                    if (rest == 0)
                    {
                        fieldVal = nextFieldVal;
                        restStart = innerRestStart;
                        rest = innerRest;
                    }
                    else
                    {
                        fieldVal = innerRest == 0 ? nextFieldVal : ApplySpineFromPool(nextFieldVal, innerRestStart, innerRest);
                    }
                }
                else
                {
                    int consumed = nextArity - fLen;
                    int nextRest = rest - consumed;
                    if (!fuseFull && nextRest == 0) break;

                    uint nextTarget = nextSource < fLen
                        ? _store.SpinePool[fStart + nextSource]
                        : _store.SpinePool[restStart + (nextSource - fLen)];
                    int curRestStart = restStart + consumed;
                    int curRest = nextRest;
                    if (!TryExtractProjectedField(nextTarget, nextStruct, nextField, allowDef: true, allowWhnf: fuseFull, ref curRestStart, ref curRest, out uint nextFieldVal, out bool nextUsedWhnf))
                        break;

                    Burn();
                    if (nextUsedWhnf || nextInfo.Reducibility != ReducibilityKind.Abbrev) skipDeltaMemo = true;
                    restStart = curRestStart;
                    rest = curRest;
                    fieldVal = nextFieldVal;
                }
            }

            result = rest == 0 ? fieldVal : ApplySpineFromPool(fieldVal, restStart, rest);
            return true;
        }

        uint projection = _store.MkProj(initStruct, initField, target);
        result = rest == 0 ? projection : ApplySpineFromPool(projection, restStart, rest);
        return true;
    }
#else
    private bool TryProjectArgument(ExprId root, int start, int length, out uint result)
    {
        ref ProjectionCode code = ref _projections[root.Value & (uint)(_projections.Length - 1)];
        if (code.Key != root.Value + 1) code = DecodeProjection(root, length);
        if (code.Arity == 0 || length < code.Arity)
        {
            result = 0;
            return false;
        }

        CountTraverse();
        CountTraverse();
        uint projection = _store.MkProj(code.Structure, code.Field, _store.SpinePool[start + code.Source]);
        int rest = length - code.Arity;
        result = rest == 0 ? projection : ApplySpineFromPool(projection, start + code.Arity, rest);
        return true;
    }
#endif

    // A projection can consume one field of a definition returning a
    // constructor without first computing the entire record. Only a full
    // projection may unfold its target. Cheap projections must stay folded.
#if DIESIS_V5
    private bool TryProjectDefinitionWithInfo(
        uint target, ConstantInfo info, NameId structure, uint field, out uint result,
        int restStart, int restLen, bool fuseFull,
        out int consumedRest, out bool usedWhnf, out bool stuckRecProj, bool again = false)
    {
        result = 0;
        consumedRest = 0;
        usedWhnf = false;
        stuckRecProj = false;
        ref readonly ValNode app = ref _store.Nodes[target];
        bool isApp = app.Kind == ValKind.NeuApp;
        bool marked = (app.Meta & ValNode.ProjectedBit) != 0;
        if (app.Memo.WhnfPlus1 != 0 || app.Memo.DeltaOrDomain != 0) return false;
        uint arity = isApp ? app.C : 0u;
#else
    private bool TryProjectDefinition(uint target, NameId structure, uint field, out uint result)
    {
        result = 0;
        ref readonly ValNode app = ref _store.Nodes[target];
        if (app.Kind != ValKind.NeuApp || (app.Meta & ValNode.ProjectedBit) != 0
            || _store.Memos[target].WhnfPlus1 != 0 || _store.Memos[target].DeltaOrDomain != 0)
            return false;
        uint arity = app.C;
        ConstantInfo? info = DeltaTarget(target);
        if (info is null) return false;
#endif
#if DIESIS_V5
        DefProjEntry entry = DefProjFor(info);
        if (entry.Rec is { } recCode)
        {
            if (!isApp || marked || _lastWasDirect) return false;
            RecProjResult r = TryProjectRecDefinition(in app, info, recCode, structure, field, out result);
            if (r == RecProjResult.StuckMajor) stuckRecProj = true;
            return r == RecProjResult.Reduced;
        }
        if (entry.Ctor is not { } ctorCode
            || arity != (uint)ctorCode.Arity
            || ctorCode.Structure != structure
            || field >= (uint)ctorCode.Fields.Length)
            return false;
        if (!ReferenceEquals(FindConstant(ctorCode.CtorInfo.Name), ctorCode.CtorInfo)
            || !ReferenceEquals(FindConstant(ctorCode.IndInfo.Name), ctorCode.IndInfo))
        {
            if (!ReferenceEquals(_env.Find(ctorCode.CtorInfo.Name), ctorCode.CtorInfo)
                || !ReferenceEquals(_env.Find(ctorCode.IndInfo.Name), ctorCode.IndInfo))
                _defProjs[info.Name.Value & (_defProjs.Length - 1)] = default;
            return false;
        }

        // The definition writes this record down itself, so a kept field is what
        // the read below would give. It takes no unfolding a cheap read may not.
        if (marked)
        {
            if (again) goto Select;
            ref FieldRead read = ref FieldReadAt(target, field);
            if (read.Target != target || read.Field != field || read.Generation != _generation || read.Record != 0
                || read.Structure != structure || _scratchDepth != 0)
                return false;
            result = read.Value;
            return true;
        }

    Select:
        ExprId selected = ctorCode.Fields[field];
        Burn();
        uint headVal = isApp ? app.A : target;
        if (!ctorCode.HasLet)
        {
            ref readonly Node selNode = ref _a[selected];
            if (selNode.Tag == ExprKind.BVar && selNode.A < arity)
            {
                result = _store.SpinePool[(int)app.B + (int)(arity - 1 - selNode.A)];
                return true;
            }
            if (selNode.Tag == ExprKind.Const && selNode.B == 0)
            {
                result = _store.MkConstMono(new NameId((int)selNode.A));
                return true;
            }

            uint sub = ctorCode.FieldHasLevelParam[field]
                ? _store.InternSubForConst(info.Name, info.LevelParams, _store.Nodes[headVal].B)
                : ValueStore.EmptySub;

            if (restLen > 0 && selNode.Tag == ExprKind.Lam)
            {
                // Peel leading lambdas of a projected function field (e.g. instHAdd's
                // `fun x y => Add.add α inst x y`) directly against `rest` without
                // allocating an intermediate Lam closure or EnvFrame.
                ExprId inner = selected;
                int peeled = 0;
                while (peeled < restLen && _a[inner].Tag == ExprKind.Lam)
                {
                    inner = new ExprId(_a[inner].B);
                    peeled++;
                }
                int totalRegs = (int)arity + peeled;
                uint[]? rentedRegs = totalRegs <= 32 ? null : ArrayPool<uint>.Shared.Rent(totalRegs);
                Unsafe.SkipInit(out Inline32<uint> revEnvFrame);
                Span<uint> revEnv = rentedRegs is null ? revEnvFrame[..totalRegs] : rentedRegs.AsSpan(0, totalRegs);
                try
                {
                    if (arity > 0)
                        _store.SpinePool.AsSpan((int)app.B, (int)arity).CopyWords(revEnv);
                    _store.SpinePool.AsSpan(restStart, peeled).CopyWords(revEnv[(int)arity..]);

                    // Fast chain: if the peeled body directly applies a projection wrapper
                    // (e.g. instHAdd's `Add.add α inst x y`), project `inst` directly
                    // without interning the intermediate `NeuApp(Add.add, ...)`.
                    if (TryProjectPeeledApp(inner, revEnv, sub, fuseFull, restLen - peeled, out uint chainedVal, out bool chainWhnf))
                    {
                        result = chainedVal;
                        usedWhnf = chainWhnf;
                        consumedRest = peeled;
                        return true;
                    }

                    result = EvalRev(inner, revEnv, sub, NextRevEpoch());
                    consumedRest = peeled;
                    return true;
                }
                finally
                {
                    if (rentedRegs is not null) ArrayPool<uint>.Shared.Return(rentedRegs);
                }
            }

            // Trivial Const fields never duplicate work; compound fields share the
            // materialized record on a second demand.
            if (selNode.Tag != ExprKind.Const)
                _store.Nodes[target].Meta |= ValNode.ProjectedBit;
            result = arity == 0
                ? Eval(selected, ValueStore.EmptyEnv, sub)
                : EvalRev(selected, _store.SpinePool.AsSpan((int)app.B, (int)arity), sub, NextRevEpoch());
            if (selNode.Tag != ExprKind.Const)
            {
                RecordView read = default;
                read.Value = result;
                KeepFieldRead(target, structure, field, in read);
            }
            return true;
        }

        _store.Nodes[target].Meta |= ValNode.ProjectedBit;
        uint letSub = _store.InternSubForConst(info.Name, info.LevelParams, _store.Nodes[headVal].B);
        ExprId body = ctorCode.Body;
        ExprId record = ctorCode.Record;
        if (arity <= 16 && TryLetsRead(body, record, selected, out uint wanted))
        {
            // At most 16 bindings follow the arguments. All of them are registers,
            // so neither an environment nor a closure of a part is made. One that
            // the field does not read is not evaluated.
            Unsafe.SkipInit(out Inline32<uint> frame);
            Span<uint> registers = frame;
            if (arity != 0) _store.SpinePool.AsSpan((int)app.B, (int)arity).CopyWords(registers);
            int count = (int)arity;
            uint epoch = NextRevEpoch();
            for (; body != record; wanted >>= 1)
            {
                ref readonly Node let = ref _a[body];
                body = new ExprId(let.C);
                registers[count] = (wanted & 1) != 0
                    ? EvalRev(new ExprId(let.B), registers[..count], letSub, epoch) : ValueStore.DummyVal;
                count++;
            }
            result = EvalRev(selected, registers[..count], letSub, epoch);
            return true;
        }
        uint env = ValueStore.EmptyEnv;
        for (uint i = 0; i < arity; i++)
            env = _store.EnvPush(env, _store.SpinePool[app.B + i]);
        while (body != record)
        {
            ref readonly Node let = ref _a[body];
            body = new ExprId(let.C);
            uint value = _a.UsesBVar0(body) ? Eval(new ExprId(let.B), env, letSub) : ValueStore.DummyVal;
            env = _store.EnvPush(env, value);
        }
        result = Eval(selected, env, letSub);
        return true;
#else
        ExprId body = info.Value!.Value;
        for (uint i = 0; i < arity; i++)
        {
            ref readonly Node lambda = ref _a[body];
            if (lambda.Tag != ExprKind.Lam) return false;
            body = new ExprId(lambda.B);
        }
        ExprId record = body;
        while (_a[record].Tag == ExprKind.LetE) record = new ExprId(_a[record].C);
        ref readonly Node root = ref _a[record];
        if (root.Tag != ExprKind.App) return false;
        ref readonly Node head = ref _a[new ExprId(root.C)];
        if (head.Tag != ExprKind.Const) return false;
        NameId headName = new((int)head.A);
        ConstructorMeta? ctor = FindVisibleConstructor(headName);
        if (ctor is null || ctor.InductiveName != structure || field >= ctor.NumFields) return false;

        // Count from the right. Require exactly parameters + fields.
        ExprId selected = default;
        ExprId cursor = record;
        for (uint i = ctor.NumParams + ctor.NumFields; i != 0; i--)
        {
            ref readonly Node arg = ref _a[cursor];
            if (arg.Tag != ExprKind.App) return false;
            if (i == ctor.NumParams + field + 1) selected = new ExprId(arg.B);
            cursor = new ExprId(arg.A);
        }
        if (cursor.Value != root.C) return false;

        // A second field demand should share the ordinary materialized record.
        // Otherwise projecting all fields could scan the spine quadratically.
        _store.Nodes[target].Meta |= ValNode.ProjectedBit;
        Burn();
        uint sub = _store.InternSub(info.LevelParams, _store.Nodes[app.A].B);
        uint env = ValueStore.EmptyEnv;
        for (uint i = 0; i < arity; i++)
            env = _store.EnvPush(env, _store.SpinePool[app.B + i]);
        while (body != record)
        {
            ref readonly Node let = ref _a[body];
            body = new ExprId(let.C);
            uint value = _a.UsesBVar0(body) ? Eval(new ExprId(let.B), env, sub) : ValueStore.DummyVal;
            env = _store.EnvPush(env, value);
        }
        result = Eval(selected, env, sub);
        return true;
#endif
    }

#if DIESIS_V5
    // Directly reduce `inner = App(Const(projWrapper), args...)` inside a peeled
    // lambda field (such as `instHAdd`'s `Add.add α inst x y`) without interning
    // the intermediate `NeuApp(Add.add, ...)`.
    private bool TryProjectPeeledApp(
        ExprId inner, ReadOnlySpan<uint> revEnv, uint sub, bool fuseFull, int outerRemRest,
        out uint result, out bool usedWhnf)
    {
        result = 0;
        usedWhnf = false;
        ref readonly Node rootNode = ref _a[inner];
        if (rootNode.Tag != ExprKind.App) return false;
        ExprId headExpr = new(rootNode.C);
        ref readonly Node hn = ref _a[headExpr];
        if (hn.Tag != ExprKind.Const) return false;

        ConstantInfo? nextInfo = FindConstant(new NameId((int)hn.A));
        if (nextInfo is null || !nextInfo.IsDeltaCandidate
            || (!fuseFull && nextInfo.Reducibility != ReducibilityKind.Abbrev)
            || _a.ConstLevels(headExpr).Length != nextInfo.LevelParams.Length)
            return false;

        Unsafe.SkipInit(out Inline16<ExprId> argBufFrame);
        Span<ExprId> argBuf = argBufFrame;
        int first = 16;
        ExprId walk = inner;
        while (true)
        {
            ref readonly Node wn = ref _a[walk];
            if (wn.Tag != ExprKind.App) break;
            if (first == 0) return false;
            argBuf[--first] = new ExprId(wn.B);
            walk = new ExprId(wn.A);
        }
        int argCount = 16 - first;
        ReadOnlySpan<ExprId> argExprs = argBuf[first..];

        ProjectionCode nextCode = ProjectionOf(nextInfo);
        if (nextCode.Arity == 0 || argCount < nextCode.Arity) return false;

        int nextArity = nextCode.Arity;
        int nextSource = nextCode.Source;
        NameId nextStruct = nextCode.Structure;
        uint nextField = nextCode.Field;
        int remCount = argCount - nextArity;
        if (!fuseFull && remCount + outerRemRest == 0) return false;

        uint epoch = NextRevEpoch();
        uint nextTarget = EvalRev(argExprs[nextSource], revEnv, sub, epoch);
        int dummyStart = 0, dummyRest = 0;
        if (!TryExtractProjectedField(nextTarget, nextStruct, nextField, allowDef: true, allowWhnf: fuseFull,
            ref dummyStart, ref dummyRest, out uint fieldVal, out bool nextWhnf))
            return false;

        Burn();
        usedWhnf = nextWhnf || nextInfo.Reducibility != ReducibilityKind.Abbrev;
        if (remCount == 0)
        {
            result = fieldVal;
            return true;
        }
        // Re-acquire a fresh epoch because TryExtractProjectedField may have bumped _revEpoch.
        uint argEpoch = NextRevEpoch();
        if (remCount == 1)
        {
            result = Apply1(fieldVal, EvalRev(argExprs[nextArity], revEnv, sub, argEpoch));
            return true;
        }
        Unsafe.SkipInit(out Inline16<uint> remValsFrame);
        Span<uint> remVals = remCount <= 16 ? remValsFrame[..remCount] : new uint[remCount];
        for (int i = 0; i < remCount; i++)
            remVals[i] = EvalRev(argExprs[nextArity + i], revEnv, sub, argEpoch);
        result = ApplyMany(fieldVal, remVals);
        return true;
    }
#endif
#endif

    private bool TryConstructorField(uint val, NameId structName, uint fieldIdx, out uint fieldVal)
    {
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode n = ref Unsafe.Add(ref nodesBase, (nint)val);
        NameId ctorName;
        int spineStart = 0;
        int spineLen = 0;
        if (n.Kind == ValKind.NeuApp)
        {
            ref readonly ValNode hn = ref Unsafe.Add(ref nodesBase, (nint)n.A);
            if (hn.Kind != ValKind.NeuConst)
            {
                fieldVal = 0;
                return false;
            }
            ctorName = new NameId((int)hn.A);
            spineStart = (int)n.B;
            spineLen = (int)n.C;
        }
        else if (n.Kind == ValKind.NeuConst)
        {
            ctorName = new NameId((int)n.A);
        }
        else if (n.Kind == ValKind.LitRef)
        {
            return TryStringLiteralField(val, structName, fieldIdx, out fieldVal);
        }
        else
        {
            fieldVal = 0;
            return false;
        }

        ConstructorMeta? meta = FindVisibleConstructor(ctorName);
        if (meta is null || meta.InductiveName != structName
            || (uint)spineLen != meta.NumParams + meta.NumFields || fieldIdx >= meta.NumFields)
        {
            fieldVal = 0;
            return false;
        }

        fieldVal = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.SpinePool), spineStart + (int)(meta.NumParams + fieldIdx));
        return true;
    }

    // A string literal reaches a constructor only through its expansion.
    // Out of line, so ordinary field reads carry no reduction in their frame.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryStringLiteralField(uint val, NameId structName, uint fieldIdx, out uint fieldVal)
    {
        if (!TryExpandStrLit(val, out uint asStr))
        {
            fieldVal = 0;
            return false;
        }
        uint reduced = Whnf(asStr);
        ref readonly ValNode n = ref _store.Nodes[reduced];
        if (n.Kind is not (ValKind.NeuApp or ValKind.NeuConst))
        {
            fieldVal = 0;
            return false;
        }
        return TryConstructorField(reduced, structName, fieldIdx, out fieldVal);
    }

    // ---- iota (recursor) reduction ---------------------------------------

#if DIESIS_V5
    private bool TryReduceRec(uint headVal, int spineStart, int spineLen, RecursorMeta rec, out uint result, ConstantInfo? recInfo = null)
    {
        uint recLevelListId = _store.Nodes[headVal].B;
        recInfo ??= FindConstant(rec.Name);
#else
    private bool TryReduceRec(uint headVal, int spineStart, int spineLen, out uint result)
    {
        ref readonly ValNode hn = ref _store.Nodes[headVal];
        NameId recName = new NameId((int)hn.A);
        uint recLevelListId = hn.B;

        RecursorMeta? rec = FindVisibleRecursor(recName);
        if (rec is null || spineLen < rec.Arity)
        {
            result = 0;
            return false;
        }

        ConstantInfo? recInfo = FindConstant(rec.Name);
#endif
        if ((LeanProfile.Renovated && rec.RuleRightHandSides.Length == 0) || recInfo is null || _store.LevelListLen[recLevelListId] != recInfo.LevelParams.Length)
        {
            result = 0;
            return false;
        }

        if (rec.ConstantMinorArity != 0)
        {
            ValNode minor = _store.Nodes[_store.SpinePool[spineStart + rec.MajorPosition - 1]];
            if (minor.Kind == ValKind.Lam
                && rec.TryConstantMinor(_a, new ExprId(minor.A), out ExprId body))
            {
                uint value = Eval(body, ValueStore.EmptyEnv, minor.C);
                result = ApplyMany(value, _store.SpinePool.AsSpan(spineStart + rec.Arity, spineLen - rec.Arity));
                return true;
            }
        }

        uint major = _store.SpinePool[spineStart + rec.MajorPosition];
        if (rec.IsK && TryCanonicalConstructor(rec, major, out uint canonical))
            major = canonical;

        if (rec.WrittenProof == ProofMajor.Never || !IsWrittenProof(rec, major))
            major = Whnf(major);

#if DIESIS_V5
        // Fast zero path for Nat.rec without allocating Nat.zero or looking up its constructor.
        if (_nat is not null && rec.InductiveName == _natName
            && rec.CtorNames.Length == 2 && rec.CtorNames[0] == _nat.Zero && rec.CtorFieldCounts[0] == 0
            && rec.RecursiveFields[0].Length == 0 && rec.MutualCases is null)
        {
            ref readonly ValNode natNode = ref _store.Nodes[major];
            if (natNode.Kind == ValKind.LitNatSmall && natNode.A == 0 && natNode.B == 0)
            {
                uint minorVal = _store.SpinePool[spineStart + (int)(rec.NumParams + rec.NumMotives)];
                int extra = spineLen - rec.Arity;
                result = extra == 0 ? minorVal : ApplySpineFromPool(minorVal, spineStart + rec.Arity, extra);
                return true;
            }
        }

        // A constructor found here is the one read again below for the
        // same value. Literal and structure expansions read afresh.
        ConstructorMeta? seen = null;
        if (TryExpandNatLit(major, out uint expNat)) major = expNat;
        else if (TryExpandStrLit(major, out uint expStr)) major = Whnf(expStr);
        else if ((seen = ConstructorHead(major)) is null
            && TryEtaExpandStructure(rec, major, out uint reassembled))
            major = reassembled;
#else
        if (TryExpandNatLit(major, out uint expNat)) major = expNat;
        else if (TryExpandStrLit(major, out uint expStr)) major = Whnf(expStr);
        else if (!IsConstructorVal(major) && TryEtaExpandStructure(rec, major, out uint reassembled))
            major = reassembled;
#endif

        // Extract constructor head & spine from major.
        ref readonly ValNode mn = ref _store.Nodes[major];
        uint ctorHead;
        int ctorSpineStart = 0;
        int ctorSpineLen = 0;
        if (mn.Kind == ValKind.NeuConst)
        {
            ctorHead = major;
        }
        else if (mn.Kind == ValKind.NeuApp)
        {
            ctorHead = mn.A;
            ctorSpineStart = (int)mn.B;
            ctorSpineLen = (int)mn.C;
            if (_store.Nodes[ctorHead].Kind != ValKind.NeuConst)
            {
                result = 0;
                return false;
            }
        }
        else
        {
            result = 0;
            return false;
        }

        NameId ctorName = new NameId((int)_store.Nodes[ctorHead].A);
#if DIESIS_V5
        ConstructorMeta? ctor = seen ?? FindVisibleConstructor(ctorName);
#else
        ConstructorMeta? ctor = FindVisibleConstructor(ctorName);
#endif
        if (ctor is null || ctor.InductiveName != rec.InductiveName
            || (uint)ctorSpineLen != ctor.NumParams + ctor.NumFields)
        {
            result = 0;
            return false;
        }

        // Find rule index for this constructor.
        int ruleIdx = -1;
        if (ctor.Cidx < (uint)rec.CtorNames.Length && rec.CtorNames[ctor.Cidx] == ctor.Name)
        {
            ruleIdx = (int)ctor.Cidx;
        }
        else
        {
            for (int i = 0; i < rec.CtorNames.Length; i++)
            {
                if (rec.CtorNames[i] == ctor.Name) { ruleIdx = i; break; }
            }
        }
        if (ruleIdx < 0)
        {
            result = 0;
            return false;
        }

        // Fast path for non-recursive rules: apply minor premise directly to fields + trailing args.
        int[] recFields = rec.MutualCases is { } mc && mc.TryGetValue(ctor.Name.Value, out MutualRecursorCase? mcase)
            ? mcase.FieldIndices
            : rec.RecursiveFields[ruleIdx];
        if (recFields.Length == 0)
        {
            int minorOffset = rec.MutualCases is { } mc2 && mc2.TryGetValue(ctor.Name.Value, out MutualRecursorCase? mcase2)
                ? (int)mcase2.MinorIndex
                : (int)ctor.Cidx;
            uint minorVal = _store.SpinePool[spineStart + (int)(rec.NumParams + rec.NumMotives) + minorOffset];
            int extra = spineLen - rec.Arity;
            int totalArgs = (int)ctor.NumFields + extra;
            if (totalArgs == 0)
            {
                result = minorVal;
                return true;
            }

            uint[]? rented = totalArgs <= 32 ? null : ArrayPool<uint>.Shared.Rent(totalArgs);
            Unsafe.SkipInit(out Inline32<uint> callArgsFrame);
            Span<uint> callArgs = rented is null ? callArgsFrame[..totalArgs] : rented.AsSpan(0, totalArgs);
            try
            {
                if (ctor.NumFields > 0)
                    _store.SpinePool.AsSpan(ctorSpineStart + (int)ctor.NumParams, (int)ctor.NumFields).CopyWords(callArgs);
                if (extra > 0)
                    _store.SpinePool.AsSpan(spineStart + rec.Arity, extra).CopyWords(callArgs[(int)ctor.NumFields..]);
                result = ApplyMany(minorVal, callArgs);
                return true;
            }
            finally
            {
                if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
            }
        }

        // General path (recursive, mutual, nested): evaluate kernel-derived RuleRightHandSides[ruleIdx].
        if ((uint)ruleIdx >= (uint)rec.RuleRightHandSides.Length)
        {
            result = 0;
            return false;
        }

#if DIESIS_V5
        if (GetRuleShape(rec, ruleIdx, recInfo) is { } shape && shape.Fields == (int)ctor.NumFields)
        {
            result = ApplyRuleShape(shape, headVal, spineStart, spineLen, ctorSpineStart, ctor, rec);
            return true;
        }
#endif

        if (!_store.TryGetRecRule(rec.Name, ruleIdx, recLevelListId, out uint ruleVal))
        {
            uint subId = _store.InternSub(recInfo.LevelParams, recLevelListId);
            ruleVal = Eval(rec.RuleRightHandSides[ruleIdx], ValueStore.EmptyEnv, subId);
            _store.PutRecRule(rec.Name, ruleIdx, recLevelListId, ruleVal);
        }

        int prefix = (int)(rec.NumParams + rec.NumMotives + rec.NumMinors);
        int trailing = spineLen - rec.Arity;
        int total = prefix + (int)ctor.NumFields + trailing;
        uint[]? rentedAll = total <= 32 ? null : ArrayPool<uint>.Shared.Rent(total);
        Unsafe.SkipInit(out Inline32<uint> allArgsFrame);
        Span<uint> allArgs = rentedAll is null ? allArgsFrame[..total] : rentedAll.AsSpan(0, total);
        try
        {
            _store.SpinePool.AsSpan(spineStart, prefix).CopyWords(allArgs);
            if (ctor.NumFields > 0)
                _store.SpinePool.AsSpan(ctorSpineStart + (int)ctor.NumParams, (int)ctor.NumFields)
                    .CopyWords(allArgs[prefix..]);
            if (trailing > 0)
                _store.SpinePool.AsSpan(spineStart + rec.Arity, trailing)
                    .CopyWords(allArgs[(prefix + (int)ctor.NumFields)..]);
            result = ApplyMany(ruleVal, allArgs);
            return true;
        }
        finally
        {
            if (rentedAll is not null) ArrayPool<uint>.Shared.Return(rentedAll);
        }
    }

#if DIESIS_V5
    // Decoded solely from the checked rule. Never share expression ids across workers.

    private readonly Dictionary<RecursorMeta, RuleShape?[]> _ruleShapes = new(ReferenceEqualityComparer.Instance);

    // The last row read. Consecutive steps usually use the same recursor.
    private RecursorMeta? _shapeRec;
    private RuleShape?[]? _shapeRow;

    private void ClearRuleShapes()
    {
        _shapeRec = null;
        _shapeRow = null;
        if (_ruleShapes.Count > 0) _ruleShapes.Clear();
        if (_recursorCalls is { } calls) Array.Clear(calls);
    }

    private sealed class RuleShape(int prefix, int fields, int minor, int[] hypFields)
    {
        public static readonly RuleShape None = new(0, 0, 0, []);
        public readonly int Prefix = prefix;
        public readonly int Fields = fields;
        public readonly int Minor = minor;
        public readonly int[] HypFields = hypFields;
    }

    private RuleShape? GetRuleShape(RecursorMeta rec, int ruleIdx, ConstantInfo recInfo)
    {
        RuleShape?[]? shapes = _shapeRow;
        if (!ReferenceEquals(rec, _shapeRec) || shapes is null)
        {
            if (!_ruleShapes.TryGetValue(rec, out shapes))
            {
                shapes = new RuleShape?[rec.RuleRightHandSides.Length];
                _ruleShapes[rec] = shapes;
            }
            _shapeRec = rec;
            _shapeRow = shapes;
        }
        RuleShape? shape = shapes[ruleIdx];
        if (shape is null)
        {
            shape = DecodeRuleShape(rec, rec.RuleRightHandSides[ruleIdx], recInfo);
            shapes[ruleIdx] = shape;
        }
        return ReferenceEquals(shape, RuleShape.None) ? null : shape;
    }

    private RuleShape DecodeRuleShape(RecursorMeta rec, ExprId rhs, ConstantInfo recInfo)
    {
        int prefix = (int)(rec.NumParams + rec.NumMotives + rec.NumMinors);
        int lams = 0;
        ExprId body = rhs;
        while (_a.Kind(body) == ExprKind.Lam)
        {
            body = _a.BindingBody(body);
            CountTraverse();
            lams++;
        }
        int fields = lams - prefix;
        if (fields < 0) return RuleShape.None;

        int n = 0;
        ExprId cur = body;
        while (_a.Kind(cur) == ExprKind.App)
        {
            cur = _a.AppFn(cur);
            CountTraverse();
            n++;
        }
        ref readonly Node head = ref _a[cur];
        if (head.Tag != ExprKind.BVar || head.A >= (uint)lams) return RuleShape.None;
        int minor = lams - 1 - (int)head.A;
        if (minor < (int)(rec.NumParams + rec.NumMotives) || minor >= prefix || n < fields)
            return RuleShape.None;

        var args = new ExprId[n];
        ExprId walk = body;
        for (int i = n - 1; i >= 0; i--)
        {
            args[i] = _a.AppArg(walk);
            walk = _a.AppFn(walk);
        }

        for (int k = 0; k < fields; k++)
        {
            ref readonly Node f = ref _a[args[k]];
            if (f.Tag != ExprKind.BVar || f.A != (uint)(lams - 1 - (prefix + k))) return RuleShape.None;
        }

        int hyps = n - fields;
        var hypFields = new int[hyps];
        var hargs = new ExprId[prefix + 1];
        for (int j = 0; j < hyps; j++)
        {
            ExprId h = args[fields + j];
            int m = 0;
            ExprId hc = h;
            while (_a.Kind(hc) == ExprKind.App)
            {
                CountTraverse();
                if (++m > prefix + 1) return RuleShape.None;
                hc = _a.AppFn(hc);
            }
            if (m != prefix + 1) return RuleShape.None;
            for (int i = m - 1; i >= 0; i--)
            {
                hargs[i] = _a.AppArg(h);
                h = _a.AppFn(h);
            }
            ref readonly Node hn = ref _a[h];
            if (hn.Tag != ExprKind.Const || hn.A != (uint)rec.Name.Value) return RuleShape.None;
            ReadOnlySpan<LevelId> levels = _a.ConstLevels(h);
            if (levels.Length != recInfo.LevelParams.Length) return RuleShape.None;
            for (int l = 0; l < levels.Length; l++)
                if (levels[l] != _lv.Param(recInfo.LevelParams[l])) return RuleShape.None;
            for (int i = 0; i < prefix; i++)
            {
                ref readonly Node a = ref _a[hargs[i]];
                if (a.Tag != ExprKind.BVar || a.A != (uint)(lams - 1 - i)) return RuleShape.None;
            }
            ref readonly Node last = ref _a[hargs[prefix]];
            if (last.Tag != ExprKind.BVar) return RuleShape.None;
            int field = lams - 1 - prefix - (int)last.A;
            if ((uint)field >= (uint)fields) return RuleShape.None;
            hypFields[j] = field;
        }
        return new RuleShape(prefix, fields, minor, hypFields);
    }

#if DIESIS_V5
    // Evaluates a body once under an environment and the bindings pushed on it,
    // the last one innermost. If its set of variables is exact, the values it
    // reads become registers, and no environment is made for the bindings.
    private uint EvalBound(ExprId body, uint env, uint sub, ReadOnlySpan<uint> bounds)
    {
        int captured = (int)_a.LooseBVars(body) - bounds.Length;
        if (captured <= 0) return EvalChosen(body, bounds, sub);
        uint support = _a.SupportMask(body);
        if (captured + bounds.Length < 31 && (support & ExprArena.SupportWideBit) == 0)
        {
            Unsafe.SkipInit(out Inline32<uint> frame);
            Span<uint> registers = frame;
            registers = registers[..(captured + bounds.Length)];
            // A variable the body does not read must not hold a stray word.
            // Zero is the value that nothing reads.
            registers[..captured].Clear();
            for (support >>= bounds.Length; support != 0; support &= support - 1)
            {
                int index = BitOperations.TrailingZeroCount(support);
                registers[captured - 1 - index] = _store.EnvLookup(env, (uint)index);
            }
            bounds.CopyWords(registers[captured..]);
            return EvalChosen(body, registers, sub);
        }
        foreach (uint bound in bounds) env = _store.EnvPush(env, bound);
        return Eval(body, env, sub);
    }
#endif

#if DIESIS_V5
    // A call of a recursor as it is written: which argument is the major premise, and
    // what each branch is once the fields and the arguments after the major premise
    // are bound. Read from the term alone. A kept one belongs to the code of a value of
    // this session, whose terms stay, and goes when the session is reset.
    private sealed class RecursorCall(ExprId body, ConstantInfo info, RecursorMeta? rec, ExprId major, ExprId[] trailing, RecursorBranch[] branches)
    {
        internal readonly ExprId Body = body;
        internal readonly ConstantInfo Info = info;
        // Null if the ordinary step has to reduce the call.
        internal readonly RecursorMeta? Rec = rec;
        internal readonly ExprId Major = major;
        internal readonly ExprId[] Trailing = trailing;
        internal readonly RecursorBranch[] Branches = branches;
    }

    private readonly struct RecursorBranch(ExprId body, int bound, uint unused)
    {
        internal readonly ExprId Body = body;
        // How many of its inputs it binds, and which of them it does not use.
        internal readonly int Bound = bound;
        internal readonly uint Unused = unused;
    }

    private const int RecursorCallsKept = 4096;
    private RecursorCall?[]? _recursorCalls;

    // Evaluates what a step of a recursor leads to, which the next step reduces at once.
    // If that is another recursor's call, its major premise tells which branch is
    // needed, and the motive and the other branches need not be built.
    private uint EvalChosen(ExprId body, ReadOnlySpan<uint> revEnv, uint sub)
        => CalledRecursor(body) is { } info ? EvalRecursorCall(body, info, revEnv, sub) : EvalRev(body, revEnv, sub, NextRevEpoch());

    [MethodImpl(NativeCode.Inline)]
    private ConstantInfo? CalledRecursor(ExprId body)
    {
        ref readonly Node n = ref _a[body];
        if (n.Tag != ExprKind.App) return null;
        ref readonly Node head = ref _a[new ExprId(n.C)];
        return head.Tag == ExprKind.Const && FindConstant(new NameId((int)head.A)) is { Kind: ConstantKind.Recursor } info ? info : null;
    }

    // The conditions are those of TryReduceRec, without the rules it has for a proof as major
    // premise, for a constant minor premise and for hypotheses. Whatever does not meet them
    // is built as a whole, and reduced or left as it is by the ordinary step.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalRecursorCall(ExprId body, ConstantInfo info, ReadOnlySpan<uint> given, uint sub)
    {
        Unsafe.SkipInit(out Inline32<uint> frame);
        Span<uint> registers = frame;
        scoped ReadOnlySpan<uint> revEnv = given;
        while (true)
        {
            RecursorCall call = ReadRecursorCall(body, info);
            if (call.Rec is not { } rec) break;

            Burn();
            uint major = Whnf(EvalRev(call.Major, revEnv, sub, NextRevEpoch()));
            ConstructorMeta? ctor = ConstructorHead(major);
            if (ctor is null)
            {
                if (TryExpandNatLit(major, out uint expNat)) major = expNat;
                else if (TryExpandStrLit(major, out uint expStr)) major = Whnf(expStr);
                else if (TryEtaExpandStructure(rec, major, out uint reassembled)) major = reassembled;
                else break;
                if ((ctor = ConstructorHead(major)) is null) break;
            }
            ref readonly ValNode made = ref _store.Nodes[major];
            bool applied = made.Kind == ValKind.NeuApp;
            int fields = (int)ctor.NumFields;
            if (ctor.InductiveName != rec.InductiveName || (applied ? made.C : 0) != ctor.NumParams + ctor.NumFields
                || ctor.Cidx >= (uint)rec.CtorNames.Length || rec.CtorNames[ctor.Cidx] != ctor.Name
                || rec.RecursiveFields[ctor.Cidx].Length != 0 || rec.CtorFieldCounts[ctor.Cidx] != ctor.NumFields) break;

            RecursorBranch branch = call.Branches[ctor.Cidx];
            ExprId[] trailing = call.Trailing;
            int total = fields + trailing.Length;
            if (total != 0)
            {
                int bound = revEnv.Length, first = applied ? (int)made.B + (int)ctor.NumParams : 0;
                if (bound + total > registers.Length) break;
                if (!Unsafe.AreSame(ref MemoryMarshal.GetReference(revEnv), ref MemoryMarshal.GetReference(registers)))
                {
                    revEnv.CopyWords(registers);
                    revEnv = registers[..bound];
                }
                // The fields and then what follows the major premise go to the chosen branch.
                uint epoch = trailing.Length == 0 ? 0 : NextRevEpoch();
                for (int i = 0; i < trailing.Length; i++)
                    registers[bound + fields + i] = EvalRev(trailing[i], revEnv, sub, epoch);
                _store.SpinePool.AsSpan(first, fields).CopyWords(registers[bound..]);
                for (uint unused = branch.Unused; unused != 0; unused &= unused - 1)
                    registers[bound + BitOperations.TrailingZeroCount(unused)] = ValueStore.DummyVal;
                revEnv = registers[..(bound + branch.Bound)];
                if (branch.Bound != total)
                    return ApplyMany(EvalRev(branch.Body, revEnv, sub, NextRevEpoch()), registers.Slice(bound + branch.Bound, total - branch.Bound));
            }
            body = branch.Body;
            if (CalledRecursor(body) is not { } inner) break;
            info = inner;
        }
        return EvalRev(body, revEnv, sub, NextRevEpoch());
    }

    private RecursorCall ReadRecursorCall(ExprId body, ConstantInfo info)
    {
        RecursorCall?[] kept = _recursorCalls ??= new RecursorCall?[RecursorCallsKept];
        ref RecursorCall? place = ref kept[body.Value & (RecursorCallsKept - 1)];
        if (place is { } known && known.Body == body && ReferenceEquals(known.Info, info)) return known;
        RecursorCall read = DecodeRecursorCall(body, info);
        if (body.Value < (uint)_a.ScratchStart) place = read;
        return read;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private RecursorCall DecodeRecursorCall(ExprId body, ConstantInfo info)
    {
        var args = new List<ExprId>();
        ExprId walk = body;
        for (; _a.Kind(walk) == ExprKind.App; walk = _a.AppFn(walk))
        {
            CountTraverse();
            args.Add(_a.AppArg(walk));
        }
        args.Reverse();
        RecursorMeta? rec = _owner.FindRecursor(info.Name);
        int trailing = rec is null ? 0 : args.Count - rec.Arity;
        if (rec is null || trailing < 0 || rec.IsK || rec.WrittenProof != ProofMajor.Never
            || rec.ConstantMinorArity != 0 || rec.MutualCases is not null || rec.RuleRightHandSides.Length == 0
            || rec.NumMinors != (uint)rec.CtorNames.Length
            || _a.ConstLevels(walk).Length != info.LevelParams.Length)
            return new RecursorCall(body, info, null, default, [], []);

        var branches = new RecursorBranch[rec.CtorNames.Length];
        for (int c = 0; c < branches.Length; c++)
        {
            ExprId branch = args[(int)(rec.NumParams + rec.NumMotives) + c];
            int total = (int)rec.CtorFieldCounts[c] + trailing, bound = 0;
            uint unused = 0;
            // More inputs than there is room for are turned down before this is read.
            while (bound < total && bound < 32 && _a.Kind(branch) == ExprKind.Lam)
            {
                CountTraverse();
                branch = _a.BindingBody(branch);
                if (!_a.UsesBVar0(branch)) unused |= 1u << bound;
                bound++;
            }
            branches[c] = new RecursorBranch(branch, bound, unused);
        }
        return new RecursorCall(body, info, rec, args[rec.MajorPosition], [.. args[rec.Arity..]], branches);
    }
#endif

    // Only build a recursive hypothesis if the minor premise consumes it.
    private uint ApplyRuleShape(RuleShape shape, uint headVal, int spineStart, int spineLen,
        int ctorSpineStart, ConstructorMeta ctor, RecursorMeta rec)
    {
        int fields = shape.Fields;
        int hyps = shape.HypFields.Length;
        int trailing = spineLen - rec.Arity;
        int total = fields + hyps + trailing;
        int fieldBase = ctorSpineStart + (int)ctor.NumParams;
        uint fn = _store.SpinePool[spineStart + shape.Minor];
        int pos = 0;
#if DIESIS_V5
        Unsafe.SkipInit(out Inline16<uint> boundsFrame);
        Span<uint> bounds = boundsFrame;
#endif
        while (pos < total && _store.Nodes[fn].Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref _store.Nodes[fn];
            ExprId lamExpr = new ExprId(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
#if DIESIS_V5
            int count = 0;
#endif
            while (pos < total)
            {
                ref readonly Node ln = ref _a[lamExpr];
                if (ln.Tag != ExprKind.Lam) break;
                ExprId bodyExpr = new ExprId(ln.B);
                if (pos < fields + hyps) Burn();
                uint bound = _a.UsesBVar0(bodyExpr)
                    ? RuleArgument(shape, headVal, spineStart, fieldBase, rec.Arity, pos)
                    : ValueStore.DummyVal;
                pos++;
#if DIESIS_V5
                // The rest of a longer chain of binders is applied in another turn.
                bounds[count++] = bound;
                lamExpr = bodyExpr;
                if (count == bounds.Length) break;
#else
                curEnv = _store.EnvPush(curEnv, bound);
                lamExpr = bodyExpr;
#endif
            }
#if DIESIS_V5
            fn = EvalBound(lamExpr, curEnv, lamSub, bounds[..count]);
#else
            fn = Eval(lamExpr, curEnv, lamSub);
#endif
        }

        if (pos == total) return fn;
        int rem = total - pos;
        uint[]? rented = rem <= 32 ? null : ArrayPool<uint>.Shared.Rent(rem);
        Unsafe.SkipInit(out Inline32<uint> restFrame);
        Span<uint> rest = rented is null ? restFrame[..rem] : rented.AsSpan(0, rem);
        try
        {
            for (int i = 0; i < rem; i++)
                rest[i] = RuleArgument(shape, headVal, spineStart, fieldBase, rec.Arity, pos + i);
            if (rem == 1) return _store.MkApp1(fn, rest[0]);
            if (rem == 2) return _store.MkApp2(fn, rest[0], rest[1]);
            return _store.MkApp(fn, rest);
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }

    private uint RuleArgument(RuleShape shape, uint headVal, int spineStart, int fieldBase, int arity, int pos)
    {
        int fields = shape.Fields;
        if (pos < fields) return _store.SpinePool[fieldBase + pos];
        int hyp = pos - fields;
        if (hyp >= shape.HypFields.Length)
            return _store.SpinePool[spineStart + arity + (hyp - shape.HypFields.Length)];

        int prefix = shape.Prefix;
        uint[]? rented = prefix + 1 <= 32 ? null : ArrayPool<uint>.Shared.Rent(prefix + 1);
        Span<uint> args = rented is null ? stackalloc uint[prefix + 1] : rented.AsSpan(0, prefix + 1);
        try
        {
            _store.SpinePool.AsSpan(spineStart, prefix).CopyWords(args);
            args[prefix] = _store.SpinePool[fieldBase + shape.HypFields[hyp]];
            return _store.MkApp(headVal, args);
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }
#endif

#if DIESIS_V5
    // The visible constructor heading a value, or null, with the reads of
    // IsConstructorVal. A caller can reuse it for the unchanged value.
    [MethodImpl(NativeCode.Inline)]
    private ConstructorMeta? ConstructorHead(uint val)
    {
        ref readonly ValNode n = ref _store.Nodes[val];
        uint head = n.Kind == ValKind.NeuApp ? n.A : val;
        ref readonly ValNode hn = ref _store.Nodes[head];
        return hn.Kind == ValKind.NeuConst ? FindVisibleConstructor(new NameId((int)hn.A)) : null;
    }

#endif
    private bool IsConstructorVal(uint val)
    {
        ref readonly ValNode n = ref _store.Nodes[val];
        uint head = n.Kind == ValKind.NeuApp ? n.A : val;
        ref readonly ValNode hn = ref _store.Nodes[head];
        return hn.Kind == ValKind.NeuConst && FindVisibleConstructor(new NameId((int)hn.A)) is not null;
    }

    private bool TryCanonicalConstructor(RecursorMeta rec, uint major, out uint canonical)
    {
        canonical = 0;
        if (rec.CtorNames.Length != 1 || rec.CtorFieldCounts[0] != 0) return false;

        uint majorType;
        try { majorType = Whnf(TypeOf(major)); }
        catch (TypeCheckException) { ResumeAfterFailure(); return false; }

        ref readonly ValNode tn = ref _store.Nodes[majorType];
        uint head;
        int spineStart = 0;
        int spineLen = 0;
        if (tn.Kind == ValKind.NeuConst)
        {
            head = majorType;
        }
        else if (tn.Kind == ValKind.NeuApp)
        {
            head = tn.A;
            spineStart = (int)tn.B;
            spineLen = (int)tn.C;
        }
        else return false;

        ref readonly ValNode hn = ref _store.Nodes[head];
        if (hn.Kind != ValKind.NeuConst || new NameId((int)hn.A) != rec.InductiveName) return false;
        if (spineLen < (int)rec.NumParams) return false;

        uint ctorHead = _store.MkConst(rec.CtorNames[0], hn.B);
        uint ctorApp = rec.NumParams == 0
            ? ctorHead
            : ApplySpineFromPool(ctorHead, spineStart, (int)rec.NumParams);

        try
        {
            if (!IsDefEq(TypeOf(ctorApp), majorType)) return false;
        }
        catch (TypeCheckException) { ResumeAfterFailure(); return false; }

        canonical = ctorApp;
        return true;
    }

    private bool IsWrittenProof(RecursorMeta rec, uint major)
    {
        if (rec.WrittenProof == ProofMajor.Always) return true;
        try { return IsPropVal(TypeOf(major)); }
        catch (TypeCheckException) { ResumeAfterFailure(); return false; }
    }

    private bool TryEtaExpandStructure(RecursorMeta rec, uint val, out uint rebuilt)
    {
        rebuilt = 0;
        NameId inductiveName = rec.InductiveName;
        if (!TryVisibleEtaStructureConstructor(inductiveName, out NameId ctorName)) return false;
        ConstructorMeta? meta = FindVisibleConstructor(ctorName);
        if (meta is null) return false;

        uint type;
        try { type = Whnf(TypeOf(val)); }
        catch (TypeCheckException) { ResumeAfterFailure(); return false; }

        ref readonly ValNode tn = ref _store.Nodes[type];
        uint head;
        int spineStart = 0;
        int spineLen = 0;
        if (tn.Kind == ValKind.NeuConst)
        {
            head = type;
        }
        else if (tn.Kind == ValKind.NeuApp)
        {
            head = tn.A;
            spineStart = (int)tn.B;
            spineLen = (int)tn.C;
        }
        else return false;

        ref readonly ValNode hn = ref _store.Nodes[head];
        if (hn.Kind != ValKind.NeuConst || new NameId((int)hn.A) != inductiveName) return false;
        if (spineLen < (int)meta.NumParams) return false;

        if (!rec.TakesProofsApart && IsPropVal(type)) return false;

        uint ctorHead = _store.MkConst(ctorName, hn.B);
        int total = (int)(meta.NumParams + meta.NumFields);
        if (total == 0) { rebuilt = ctorHead; return true; }

        uint[]? rented = total <= 32 ? null : ArrayPool<uint>.Shared.Rent(total);
        Unsafe.SkipInit(out Inline32<uint> argsFrame);
        Span<uint> args = rented is null ? argsFrame[..total] : rented.AsSpan(0, total);
        try
        {
            if (meta.NumParams > 0)
                _store.SpinePool.AsSpan(spineStart, (int)meta.NumParams).CopyWords(args);
            for (uint i = 0; i < meta.NumFields; i++)
                args[(int)(meta.NumParams + i)] = _store.MkProj(inductiveName, i, val);
            rebuilt = _store.MkApp(ctorHead, args);
            return true;
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }

    // ---- quotient reduction ----------------------------------------------

#if DIESIS_V5
    private bool TryReduceQuot(int majorPos, int funPos, int spineStart, int spineLen, out uint result)
    {
        result = 0;
#else
    private bool TryReduceQuot(uint headVal, int spineStart, int spineLen, out uint result)
    {
        result = 0;
        NameId name = new NameId((int)_store.Nodes[headVal].A);
        (int majorPos, int funPos) = VisibleQuotPositions(name);
        if (majorPos < 0 || spineLen < majorPos + 1) return false;
#endif

        uint major = Whnf(_store.SpinePool[spineStart + majorPos]);
        ref readonly ValNode mn = ref _store.Nodes[major];
        if (mn.Kind != ValKind.NeuApp || mn.C != 3) return false;
        ref readonly ValNode mkHead = ref _store.Nodes[mn.A];
        if (mkHead.Kind != ValKind.NeuConst || !IsVisibleQuotMk(new NameId((int)mkHead.A))) return false;

        uint fnVal = _store.SpinePool[spineStart + funPos];
        uint argVal = _store.SpinePool[mn.B + 2];
        int trailing = spineLen - (majorPos + 1);
        if (trailing == 0)
        {
            result = Apply1(fnVal, argVal);
            return true;
        }

        int total = 1 + trailing;
        uint[]? rented = total <= 32 ? null : ArrayPool<uint>.Shared.Rent(total);
        Span<uint> args = rented is null ? stackalloc uint[total] : rented.AsSpan(0, total);
        try
        {
            args[0] = argVal;
            _store.SpinePool.AsSpan(spineStart + majorPos + 1, trailing).CopyWords(args[1..]);
            result = ApplyMany(fnVal, args);
            return true;
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }

    // ---- Nat & String literal expansion and arithmetic -------------------

    // Nearly every value asked about is a constructor application. The kind is
    // read in line, and only a literal pays for the call.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryExpandNatLit(uint val, out uint result)
    {
        if (_store.Nodes[val].Kind is ValKind.LitNatSmall or ValKind.LitRef) return TryExpandNatLitKnown(val, out result);
        result = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryExpandNatLitKnown(uint val, out uint result)
    {
        result = 0;
        if (_nat is null) return false;
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind == ValKind.LitNatSmall)
        {
            ulong small = ((ulong)n.B << 32) | n.A;
            if (small == 0)
            {
                result = NatZeroVal();
                return true;
            }
            uint pred = _store.MkNatSmall(small - 1);
            Span<uint> one = stackalloc uint[1];
            one[0] = pred;
            result = _store.MkApp(NatSuccVal(), one);
            return true;
        }

        if (n.Kind == ValKind.LitRef)
        {
            LiteralValue lit = _store.RefLiterals[(int)n.A];
            if (lit.Kind != LiteralKind.Nat) return false;
            BigInteger v = lit.AsBigInteger();
            if (v.IsZero)
            {
                result = NatZeroVal();
                return true;
            }
            uint pred = _store.MkLiteral(LiteralValue.Nat(v - 1));
            Span<uint> one = stackalloc uint[1];
            one[0] = pred;
            result = _store.MkApp(NatSuccVal(), one);
            return true;
        }

        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryExpandStrLit(uint val, out uint result)
    {
        if (_store.Nodes[val].Kind is ValKind.LitRef) return TryExpandStrLitKnown(val, out result);
        result = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryExpandStrLitKnown(uint val, out uint result)
    {
        result = 0;
        if (_str is null) return false;
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind != ValKind.LitRef) return false;

        LiteralValue lit = _store.RefLiterals[(int)n.A];
        if (lit.Kind != LiteralKind.Str || lit.Str is null) return false;

        Unsafe.SkipInit(out Inline4<LevelId> zeroSpanFrame);
        Span<LevelId> zeroSpan = zeroSpanFrame[..1];
        zeroSpan[0] = LevelArena.Zero;
        uint zeroList = _store.InternLevelList(zeroSpan);
        uint charTy = _store.MkConst(_str.CharType, ValueStore.EmptyLevelList);
        uint ofNat = _store.MkConst(_str.CharOfNat, ValueStore.EmptyLevelList);
        uint cons = _store.MkConst(_str.ListCons, zeroList);
        uint nil = _store.MkConst(_str.ListNil, zeroList);
        uint strOfList = _store.MkConst(_str.StringOfList, ValueStore.EmptyLevelList);

        var runes = new List<int>();
        foreach (Rune r in lit.Str.EnumerateRunes()) runes.Add(r.Value);

        Unsafe.SkipInit(out Inline4<uint> oneFrame);
        Span<uint> one = oneFrame[..1];
        one[0] = charTy;
        uint list = _store.MkApp(nil, one);

        Unsafe.SkipInit(out Inline4<uint> consArgsFrame);
        Span<uint> consArgs = consArgsFrame[..3];
        consArgs[0] = charTy;
        for (int i = runes.Count - 1; i >= 0; i--)
        {
            one[0] = _store.MkNatSmall((ulong)runes[i]);
            uint ch = _store.MkApp(ofNat, one);
            consArgs[1] = ch;
            consArgs[2] = list;
            list = _store.MkApp(cons, consArgs);
        }

        one[0] = list;
        result = _store.MkApp(strOfList, one);
        return !LeanProfile.Renovated || ExpandsToItsBytes(lit.Str, result);
    }

    private readonly Dictionary<string, bool> _hasItsBytes = new(StringComparer.Ordinal);
    private StringOps? _askedWith;

    // As TypeChecker.ExpandsToItsBytes, which says why.
    // What a remembered answer has read is not noted again. All of it was declared before String.ofList or
    // Char.ofNat or is one of them, and a check without the two has no _str, and a session of its own.
    private bool ExpandsToItsBytes(string text, uint expanded)
    {
        StringOps str = _str!;
        if (!str.WritesBytes) return false;
        if (!ReferenceEquals(_askedWith, str))
        {
            _askedWith = str;
            _hasItsBytes.Clear();
        }

        if (_hasItsBytes.TryGetValue(text, out bool known)) return known;
        _hasItsBytes[text] = false;

        uint zero = _store.InternLevelList([LevelArena.Zero]);
        uint u8 = _store.MkConst(str.ByteType, ValueStore.EmptyLevelList);
        uint ofNat = _store.MkConst(str.UInt8OfNat, ValueStore.EmptyLevelList);
        uint cons = _store.MkConst(str.ListCons, zero);
        uint list = _store.MkApp(_store.MkConst(str.ListNil, zero), [u8]);
        byte[] bytes = Encoding.UTF8.GetBytes(text);
        for (int i = bytes.Length - 1; i >= 0; i--)
            list = _store.MkApp(cons, [u8, _store.MkApp(ofNat, [_store.MkNatSmall(bytes[i])]), list]);
        uint array = _store.MkApp(_store.MkConst(str.ArrayMk, zero), [u8, list]);
        uint whole = _store.MkApp(_store.MkConst(str.ByteArrayMk, ValueStore.EmptyLevelList), [array]);

        bool same;
        try { same = IsDefEq(_store.MkProj(str.StringType, 0, expanded), whole); }
        catch (TypeCheckException) { ResumeAfterFailure(); same = false; }
        catch
        {
            _hasItsBytes.Remove(text);
            throw;
        }

        _hasItsBytes[text] = same;
        return same;
    }

    private bool TryNatValueSmall(uint val, out ulong small)
    {
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind == ValKind.LitNatSmall)
        {
            small = ((ulong)n.B << 32) | n.A;
            return true;
        }
        if (n.Kind == ValKind.NeuConst && new NameId((int)n.A) == _nat!.Zero)
        {
            small = 0;
            return true;
        }
        small = 0;
        return false;
    }

    private bool TryNatValue(uint val, out BigInteger value)
    {
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind == ValKind.LitNatSmall)
        {
            value = ((ulong)n.B << 32) | n.A;
            return true;
        }
        if (n.Kind == ValKind.LitRef)
        {
            LiteralValue lit = _store.RefLiterals[(int)n.A];
            if (lit.Kind == LiteralKind.Nat)
            {
                value = lit.AsBigInteger();
                return true;
            }
            value = default;
            return false;
        }
        if (n.Kind == ValKind.NeuConst && new NameId((int)n.A) == _nat!.Zero)
        {
            value = BigInteger.Zero;
            return true;
        }
        value = default;
        return false;
    }

    private bool TryReduceNatOp(uint val, out uint result)
    {
        result = 0;
        if (_nat is null) return false;
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind != ValKind.NeuApp) return false;

        ref readonly ValNode hn = ref _store.Nodes[n.A];
        if (hn.Kind != ValKind.NeuConst) return false;

        NameId op = new NameId((int)hn.A);
        int spineStart = (int)n.B;
        int spineLen = (int)n.C;

#if DIESIS_V5
        if (spineLen == 1 && op == _nat.Succ) return ReduceSuccessor(spineStart, out result);
        return spineLen == 2 && IsAcceleratedNatOp(op) && ReduceBinary(op, spineStart, out result);
    }

    private bool ReduceSuccessor(int spineStart, out uint result)
    {
        result = 0;
#else
        if (spineLen == 1 && op == _nat.Succ)
        {
#endif
            uint argW = Whnf(_store.SpinePool[spineStart]);
            if (TryNatValueSmall(argW, out ulong s) && s < ulong.MaxValue)
            {
                result = _store.MkNatSmall(s + 1);
                return true;
            }
            if (!TryNatValue(argW, out BigInteger big)) return false;
            result = _store.MkLiteral(LiteralValue.Nat(SizedNat(big + 1)));
            return true;
        }

#if DIESIS_V5
    private bool ReduceBinary(NameId op, int spineStart, out uint result)
    {
        result = 0;
#else
        if (spineLen != 2 || !IsAcceleratedNatOp(op)) return false;
#endif

        uint aW = Whnf(_store.SpinePool[spineStart]);
        uint bW = Whnf(_store.SpinePool[spineStart + 1]);

        if (TryNatValueSmall(aW, out ulong sx) && TryNatValueSmall(bW, out ulong sy))
        {
            if (TryComputeNatOpSmall(op, sx, sy, out result))
                return true;
        }

        if (!TryNatValue(aW, out BigInteger x) || !TryNatValue(bW, out BigInteger y))
            return false;

        result = ComputeNatOpBig(op, x, y);
        return true;
    }

    private bool TryComputeNatOpSmall(NameId op, ulong x, ulong y, out uint result)
    {
        if (op == _nat!.Add)
        {
            ulong sum = unchecked(x + y);
            if (sum >= x) { result = _store.MkNatSmall(sum); return true; }
            result = 0; return false;
        }
        if (op == _nat.Sub) { result = _store.MkNatSmall(x > y ? x - y : 0UL); return true; }
        if (op == _nat.Mul)
        {
            if (x == 0 || y == 0) { result = _store.MkNatSmall(0); return true; }
            if (x <= ulong.MaxValue / y) { result = _store.MkNatSmall(x * y); return true; }
            result = 0; return false;
        }
        if (op == _nat.Div) { result = _store.MkNatSmall(y == 0 ? 0UL : x / y); return true; }
        if (op == _nat.Mod) { result = _store.MkNatSmall(y == 0 ? x : x % y); return true; }
        if (op == _nat.Beq) { result = BoolVal(x == y); return true; }
        if (op == _nat.Ble) { result = BoolVal(x <= y); return true; }
        if (op == _nat.Land) { result = _store.MkNatSmall(x & y); return true; }
        if (op == _nat.Lor) { result = _store.MkNatSmall(x | y); return true; }
        if (op == _nat.Xor) { result = _store.MkNatSmall(x ^ y); return true; }
        if (op == _nat.ShiftRight) { result = _store.MkNatSmall(y >= 64 ? 0UL : x >> (int)y); return true; }
        if (op == _nat.ShiftLeft)
        {
            if (x == 0 || y == 0) { result = _store.MkNatSmall(x); return true; }
            if (y < 64 && ((x << (int)y) >> (int)y) == x)
            {
                result = _store.MkNatSmall(x << (int)y);
                return true;
            }
            result = 0; return false;
        }
        result = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ComputeNatOpBig(NameId op, BigInteger x, BigInteger y)
    {
        if (op == _nat!.Add) return _store.MkLiteral(LiteralValue.Nat(SizedNat(LargeNat.Add(x, y))));
        if (op == _nat.Mul) return _store.MkLiteral(LiteralValue.Nat(SizedNat(MultiplyNat(x, y))));
        if (op == _nat.Sub) return _store.MkLiteral(LiteralValue.Nat(x > y ? LargeNat.Subtract(x, y) : BigInteger.Zero));
        if (op == _nat.Div) return _store.MkLiteral(LiteralValue.Nat(y.IsZero ? BigInteger.Zero : x / y));
        if (op == _nat.Mod) return _store.MkLiteral(LiteralValue.Nat(y.IsZero ? x : x % y));
        if (op == _nat.Gcd) return _store.MkLiteral(LiteralValue.Nat(BigInteger.GreatestCommonDivisor(x, y)));
        if (op == _nat.Pow) return _store.MkLiteral(LiteralValue.Nat(PowNat(x, y)));
        if (op == _nat.Beq) return BoolVal(x == y);
        if (op == _nat.Ble) return BoolVal(x <= y);
        if (op == _nat.Land) return _store.MkLiteral(LiteralValue.Nat(LargeNat.And(x, y)));
        if (op == _nat.Lor) return _store.MkLiteral(LiteralValue.Nat(LargeNat.Or(x, y)));
        if (op == _nat.Xor) return _store.MkLiteral(LiteralValue.Nat(LargeNat.Xor(x, y)));
        if (op == _nat.ShiftLeft) return _store.MkLiteral(LiteralValue.Nat(ShiftLeftNat(x, y)));
        if (op == _nat.ShiftRight) return _store.MkLiteral(LiteralValue.Nat(ShiftRightNat(x, y)));
        throw new InvalidOperationException("Not an accelerated Nat operation.");
    }

#if DIESIS_V5
    // One bit per low six bits of each admitted operation name. A clear bit
    // rules a name out, a set bit still needs the exact comparison below.
    // The mask belongs to the NatOps record it was built from.
    private NatOps? _natMaskOwner;
    private ulong _natMask;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsAcceleratedNatOp(NameId op)
    {
        NatOps? nat = _nat;
        if (nat is null) return false;
        if (!ReferenceEquals(_natMaskOwner, nat)) RefreshNatMask(nat);
        return ((_natMask >> (op.Value & 63)) & 1) != 0 && IsAcceleratedNatOpExact(nat, op);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void RefreshNatMask(NatOps nat)
    {
        ulong mask = 0;
        foreach (NameId name in (ReadOnlySpan<NameId>)[nat.Add, nat.Sub, nat.Mul, nat.Div, nat.Mod, nat.Pow, nat.Gcd,
            nat.Beq, nat.Ble, nat.Land, nat.Lor, nat.Xor, nat.ShiftLeft, nat.ShiftRight])
        {
            if (!name.IsNone) mask |= 1UL << (name.Value & 63);
        }
        _natMask = mask;
        _natMaskOwner = nat;
    }

    private static bool IsAcceleratedNatOpExact(NatOps nat, NameId op)
        => op == nat.Add || op == nat.Sub || op == nat.Mul || op == nat.Div
         || op == nat.Mod || op == nat.Pow || op == nat.Gcd
         || op == nat.Beq || op == nat.Ble
         || op == nat.Land || op == nat.Lor || op == nat.Xor
         || op == nat.ShiftLeft || op == nat.ShiftRight;
#else
    private bool IsAcceleratedNatOp(NameId op)
        => _nat is not null
        && (op == _nat.Add || op == _nat.Sub || op == _nat.Mul || op == _nat.Div
         || op == _nat.Mod || op == _nat.Pow || op == _nat.Gcd
         || op == _nat.Beq || op == _nat.Ble
         || op == _nat.Land || op == _nat.Lor || op == _nat.Xor
         || op == _nat.ShiftLeft || op == _nat.ShiftRight);
#endif

    private BigInteger SizedNat(BigInteger value)
    {
        RequireNatSize(TypeChecker.NatBytes(value));
        return value;
    }

    private void RequireNatSize(long bytes)
    {
        long max = _owner.MaxNatBytes;
        if (bytes > max)
            throw new BudgetExceededException(
                $"A numeral of {bytes:N0} bytes exceeds the largest the kernel computes ({max:N0} bytes).");
    }

    private BigInteger MultiplyNat(BigInteger x, BigInteger y)
    {
        if (!x.IsZero && !y.IsZero)
        {
            long bytes = (long)x.GetByteCount(isUnsigned: true) + y.GetByteCount(isUnsigned: true);
            RequireNatSize(bytes - 1);
        }
        // Most large products have a power of two as one factor.
        if (y.IsPowerOfTwo) return x << checked((int)(y.GetBitLength() - 1));
        if (x.IsPowerOfTwo) return y << checked((int)(x.GetBitLength() - 1));
        return LargeNat.Multiply(x, y);
    }

    private static long CountArgument(BigInteger count, string operation)
    {
        if (count > uint.MaxValue)
            throw new BudgetExceededException(
                $"The second argument of {operation} does not fit an unsigned 32-bit integer.");
        return (long)count;
    }

    private BigInteger PowNat(BigInteger x, BigInteger y)
    {
        long k = CountArgument(y, "Nat.pow");
        if (k == 0) return BigInteger.One;
        if (x.IsZero || x.IsOne) return x;

        long size = TypeChecker.NatBytes(x);
        long max = _owner.MaxNatBytes;
        if (size > max / k)
            throw new BudgetExceededException(
                $"Nat.pow with a base of {size:N0} bytes and exponent {k:N0} would exceed the " +
                $"largest numeral the kernel computes ({max:N0} bytes).");
        // Squaring its way up to a power of two takes most of the time this
        // kernel spends on large numerals. The result is a single bit.
        if (x.IsPowerOfTwo)
        {
            long shift = (x.GetBitLength() - 1) * k;
            if (shift <= int.MaxValue) return BigInteger.One << (int)shift;
        }
        return BigInteger.Pow(x, checked((int)k));
    }

    private BigInteger ShiftLeftNat(BigInteger x, BigInteger shift)
    {
        if (x.IsZero) return x;
        long k = CountArgument(shift, "Nat.shiftLeft");
        RequireNatSize(TypeChecker.NatBytes(x) + k / 8 + 1);
        return x << checked((int)k);
    }

    private static BigInteger ShiftRightNat(BigInteger x, BigInteger shift)
    {
        if (shift >= x.GetBitLength()) return BigInteger.Zero;
        return x >> (int)shift;
    }
}
