using System;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

internal sealed partial class ValueChecker
{
    private enum Verdict : byte
    {
        Unknown = 0,
        Equal = 1,
        Different = 2,
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static Verdict Decided(bool equal) => equal ? Verdict.Equal : Verdict.Different;

#if DIESIS_V5
    // Identical values and remembered equalities return without the
    // frame of the full comparison. The miss path reuses the key and slot.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsDefEq(uint t, uint s)
    {
        if (t == s) return true;
        ulong pair = ValueStore.ConversionKey(t, s);
        ValueStore.Conversion prior = _store.LookupConversion(pair, out int slot);
        return prior == ValueStore.Conversion.Equal || IsDefEqMiss(t, s, pair, slot, prior);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool IsDefEqMiss(uint t, uint s, ulong pair, int slot, ValueStore.Conversion prior)
    {
#else
    private bool IsDefEq(uint t, uint s)
    {
        if (t == s) return true;
#endif
#if DIESIS_V5
        // A fresh pair needs no check of the current speculation mode.
        if (prior != ValueStore.Conversion.Unknown && !_eagerReduce
            && (prior == ValueStore.Conversion.Failed || _earlyDeadline != long.MaxValue)) return false;
#elif DIESIS_V3
        ulong pair = ValueStore.ConversionKey(t, s);
        ValueStore.Conversion prior = _store.LookupConversion(pair);
        if (prior == ValueStore.Conversion.Equal) return true;
        bool speculative = _earlyDeadline != long.MaxValue;
        if (!_eagerReduce && (prior == ValueStore.Conversion.Failed
            || (speculative && prior == ValueStore.Conversion.Speculative))) return false;
#else
        if (_store.HasDefEqPos(t, s)) return true;
        // A failed speculative comparison can save another attempt during an
        // early argument check. Ordinary conversion must still try the pair.
        bool speculative = _earlyDeadline != long.MaxValue;
        if (!_eagerReduce && _store.HasDefEqNeg(t, s, speculative)) return false;
#endif
        bool outerAbsent = _absentRead;
        _absentRead = false;
        bool equal = IsDefEqBody(t, s);
        bool hadAbsent = _absentRead;
        _absentRead = outerAbsent | hadAbsent;

#if DIESIS_V5
        // A recursive call can have replaced the entry. Only keep the
        // key and fixed-table slot across recursion and publish once closed.
        if (!hadAbsent)
        {
            if (equal) _store.RememberConversionAt(slot, pair, ValueStore.Conversion.Equal);
            else if (!_eagerReduce)
            {
                ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
                if (Unsafe.Add(ref nodesBase, (nuint)t).Kind != ValKind.Lam
                    && Unsafe.Add(ref nodesBase, (nuint)s).Kind != ValKind.Lam)
                {
                    // Nested speculation restores its deadline in finally. Only
                    // a failed comparison needs to retain this distinction.
                    bool speculative = _earlyDeadline != long.MaxValue;
                    _store.RememberConversionAt(slot, pair, speculative ? ValueStore.Conversion.Speculative : ValueStore.Conversion.Failed);
                }
            }
        }
#elif DIESIS_V3
        // A recursive call can have replaced the entry. Only keep the
        // key across recursion and publish once the obligation is closed.
        if (!hadAbsent)
        {
            if (equal) _store.RememberConversion(pair, ValueStore.Conversion.Equal);
            else if (!_eagerReduce && _store.Nodes[t].Kind != ValKind.Lam && _store.Nodes[s].Kind != ValKind.Lam)
                _store.RememberConversion(pair, speculative ? ValueStore.Conversion.Speculative : ValueStore.Conversion.Failed);
        }
#else
        if (equal)
        {
            if (!hadAbsent) _store.PutDefEqPos(t, s);
        }
        else if (!hadAbsent && !_eagerReduce
            && _store.Nodes[t].Kind != ValKind.Lam && _store.Nodes[s].Kind != ValKind.Lam)
        {
            // An interrupted comparison unwinds past this point without writing.
            _store.PutDefEqNeg(t, s, speculative);
        }
#endif
        return equal;
    }

    // For b >= 2, b^n has at least n+1 bits. This can disprove a
    // comparison even when the exponent is too large for native reduction.
    private bool PowerExceedsLiteral(uint power, uint other)
    {
        ValNode app = _store.Nodes[power];
        return app.Kind == ValKind.NeuApp && app.C == 2 && IsConstVal(app.A, _nat!.Pow)
            && TryNatValue(_store.SpinePool[app.B + 1], out BigInteger exponent)
            && exponent > uint.MaxValue
            && TryNatValue(_store.SpinePool[app.B], out BigInteger radix) && radix > 1
            && TryNatValue(other, out BigInteger literal) && exponent >= literal.GetBitLength();
    }

#if DIESIS_V5
    // One caller. Its frame and the comparison's share one prolog.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
#endif
    private bool IsDefEqBody(uint t, uint s)
    {
        Burn();

#if DIESIS_V5
        // IsDefEq already handled identical ids. QuickIsDefEq only applies
        // when both values have non-neutral kinds (Sort..ForallLam <= 7).
        ref ValNode nodesBase0 = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode left = ref Unsafe.Add(ref nodesBase0, (nuint)t);
        ref readonly ValNode right = ref Unsafe.Add(ref nodesBase0, (nuint)s);
        ValKind leftKind = left.Kind;
        ValKind rightKind = right.Kind;
        if (((byte)leftKind | (byte)rightKind) <= (byte)ValKind.ForallLam)
        {
            Verdict quick = QuickIsDefEq(t, s);
            if (quick != Verdict.Unknown) return quick == Verdict.Equal;
        }
        // A power is an application. A numeral is a literal or Nat.zero.
        // Only mixed pairs need the check, and only in one orientation.
        if (LeanProfile.Renovated)
        {
            bool leftApp = leftKind == ValKind.NeuApp;
            if (leftApp != (rightKind == ValKind.NeuApp)
                && _nat is { Pow.IsAnonymous: false })
            {
                ValKind otherKind = leftApp ? rightKind : leftKind;
                if (otherKind is ValKind.LitNatSmall or ValKind.LitRef or ValKind.NeuConst
                    && (leftApp ? PowerExceedsLiteral(t, s) : PowerExceedsLiteral(s, t))) return false;
            }
        }

        uint wt = left.Memo.WhnfPlus1;
        if (wt != 0 && wt == right.Memo.WhnfPlus1) return true;
#else
        Verdict quick = QuickIsDefEq(t, s);
        if (quick != Verdict.Unknown) return quick == Verdict.Equal;
        if (LeanProfile.Renovated && _nat is { Pow.IsAnonymous: false }
            && (PowerExceedsLiteral(t, s) || PowerExceedsLiteral(s, t))) return false;
        uint wt = _store.Memos[t].WhnfPlus1;
        if (wt != 0 && wt == _store.Memos[s].WhnfPlus1) return true;
#endif

#if DIESIS_V3
#if !DIESIS_V5
        ref readonly ValNode left = ref _store.Nodes[t];
        ref readonly ValNode right = ref _store.Nodes[s];
#endif
#if DIESIS_V5
        ConstantInfo? knownSameDelta = null;
#endif
        if (left.Kind == ValKind.NeuApp && right.Kind == ValKind.NeuApp
            && left.A == right.A && left.C == right.C)
        {
#if DIESIS_V5
            int firstDiff = _store.FirstDiffCongruent(in left, in right, out var miss);
            if (firstDiff < 0) return true;
            ref readonly ValNode head = ref _store.Nodes[left.A];
            if (head.Kind == ValKind.NeuConst)
            {
                ConstantInfo? info = FindConstant(new NameId((int)head.A));
                if (info is not null)
                {
                    if (info.LevelParams.Length == _store.LevelListLen[head.B])
                    {
                        if (info.Kind is ConstantKind.Inductive or ConstantKind.Constructor or ConstantKind.Axiom
                            && VisibleNotProof(info, (int)left.C))
                            return CompareRigidSpines(t, s, info, firstDiff, in miss);
                        if (info.IsDeltaCandidate)
                        {
                            // Only reuse the actual result of unfolding each application.
                            // Zero and one encode missing and blocked steps. Successful
                            // conversions through a third term need not be transitive.
                            uint delta = left.Memo.DeltaOrDomain;
                            if (delta >= 2 && delta == right.Memo.DeltaOrDomain) return true;
                            if (ArgumentsEqualWithinSteps(t, s, info, firstDiff)) return true;
                            knownSameDelta = info;
                        }
                    }
                    if (info.Kind == ConstantKind.Recursor)
                    {
                        if (SameDefinitionApplied(t, s) && ArgumentsEqualWithinSteps(t, s, null, firstDiff))
                            return true;
                    }
                }
            }
            else if (head.Kind == ValKind.NeuLocal && head.B != ValueStore.DummyVal
                && TypeValIsStaticallyNotProp(head.B))
            {
                return CompareRigidSpines(t, s, null, firstDiff, in miss);
            }
            else if (head.Kind == ValKind.NeuProj && ArgumentsEqualWithinSteps(t, s, null, firstDiff))
            {
                return true;
            }
#else
            if (KnownCongruent(in left, in right)) return true;
            if (IsRigidFamily(left.A, left.C))
                return CompareFamily(t, s);
#endif
        }
#if DIESIS_V5
        else if (leftKind == ValKind.NeuProj && rightKind == ValKind.NeuProj && left.A == right.A && left.B == right.B)
        {
            if (ArgumentsEqualWithinSteps(t, s, null)) return true;
        }
        else if (leftKind == ValKind.NeuApp && rightKind == ValKind.NeuApp && left.C == right.C)
        {
            // left.A != right.A here; SameDefinitionApplied holds only for matching NeuProj heads.
            ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
            ref readonly ValNode ht = ref Unsafe.Add(ref nodesRef, (nuint)left.A);
            ref readonly ValNode hs = ref Unsafe.Add(ref nodesRef, (nuint)right.A);
            if (ht.Kind == ValKind.NeuProj && hs.Kind == ValKind.NeuProj
                && ht.A == hs.A && ht.B == hs.B
                && ArgumentsEqualWithinSteps(t, s, null))
                return true;
        }
#else
        if (SameDefinitionApplied(t, s) && ArgumentsEqualWithinSteps(t, s))
            return true;
#endif
#else
        if (SameDefinitionApplied(t, s) && ArgumentsEqualWithinSteps(t, s))
            return true;
#endif

#if DIESIS_V5
        return IsDefEqBodyTail(t, s, knownSameDelta);
    }

    // The rules after the congruence checks. Most comparisons end before
    // them, so their locals, out arguments and zeroed references stay out
    // of the frame of the common path. The kinds read here are the same
    // records' kinds: a node's kind and openness never change once interned.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool IsDefEqBodyTail(uint t, uint s, ConstantInfo? knownSameDelta)
    {
        ref ValNode nodesTail = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode left = ref Unsafe.Add(ref nodesTail, (nuint)t);
        ref readonly ValNode right = ref Unsafe.Add(ref nodesTail, (nuint)s);
        ValKind leftKind = left.Kind;
        ValKind rightKind = right.Kind;
#endif

        // Closed ground Boolean reflection checks (`decide p = true` / `false`, both orientations):
        // selected purely by the syntactic shape of the pair (never by store fill, session budget,
        // thread count, or declaration order). A call-by-name Krivine closure stack avoids eagerly
        // building discarded proof/type/instance arguments and reclaims intermediate frames in O(1).
        if (UseClosedBoolMachine && _nat is not null)
        {
#if DIESIS_V5
            if (rightKind == ValKind.NeuConst && !left.IsOpen)
            {
                if (IsConstVal(s, _nat.BoolTrue))
                    return TryDefEqClosedBool(t, s, _nat.BoolTrue);
                if (IsConstVal(s, _nat.BoolFalse))
                    return TryDefEqClosedBool(t, s, _nat.BoolFalse);
            }
            if (leftKind == ValKind.NeuConst && !right.IsOpen)
            {
                if (IsConstVal(t, _nat.BoolTrue))
                    return TryDefEqClosedBool(s, t, _nat.BoolTrue);
                if (IsConstVal(t, _nat.BoolFalse))
                    return TryDefEqClosedBool(s, t, _nat.BoolFalse);
            }
#else
            if (!_store.IsOpen(t))
            {
                if (IsConstVal(s, _nat.BoolTrue))
                    return TryDefEqClosedBool(t, s, _nat.BoolTrue);
                if (IsConstVal(s, _nat.BoolFalse))
                    return TryDefEqClosedBool(t, s, _nat.BoolFalse);
            }
            if (!_store.IsOpen(s))
            {
                if (IsConstVal(t, _nat.BoolTrue))
                    return TryDefEqClosedBool(s, t, _nat.BoolTrue);
                if (IsConstVal(t, _nat.BoolFalse))
                    return TryDefEqClosedBool(s, t, _nat.BoolFalse);
            }
#endif
        }

#if DIESIS_V5
        ConstantInfo? leftInfo = null;
        ConstantInfo? rightInfo = null;
#endif
        if (LeanProfile.EarlyProofIrrelevance)
        {
#if DIESIS_V5
            // Keep the declarations found by static proof classification.
            // Only a shared delta head is known in advance. Otherwise preserve
            // left-to-right short circuiting, including all visibility checks.
            bool skipProofCheck = knownSameDelta is not null
                ? ConstAppStaticallyNotProofWithInfo(knownSameDelta, in left)
                    || ConstAppStaticallyNotProofWithInfo(knownSameDelta, in right)
                : (leftKind <= ValKind.ForallLam && leftKind != ValKind.Lam)
                    || (rightKind <= ValKind.ForallLam && rightKind != ValKind.Lam)
                    || StaticallyNotProof(t, out leftInfo) || StaticallyNotProof(s, out rightInfo);
            if (!skipProofCheck)
            {
                Verdict early = CompareProofTypes(t, s);
                if (early != Verdict.Unknown) return early == Verdict.Equal;
            }
#else
            Verdict early = IsDefEqProofIrrelevant(t, s);
            if (early != Verdict.Unknown) return early == Verdict.Equal;
#endif
        }

#if DIESIS_V5
        uint tn, sn;
        ConstantInfo? dt, ds;
        if (knownSameDelta is not null)
        {
            // A visible DeltaCandidate (Definition or Theorem) cannot take a WhnfCore step.
            tn = t;
            sn = s;
            dt = knownSameDelta;
            ds = knownSameDelta;
            if (!_absentRead)
            {
                ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
                Unsafe.Add(ref nodesBase, (nuint)t).Memo.WhnfCorePlus1 = t + 1;
                Unsafe.Add(ref nodesBase, (nuint)s).Memo.WhnfCorePlus1 = s + 1;
            }
        }
        else
        {
            tn = WhnfCoreCheapAndDelta(t, out dt, leftInfo);
            sn = WhnfCoreCheapAndDelta(s, out ds, rightInfo);

            if (tn != t || sn != s)
            {
                if (tn == sn) return true;
                ref ValNode nb = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
                if (((byte)Unsafe.Add(ref nb, (nuint)tn).Kind | (byte)Unsafe.Add(ref nb, (nuint)sn).Kind) <= (byte)ValKind.ForallLam)
                {
                    Verdict qn = QuickIsDefEq(tn, sn);
                    if (qn != Verdict.Unknown) return qn == Verdict.Equal;
                }
            }
        }

        if (!LeanProfile.EarlyProofIrrelevance)
        {
            ref ValNode nb = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
            ValKind ktn = Unsafe.Add(ref nb, (nuint)tn).Kind;
            ValKind ksn = Unsafe.Add(ref nb, (nuint)sn).Kind;
            if (!((ktn <= ValKind.ForallLam && ktn != ValKind.Lam)
                || (ksn <= ValKind.ForallLam && ksn != ValKind.Lam)))
            {
                Verdict irrelevant = IsDefEqProofIrrelevant(tn, sn);
                if (irrelevant != Verdict.Unknown) return irrelevant == Verdict.Equal;
            }
        }

        Verdict lazy = LazyDeltaReduction(ref tn, ref sn, dt, ds);
#else
        uint tn = WhnfCore(t, cheapProj: true);
        uint sn = WhnfCore(s, cheapProj: true);

        if (tn != t || sn != s)
        {
            Verdict qn = QuickIsDefEq(tn, sn);
            if (qn != Verdict.Unknown) return qn == Verdict.Equal;
        }

        if (!LeanProfile.EarlyProofIrrelevance)
        {
            Verdict irrelevant = IsDefEqProofIrrelevant(tn, sn);
            if (irrelevant != Verdict.Unknown) return irrelevant == Verdict.Equal;
        }

        Verdict lazy = LazyDeltaReduction(ref tn, ref sn);
#endif
        if (lazy != Verdict.Unknown) return lazy == Verdict.Equal;

        // Stuck NeuConst vs NeuConst.
        ref readonly ValNode ntn = ref _store.Nodes[tn];
        ref readonly ValNode nsn = ref _store.Nodes[sn];
        if (ntn.Kind == ValKind.NeuConst && nsn.Kind == ValKind.NeuConst
            && ntn.A == nsn.A && LevelsEquiv(ntn.B, nsn.B))
            return true;

        // Stuck NeuProj vs NeuProj.
        if (ntn.Kind == ValKind.NeuProj && nsn.Kind == ValKind.NeuProj
            && ntn.A == nsn.A && ntn.B == nsn.B)
        {
            uint tc = ntn.C;
            uint sc = nsn.C;
            if (LazyDeltaProjReduction(ref tc, ref sc, new NameId((int)ntn.A), ntn.B))
                return true;
        }

        // Full WhnfCore (reducing projections with delta on their target).
        uint tnn = WhnfCore(tn, cheapProj: false);
        uint snn = WhnfCore(sn, cheapProj: false);
        if (tnn != tn || snn != sn)
            return IsDefEq(tnn, snn);

#if DIESIS_V3
        return CompareStuck(tn, sn);
    }

    // Read only completed positive obligations. Missing evidence
    // leaves the ordinary comparison order and budgets intact.
#if DIESIS_V5
    private bool KnownCongruent(in ValNode left, in ValNode right)
        => _store.FirstDiffCongruent(in left, in right) < 0;
#else
    private bool KnownCongruent(in ValNode left, in ValNode right)
    {
        uint[] args = _store.SpinePool;
        for (uint i = 0; i < left.C; i++)
        {
            uint a = args[left.B + i], b = args[right.B + i];
            if (a != b && !_store.HasDefEqPos(a, b)) return false;
        }
        return true;
    }
#endif

#if !DIESIS_V5
    private bool CompareFamily(uint t, uint s)
    {
        if (!_absentRead)
        {
            _store.Memos[t].WhnfCorePlus1 = t + 1;
            _store.Memos[s].WhnfCorePlus1 = s + 1;
        }
        return CompareStuck(t, s);
    }
#endif

#if DIESIS_V5
    // The head is rigid and not a proof. Until the first recursive comparison
    // the visibility, type-shape and proof-mask checks cannot change the
    // conversion table, so consume the first outstanding probe directly.
    private bool CompareRigidSpines(uint t, uint s, ConstantInfo? family, int start, in ValueStore.SpineMiss miss)
    {
        ref ValNode left = ref _store.Nodes[t];
        ref ValNode right = ref _store.Nodes[s];
        if (!_absentRead)
        {
            left.Memo.WhnfCorePlus1 = t + 1;
            right.Memo.WhnfCorePlus1 = s + 1;
        }
        ulong mask = family is not null && _proofArgumentsMasked ? VisibleProofMask(family) : 0;
        if (start < 64 && ((mask >> start) & 1) != 0)
            ProofArgumentsNotCompared++;
        else if (!IsDefEqMiss(miss.Left, miss.Right, miss.Pair, miss.Slot, miss.Prior))
            return CompareAfterApp(t, s);

        // Recursion can replace any slot. Probe the remaining pairs afresh.
        int count = (int)left.C;
        uint[] args = _store.SpinePool;
        for (int pos = start + 1; pos < count; pos++)
        {
            uint x = args[left.B + (uint)pos], y = args[right.B + (uint)pos];
            if (x == y) continue;
            if (pos < 64 && ((mask >> pos) & 1) != 0)
                ProofArgumentsNotCompared++;
            else if (!IsDefEq(x, y)) return CompareAfterApp(t, s);
        }
        return true;
    }

    // Speculation runs backwards. Later recursive checks can replace the
    // first unresolved entry before we reach it, so probe it again here.
    private bool CompareDefinitionSpines(uint t, uint s, ConstantInfo info, int start)
    {
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode left = ref Unsafe.Add(ref nodesBase, (nuint)t);
        ref readonly ValNode right = ref Unsafe.Add(ref nodesBase, (nuint)s);
        uint leftStart = left.B;
        uint rightStart = right.B;
        uint[] args = _store.SpinePool;
        ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(args);
        int count = (int)left.C;
        ulong mask = _proofArgumentsMasked ? VisibleProofMask(info) : 0;
        for (int pos = count - 1; pos >= start; pos--)
        {
            uint x = Unsafe.Add(ref poolBase, (nint)(leftStart + (uint)pos));
            uint y = Unsafe.Add(ref poolBase, (nint)(rightStart + (uint)pos));
            if (x == y) continue;
            if (pos < 64 && ((mask >> pos) & 1) != 0)
                ProofArgumentsNotCompared++;
            else if (!IsDefEq(x, y)) return false;
        }
        return true;
    }
#else
    private bool IsRigidFamily(uint head, uint arity)
    {
        ref readonly ValNode node = ref _store.Nodes[head];
        if (node.Kind != ValKind.NeuConst) return false;
        NameId name = new((int)node.A);
        return FindConstant(name) is { Kind: ConstantKind.Inductive } info
            && info.LevelParams.Length == _store.LevelListLen[node.B]
            && ConstStaticallyNotProof(name, (int)arity);
    }
#endif

    private bool CompareStuck(uint tn, uint sn)
    {
#endif
#if DIESIS_V5
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode ntn = ref Unsafe.Add(ref nodesBase, (nuint)tn);
        ref readonly ValNode nsn = ref Unsafe.Add(ref nodesBase, (nuint)sn);
        if (ntn.Kind == ValKind.NeuApp && nsn.Kind == ValKind.NeuApp && ntn.C == nsn.C
            && IsDefEqApp(tn, sn))
            return true;
        return CompareAfterApp(tn, sn);
    }

    // Whether the rules after a failed argument comparison are sure to fail too.
    // Two full applications of one constructor with fields: eta would compare
    // the same parameters and fields again, and a unit-like type would have made
    // every field equal. Two inductive types: neither is a constructor, a
    // function or an inhabitant of a unit-like type. This only ever says no.
    private bool NoRuleAfterArguments(uint t, uint s)
    {
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode nt = ref Unsafe.Add(ref nodesBase, (nuint)t);
        ref readonly ValNode ns = ref Unsafe.Add(ref nodesBase, (nuint)s);
        ref readonly ValNode ht = ref Unsafe.Add(ref nodesBase, (nuint)nt.A);
        ref readonly ValNode hs = ref Unsafe.Add(ref nodesBase, (nuint)ns.A);
        if (ht.Kind != ValKind.NeuConst || hs.Kind != ValKind.NeuConst) return false;
        ConstantInfo? a = FindConstant(new NameId((int)ht.A));
        if (a is null) return false;
        if (nt.A == ns.A && nt.C == ns.C && a.Kind == ConstantKind.Constructor)
            return FindVisibleConstructor(a.Name) is { } meta && meta.NumFields != 0 && nt.C == meta.NumParams + meta.NumFields;
        return a.Kind == ConstantKind.Inductive
            && FindConstant(new NameId((int)hs.A)) is { Kind: ConstantKind.Inductive };
    }

    private bool CompareAfterApp(uint tn, uint sn)
    {
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ValKind kt = Unsafe.Add(ref nodesBase, (nuint)tn).Kind;
        ValKind ks = Unsafe.Add(ref nodesBase, (nuint)sn).Kind;
        if (kt == ValKind.NeuApp && ks == ValKind.NeuApp && NoRuleAfterArguments(tn, sn)) return false;
        if ((kt == ValKind.Lam || ks == ValKind.Lam)
            && (TryEtaExpansion(tn, sn) || TryEtaExpansion(sn, tn)))
            return true;

        if (LeanProfile.Renovated && (TryPartialRecursor(tn, sn) || TryPartialRecursor(sn, tn))) return true;
        if (TryEtaStruct(tn, sn) || TryEtaStruct(sn, tn)) return true;

        if (_str is not null && (kt == ValKind.LitRef || ks == ValKind.LitRef))
        {
            Verdict text = TryStringLitExpansion(tn, sn);
            if (text == Verdict.Unknown) text = TryStringLitExpansion(sn, tn);
            if (text != Verdict.Unknown) return text == Verdict.Equal;
        }

        return IsDefEqUnitLike(tn, sn);
    }
#else
        if (IsDefEqApp(tn, sn)) return true;

        if (TryEtaExpansion(tn, sn) || TryEtaExpansion(sn, tn)) return true;

        if (LeanProfile.Renovated && (TryPartialRecursor(tn, sn) || TryPartialRecursor(sn, tn))) return true;
        if (TryEtaStruct(tn, sn) || TryEtaStruct(sn, tn)) return true;

        Verdict text = TryStringLitExpansion(tn, sn);
        if (text == Verdict.Unknown) text = TryStringLitExpansion(sn, tn);
        if (text != Verdict.Unknown) return text == Verdict.Equal;

        return IsDefEqUnitLike(tn, sn);
    }
#endif

    // ---- quick syntactic cases -------------------------------------------

    private Verdict QuickIsDefEq(uint t, uint s)
    {
        if (t == s) return Verdict.Equal;

        ref readonly ValNode nt = ref _store.Nodes[t];
        ref readonly ValNode ns = ref _store.Nodes[s];
        ValKind kt = nt.Kind;
        ValKind ks = ns.Kind;

        if (kt == ValKind.Lam && ks == ValKind.Lam)
#if DIESIS_V5
            return Decided((nt.A != ns.A && nt.C == ns.C && SameClosedTerm(t, s, bound: 0)) || IsDefEqLam(t, s));
#else
            return Decided(IsDefEqLam(t, s));
#endif

        if (IsForallKind(kt) && IsForallKind(ks))
            return Decided(IsDefEqForall(t, s));

        if (kt == ValKind.Sort && ks == ValKind.Sort)
            return Decided(_lv.Equiv(new LevelId((int)nt.A), new LevelId((int)ns.A), _levelStep));

        if ((kt is ValKind.LitNatSmall or ValKind.LitRef) && (ks is ValKind.LitNatSmall or ValKind.LitRef))
            return Verdict.Different; // Interned distinct literals are never equal.

        return Verdict.Unknown;
    }

#if DIESIS_V5
    // Pairs of subterms a walk has still to compare, and pairs it has met. A
    // walk needs every pair it meets to match, so meeting one again adds
    // nothing. Nothing here outlives a walk, and no walk evaluates.
    private const int PendingPairs = 64;
    private readonly (uint T, uint S, uint Bound)[] _pendingPairs = new (uint, uint, uint)[PendingPairs];
    private readonly (ulong Pair, ulong Place)[] _metPairs = new (ulong, ulong)[64];
    private uint _walk;
    private readonly uint[] _tCaptures = new uint[32];
    private readonly uint[] _sCaptures = new uint[32];

    // Whether two closures are one term once each captured variable is read as
    // the value it holds, as `fun x => x ∈ #3` and `fun x => x ∈ #1` are when
    // #3 and #1 hold one value. Such closures get different ids because their
    // syntax numbers the captures differently. Finding it here saves opening
    // and evaluating both. A false answer only means they are compared in full.
    // Both values are functions, or both are function types whose domains are
    // already equal. A function's term is the whole lambda. A function type
    // keeps only its body, in which one variable is bound. The callers have
    // checked that both read their universe parameters the same way.
    private bool SameClosedTerm(uint t, uint s, uint bound)
    {
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode nt = ref Unsafe.Add(ref nodesBase, (nuint)t);
        ref readonly ValNode ns = ref Unsafe.Add(ref nodesBase, (nuint)s);
        uint tTerm = nt.A, sTerm = ns.A;
        // Loaded terms lie in one array and refer only to terms before them.
        Node[] loaded = _a.LoadedNodes;
        if (Math.Max(tTerm, sTerm) >= (uint)loaded.Length) return false;
        ref Node terms = ref MemoryMarshal.GetArrayDataReference(loaded);
        ref readonly Node tNode = ref Unsafe.Add(ref terms, (nuint)tTerm);
        ref readonly Node sNode = ref Unsafe.Add(ref terms, (nuint)sTerm);
        uint tUsed = _a.SupportAt(tTerm, tNode.Flags), sUsed = _a.SupportAt(sTerm, sNode.Flags);
        // The mask is not exact for a term that may use variable 31 or beyond.
        if (((tUsed | sUsed) & ExprArena.SupportWideBit) != 0) return false;
        tUsed >>= (int)bound;
        sUsed >>= (int)bound;
        // With no capture, two ids are two terms.
        if (tUsed == 0 || BitOperations.PopCount(tUsed) != BitOperations.PopCount(sUsed)) return false;

        ref uint tVals = ref Captures(nt.B, tUsed, _tCaptures, out ulong tHeld);
        ref uint sVals = ref Captures(ns.B, sUsed, _sCaptures, out ulong sHeld);
        return tHeld == sHeld && SameTerm(ref terms, ref tVals, ref sVals, tTerm, sTerm, bound);
    }

    // The captured values by variable, and a mask that two equal sets of them
    // share. Trimmed frames are read in place. Other shapes of environment are
    // copied out at the variables in use: the others need not be bound.
    private ref uint Captures(uint env, uint used, uint[] buffer, out ulong held)
    {
        ref readonly EnvNode node = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Envs), (nuint)env);
        ulong mask = 0;
        if ((node.Meta & (EnvNode.FrameBit | EnvNode.SparseBit)) == EnvNode.FrameBit
            && node.B > (uint)BitOperations.Log2(used))
        {
            ref uint frame = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.EnvPool), (nuint)node.A);
            for (; used != 0; used &= used - 1)
                mask |= 1UL << (int)Unsafe.Add(ref frame, (nuint)(uint)BitOperations.TrailingZeroCount(used));
            held = mask;
            return ref frame;
        }
        ref uint vals = ref MemoryMarshal.GetArrayDataReference(buffer);
        for (; used != 0; used &= used - 1)
        {
            uint i = (uint)BitOperations.TrailingZeroCount(used), value = _store.EnvLookup(env, i);
            Unsafe.Add(ref vals, (nuint)i) = value;
            mask |= 1UL << (int)value;
        }
        held = mask;
        return ref vals;
    }

    private bool SameTerm(ref Node terms, ref uint tVals, ref uint sVals, uint t, uint s, uint bound)
    {
        ref (uint T, uint S, uint Bound) pending = ref MemoryMarshal.GetArrayDataReference(_pendingPairs);
        ref (ulong Pair, ulong Place) met = ref MemoryMarshal.GetArrayDataReference(_metPairs);
        if (++_walk == 0)
        {
            Array.Clear(_metPairs);
            _walk = 1;
        }
        ulong walk = (ulong)_walk << 32;
        int count = 0, budget = 256;
        while (true)
        {
            ref readonly Node nt = ref Unsafe.Add(ref terms, (nuint)t);
            ref readonly Node ns = ref Unsafe.Add(ref terms, (nuint)s);
            if (nt.LooseBVars <= bound)
            {
                // No capture inside, so only one id can be the same term.
                if (t != s) return false;
                goto pop;
            }
            if (nt.Tag != ns.Tag) return false;
            if (nt.Tag == ExprKind.App)
            {
                uint x = nt.B, y = ns.B;
                t = nt.A;
                s = ns.A;
                ref readonly Node nx = ref Unsafe.Add(ref terms, (nuint)x);
                if (nx.LooseBVars <= bound)
                {
                    if (x != y) return false;
                    if (t == s && Unsafe.Add(ref terms, (nuint)t).LooseBVars <= bound) goto pop;
                    continue;
                }
                if (x == y && (nx.Flags & ExprTraits.InlineSupportOverflow) == 0)
                {
                    // One subterm on both sides: its captures decide.
                    for (uint used = (uint)nx.Flags >> 4 >> (int)bound; used != 0; used &= used - 1)
                    {
                        nuint i = (nuint)(uint)BitOperations.TrailingZeroCount(used);
                        if (Unsafe.Add(ref tVals, i) != Unsafe.Add(ref sVals, i)) return false;
                    }
                    continue;
                }
                ref readonly Node ny = ref Unsafe.Add(ref terms, (nuint)y);
                if (nx.Tag != ny.Tag) return false;
                if (nx.Tag == ExprKind.BVar)
                {
                    if (ny.A < bound || Unsafe.Add(ref tVals, (nuint)(nx.A - bound)) != Unsafe.Add(ref sVals, (nuint)(ny.A - bound))) return false;
                    continue;
                }
                ulong pair = ((ulong)x << 32) | y, place = walk | bound;
                ref (ulong Pair, ulong Place) seen = ref Unsafe.Add(ref met, (nuint)((x ^ (y << 1)) & 63));
                if (seen.Pair == pair && seen.Place == place) continue;
                seen.Pair = pair;
                seen.Place = place;
                if (count == PendingPairs || --budget < 0) return false;
                ref (uint T, uint S, uint Bound) later = ref Unsafe.Add(ref pending, count++);
                later.T = x;
                later.S = y;
                later.Bound = bound;
                continue;
            }
            switch (nt.Tag)
            {
                case ExprKind.BVar:
                    if (ns.A < bound || Unsafe.Add(ref tVals, (nuint)(nt.A - bound)) != Unsafe.Add(ref sVals, (nuint)(ns.A - bound))) return false;
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                {
                    // The domain waits, outside the new variable's scope.
                    if (count == PendingPairs || --budget < 0) return false;
                    ref (uint T, uint S, uint Bound) later = ref Unsafe.Add(ref pending, count++);
                    later.T = nt.A;
                    later.S = ns.A;
                    later.Bound = bound++;
                    t = nt.B;
                    s = ns.B;
                    continue;
                }
                case ExprKind.Proj:
                    if (nt.A != ns.A || nt.B != ns.B) return false;
                    t = nt.C;
                    s = ns.C;
                    continue;
                default:
                    // A let is rare enough to compare in full.
                    return false;
            }
        pop:
            if (count == 0) return true;
            ref (uint T, uint S, uint Bound) top = ref Unsafe.Add(ref pending, --count);
            t = top.T;
            s = top.S;
            bound = top.Bound;
        }
    }

#endif
    private bool IsDefEqLam(uint t, uint s)
    {
        uint savedDepth = _depth;
        try
        {
            while (true)
            {
                if (t == s) return true;
                ref readonly ValNode nt = ref _store.Nodes[t];
                ref readonly ValNode ns = ref _store.Nodes[s];
                ExprId tExpr = new ExprId(nt.A);
                uint tEnv = nt.B;
                uint tSub = nt.C;
                ExprId sExpr = new ExprId(ns.A);
                uint sEnv = ns.B;
                uint sSub = ns.C;

                bool first = true;
                while (true)
                {
                    ref readonly Node tn = ref _a[tExpr];
#if DIESIS_V5
                    if (tExpr == sExpr
                        && (tSub == sSub || (tn.Flags & ExprTraits.HasLevelParam) == 0)
                        && (tEnv == sEnv || EnvsAgreeOnExprSupport(tExpr, tEnv, sEnv)))
                        return true;
#else
                    if (tExpr == sExpr && tSub == sSub && EnvsAgreeOnExprSupport(tExpr, tEnv, sEnv))
                        return true;
#endif

                    ref readonly Node sn = ref _a[sExpr];
                    if (tn.Tag != ExprKind.Lam || sn.Tag != ExprKind.Lam)
                    {
                        break;
                    }

                    ExprId tDom = new ExprId(tn.A);
                    ExprId sDom = new ExprId(sn.A);
                    ExprId tBody = new ExprId(tn.B);
                    ExprId sBody = new ExprId(sn.B);
                    bool tUses = _a.UsesBVar0(tBody);
                    bool sUses = _a.UsesBVar0(sBody);

                    uint dt;
                    if (first)
                    {
#if DIESIS_V5
                        if (tDom == sDom
                            && (tSub == sSub || (_a[tDom].Flags & ExprTraits.HasLevelParam) == 0)
                            && (tEnv == sEnv || EnvsAgreeOnExprSupport(tDom, tEnv, sEnv)))
                        {
                            dt = (tUses || sUses) ? ForceLamDomain(t) : 0u;
                        }
                        else
                        {
                            dt = ForceLamDomain(t);
                            uint ds = ForceLamDomain(s);
                            if (dt != ds && !IsDefEq(dt, ds)) return false;
                        }
#else
                        dt = ForceLamDomain(t);
                        uint ds = ForceLamDomain(s);
                        if (dt != ds && !IsDefEq(dt, ds)) return false;
#endif
                        first = false;
                    }
                    else
                    {
#if DIESIS_V5
                        if (tDom == sDom
                            && (tSub == sSub || (_a[tDom].Flags & ExprTraits.HasLevelParam) == 0)
                            && (tEnv == sEnv || EnvsAgreeOnExprSupport(tDom, tEnv, sEnv)))
#else
                        if (tDom == sDom && tSub == sSub && EnvsAgreeOnExprSupport(tDom, tEnv, sEnv))
#endif
                        {
                            dt = (tUses || sUses) ? Eval(tDom, tEnv, tSub) : 0u;
                        }
                        else
                        {
                            dt = Eval(tDom, tEnv, tSub);
                            uint ds = Eval(sDom, sEnv, sSub);
                            if (dt != ds && !IsDefEq(dt, ds)) return false;
                        }
                    }

                    if (!tUses && !sUses)
                    {
                        tEnv = _store.EnvPush(tEnv, ValueStore.DummyVal);
                        sEnv = _store.EnvPush(sEnv, ValueStore.DummyVal);
                    }
                    else
                    {
                        uint loc = OpenLocal(dt);
                        tEnv = _store.EnvPush(tEnv, tUses ? loc : ValueStore.DummyVal);
                        sEnv = _store.EnvPush(sEnv, sUses ? loc : ValueStore.DummyVal);
                    }

                    tExpr = tBody;
                    sExpr = sBody;
                }

                t = Eval(tExpr, tEnv, tSub);
                s = Eval(sExpr, sEnv, sSub);
                if (t == s) return true;
                if (_store.Nodes[t].Kind != ValKind.Lam || _store.Nodes[s].Kind != ValKind.Lam)
                    return IsDefEq(t, s);
            }
        }
        finally
        {
            _depth = savedDepth;
        }
    }

#if DIESIS_V5
    // A value, the syntax of a Pi type, or a lambda whose type we need.
    // Only walk the body spine. Domain comparisons use ordinary conversion
    // so that shared subtrees still benefit from its memo.
    private enum PiMode : byte { Value, Evaluate, Infer }
    private struct PiCursor
    {
        public uint Val;
        public ExprId Expr;
        public uint Env;
        public uint Sub;
        public PiMode Mode;
    }

    private bool PiReady(ref PiCursor c)
    {
        if (c.Mode == PiMode.Evaluate)
        {
            if (_a[c.Expr].Tag == ExprKind.ForallE) return true;
            c.Val = Eval(c.Expr, c.Env, c.Sub);
            c.Mode = PiMode.Value;
        }
        else if (c.Mode == PiMode.Infer)
        {
            if (_a[c.Expr].Tag == ExprKind.Lam) return true;
            c.Val = Infer(c.Expr, c.Env, c.Sub, checkMode: false);
            c.Mode = PiMode.Value;
        }

        return IsForallKind(_store.Nodes[c.Val].Kind);
    }

    private uint PiMaterialize(ref PiCursor c)
    {
        if (c.Mode == PiMode.Evaluate) c.Val = Eval(c.Expr, c.Env, c.Sub);
        else if (c.Mode == PiMode.Infer) c.Val = Infer(c.Expr, c.Env, c.Sub, checkMode: false);
        c.Mode = PiMode.Value;
        return c.Val;
    }

    private bool PiUses(in PiCursor c)
    {
        if (c.Mode == PiMode.Value) return ForallUsesArg(c.Val);
        return _a.UsesBVar0(new ExprId(_a[c.Expr].B));
    }

    private void PiNext(ref PiCursor c, uint bound)
    {
        if (c.Mode == PiMode.Value)
        {
            ref readonly ValNode n = ref _store.Nodes[c.Val];
            if (n.Kind == ValKind.ForallConst)
            {
                c.Val = n.B;
                return;
            }

            c.Expr = new ExprId(n.A);
            c.Env = _store.EnvPush(n.B, bound);
            c.Sub = n.C;
            c.Mode = n.Kind == ValKind.Forall ? PiMode.Evaluate : PiMode.Infer;
            return;
        }

        c.Expr = new ExprId(_a[c.Expr].B);
        c.Env = _store.EnvPush(c.Env, bound);
    }

    private bool IsDefEqForall(uint t, uint s)
    {
        uint savedDepth = _depth;
        try
        {
            PiCursor a = default;
            PiCursor b = default;
            a.Val = t;
            b.Val = s;
            while (true)
            {
                if (a.Mode == PiMode.Value && b.Mode == PiMode.Value)
                {
                    if (a.Val == b.Val) return true;
                }
                else if (a.Mode == b.Mode && a.Expr == b.Expr
                    && (a.Sub == b.Sub || (_a[a.Expr].Flags & ExprTraits.HasLevelParam) == 0)
                    && EnvsAgreeOnExprSupport(a.Expr, a.Env, b.Env))
                {
                    return true;
                }

                CountTraverse();
                bool ra = PiReady(ref a);
                bool rb = PiReady(ref b);
                if (!ra || !rb)
                {
                    uint va = PiMaterialize(ref a);
                    uint vb = PiMaterialize(ref b);
                    return va == vb || IsDefEq(va, vb);
                }

                bool aUses = PiUses(in a);
                bool bUses = PiUses(in b);
                uint dt;
                if (a.Mode != PiMode.Value && b.Mode != PiMode.Value)
                {
                    ref readonly Node an = ref _a[a.Expr];
                    ref readonly Node bn = ref _a[b.Expr];
                    ExprId aDom = new ExprId(an.A);
                    ExprId bDom = new ExprId(bn.A);
                    if (a.Mode == b.Mode && aDom == bDom && an.B == bn.B
                        && (a.Sub == b.Sub || (an.Flags & ExprTraits.HasLevelParam) == 0)
                        && EnvsAgreeOnExprSupport(a.Expr, a.Env, b.Env))
                        return true;
                    if (aDom == bDom
                        && (a.Sub == b.Sub || (_a[aDom].Flags & ExprTraits.HasLevelParam) == 0)
                        && EnvsAgreeOnExprSupport(aDom, a.Env, b.Env))
                    {
                        dt = (aUses || bUses) ? Eval(aDom, a.Env, a.Sub) : 0u;
                    }
                    else
                    {
                        dt = Eval(aDom, a.Env, a.Sub);
                        uint ds = Eval(bDom, b.Env, b.Sub);
                        if (dt != ds && !IsDefEq(dt, ds)) return false;
                    }
                }
                else
                {
                    dt = a.Mode == PiMode.Value ? ForallDomain(a.Val) : Eval(new ExprId(_a[a.Expr].A), a.Env, a.Sub);
                    uint ds = b.Mode == PiMode.Value ? ForallDomain(b.Val) : Eval(new ExprId(_a[b.Expr].A), b.Env, b.Sub);
                    if (dt != ds && !IsDefEq(dt, ds)) return false;
                    if (a.Mode == b.Mode && _store.Nodes[a.Val].Kind == ValKind.Forall
                        && _store.Nodes[b.Val].Kind == ValKind.Forall
                        && _store.Nodes[a.Val].A != _store.Nodes[b.Val].A
                        && _store.Nodes[a.Val].C == _store.Nodes[b.Val].C
                        && SameClosedTerm(a.Val, b.Val, bound: 1))
                        return true;
                }

                if (!aUses && !bUses)
                {
                    PiNext(ref a, ValueStore.DummyVal);
                    PiNext(ref b, ValueStore.DummyVal);
                }
                else
                {
                    uint loc = OpenLocal(dt);
                    PiNext(ref a, aUses ? loc : ValueStore.DummyVal);
                    PiNext(ref b, bUses ? loc : ValueStore.DummyVal);
                }
            }
        }
        finally
        {
            _depth = savedDepth;
        }
    }
#else
    private bool IsDefEqForall(uint t, uint s)
    {
        uint savedDepth = _depth;
        try
        {
            while (true)
            {
                if (t == s) return true;
                uint dt = ForallDomain(t);
                uint ds = ForallDomain(s);
                if (dt != ds && !IsDefEq(dt, ds)) return false;

                if (!ForallUsesArg(t) && !ForallUsesArg(s))
                {
                    t = InstForall(t, ValueStore.DummyVal);
                    s = InstForall(s, ValueStore.DummyVal);
                }
                else
                {
                    uint loc = OpenLocal(dt);
                    t = InstForall(t, loc);
                    s = InstForall(s, loc);
                }

                if (!IsForallKind(_store.Nodes[t].Kind) || !IsForallKind(_store.Nodes[s].Kind))
                    return t == s || IsDefEq(t, s);
            }
        }
        finally
        {
            _depth = savedDepth;
        }
    }
#endif

    // ---- early same-definition argument comparison -----------------------

    private bool SameDefinitionApplied(uint t, uint s)
    {
        ref readonly ValNode nt = ref _store.Nodes[t];
        ref readonly ValNode ns = ref _store.Nodes[s];
        if (nt.Kind == ValKind.NeuProj && ns.Kind == ValKind.NeuProj)
            return nt.A == ns.A && nt.B == ns.B;
        if (nt.Kind != ValKind.NeuApp || ns.Kind != ValKind.NeuApp || nt.C != ns.C)
            return false;

        if (nt.A == ns.A)
        {
            ref readonly ValNode hn = ref _store.Nodes[nt.A];
            if (hn.Kind == ValKind.NeuProj) return true;
            if (hn.Kind != ValKind.NeuConst) return false;
            ConstantInfo? info = FindConstant(new NameId((int)hn.A));
            if (info is null) return false;
            if (info.IsDeltaCandidate)
                return _store.LevelListLen[hn.B] == info.LevelParams.Length;
            if (info.Kind == ConstantKind.Recursor)
            {
                RecursorMeta? rec = FindVisibleRecursor(info.Name);
                if (rec is null) return false;
                ulong pmask = ProofArgumentMaskOf(info.Name);
                if ((uint)rec.MajorPosition < 64 && ((pmask >> rec.MajorPosition) & 1UL) != 0)
                    return false;
                return true;
            }
            return false;
        }

        ref readonly ValNode ht = ref _store.Nodes[nt.A];
        ref readonly ValNode hs = ref _store.Nodes[ns.A];
        return ht.Kind == ValKind.NeuProj && hs.Kind == ValKind.NeuProj
            && ht.A == hs.A && ht.B == hs.B;
    }

#if DIESIS_V5
    /// <summary>
    /// Whether two arguments at one position are applications of different inductive types,
    /// such as the two carriers of <c>toAddMonoid (A := Submodule R M) S</c> and
    /// <c>toAddMonoid (A := AddSubgroup M) S'</c>. Neither side can reduce, neither is a proof
    /// and neither has a structure or function type with an eta rule that could join them, so
    /// comparing the pair always fails. Finding it first avoids comparing the arguments after
    /// it, which is often costly because they have different types.
    /// </summary>
    private bool FamiliesClash(uint t, uint s, int start)
    {
        // Nothing here allocates a value, so both references stay current. The two
        // applications have the same arity and every index below stays within it.
        ref ValNode nodes = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref uint pool = ref MemoryMarshal.GetArrayDataReference(_store.SpinePool);
        ref readonly ValNode left = ref Unsafe.Add(ref nodes, (nuint)t);
        ref uint x = ref Unsafe.Add(ref pool, (nuint)left.B);
        ref uint y = ref Unsafe.Add(ref pool, (nuint)Unsafe.Add(ref nodes, (nuint)s).B);
        // The last pair has nothing after it to save.
        uint last = left.C - 1;
        for (uint i = (uint)start; i < last; i++)
        {
            uint a = Unsafe.Add(ref x, (nuint)i), b = Unsafe.Add(ref y, (nuint)i);
            if (a == b) continue;
            ref readonly ValNode na = ref Unsafe.Add(ref nodes, (nuint)a);
            ref readonly ValNode nb = ref Unsafe.Add(ref nodes, (nuint)b);
            if (na.Kind != ValKind.NeuApp || nb.Kind != ValKind.NeuApp || na.A == nb.A) continue;
            ref readonly ValNode ha = ref Unsafe.Add(ref nodes, (nuint)na.A);
            ref readonly ValNode hb = ref Unsafe.Add(ref nodes, (nuint)nb.A);
            // One inductive type at two universe lists is left to the ordinary comparison.
            if (ha.Kind == ValKind.NeuConst && hb.Kind == ValKind.NeuConst && ha.A != hb.A
                && FindConstant(new NameId((int)ha.A)) is { Kind: ConstantKind.Inductive }
                && FindConstant(new NameId((int)hb.A)) is { Kind: ConstantKind.Inductive })
                return true;
        }

        return false;
    }
#endif

#if DIESIS_V5
    private bool ArgumentsEqualWithinSteps(uint t, uint s, ConstantInfo? definition, int start = 0)
#else
    private bool ArgumentsEqualWithinSteps(uint t, uint s)
#endif
    {
        if (_store.HasArgFail(t, s)) return false;

#if DIESIS_V5
        if (definition is not null && (uint)start + 1 < _store.Nodes[t].C && FamiliesClash(t, s, start))
        {
            // Record it as any other failure, so unfolding does not try the arguments again.
            SameHeadArgumentChecks++;
            _store.PutArgFail(t, s);
            return false;
        }

        if (_earlyDeadline == long.MaxValue)
            return TryEarlyArguments(t, s, definition, start);
        SameHeadArgumentChecks++;
        if (definition is null ? IsDefEqArgs(t, s)
            : CompareDefinitionSpines(t, s, definition, start))
        {
            SameHeadArgumentsEqual++;
            return true;
        }
        _store.PutArgFail(t, s);
        return false;
    }

    // Nested argument comparisons already share an active deadline.
    // Only the outermost attempt needs the exception-handling frame.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryEarlyArguments(uint t, uint s, ConstantInfo? definition, int start)
    {
#else
        if (_earlyDeadline != long.MaxValue)
        {
            SameHeadArgumentChecks++;
            if (IsDefEqArgs(t, s))
            {
                SameHeadArgumentsEqual++;
                return true;
            }
            _store.PutArgFail(t, s);
            return false;
        }

#endif
        long left = _owner.EarlyArgumentSteps - _earlyStepsSpent;
        if (left <= 0) return false;

        SameHeadArgumentChecks++;
        long startFuel = _fuelBurned;
        _earlyDeadline = startFuel > long.MaxValue - left ? long.MaxValue - 1 : startFuel + left;

        bool equal;
        bool finished = true;
        bool savedAbsent = _absentRead;
        try
        {
#if DIESIS_V5
            equal = definition is null ? IsDefEqArgs(t, s)
                : CompareDefinitionSpines(t, s, definition, start);
#else
            equal = IsDefEqArgs(t, s);
#endif
        }
        catch (EarlyAbandoned)
        {
            if (savedAbsent) _absentRead = true;
            SameHeadArgumentsAbandoned++;
            equal = false;
            finished = false;
        }
        finally
        {
            _earlyDeadline = long.MaxValue;
        }

        if (equal)
        {
            SameHeadArgumentsEqual++;
            return true;
        }

        _earlyStepsSpent += _fuelBurned - startFuel;
        if (finished) _store.PutArgFail(t, s);
        return false;
    }

    private bool IsDefEqArgs(uint t, uint s)
    {
        ref readonly ValNode nt = ref _store.Nodes[t];
        ref readonly ValNode ns = ref _store.Nodes[s];
        if (nt.Kind == ValKind.NeuProj && ns.Kind == ValKind.NeuProj)
            return nt.C == ns.C || IsDefEq(nt.C, ns.C);

        int len = (int)nt.C;
        if (len != (int)ns.C) return false;

        int tStart = (int)nt.B;
        int sStart = (int)ns.B;
        uint headT = nt.A;
        uint headS = ns.A;
        if (headT != headS)
        {
            ref readonly ValNode ht = ref _store.Nodes[headT];
            ref readonly ValNode hs = ref _store.Nodes[headS];
            if (ht.Kind == ValKind.NeuProj && hs.Kind == ValKind.NeuProj)
            {
                if (ht.A != hs.A || ht.B != hs.B) return false;
                if (ht.C != hs.C && !IsDefEq(ht.C, hs.C)) return false;
            }
        }

        ulong mask = 0;
        if (_proofArgumentsMasked)
        {
            ref readonly ValNode ht = ref _store.Nodes[headT];
            ref readonly ValNode hs = ref _store.Nodes[headS];
            if (ht.Kind == ValKind.NeuConst && hs.Kind == ValKind.NeuConst && ht.A == hs.A)
                mask = ProofArgumentMaskOf(new NameId((int)ht.A));
        }

        // Compare from last argument to first, matching Diesis/Lean order.
        for (int i = len - 1; i >= 0; i--)
        {
            uint ta = _store.SpinePool[tStart + i];
            uint sa = _store.SpinePool[sStart + i];
            if (ta == sa) continue;
            if ((uint)i < 64 && ((mask >> i) & 1UL) != 0)
                ProofArgumentsNotCompared++;
            else if (!IsDefEq(ta, sa))
                return false;
        }
        return true;
    }

    // ---- proof irrelevance -----------------------------------------------

    private Verdict IsDefEqProofIrrelevant(uint t, uint s)
    {
#if DIESIS_V5
        if (StaticallyNotProof(t, out _) || StaticallyNotProof(s, out _)) return Verdict.Unknown;
        return CompareProofTypes(t, s);
    }

    private Verdict CompareProofTypes(uint t, uint s)
    {
#else
        if (StaticallyNotProof(t) || StaticallyNotProof(s))
            return Verdict.Unknown;
#endif
#if DIESIS_V5
        uint tc = _store.Nodes[t].Memo.TypePlus1;
        if (tc != 0 && TypeValIsStaticallyNotProp(tc - 1)) return Verdict.Unknown;
        uint sc = _store.Nodes[s].Memo.TypePlus1;
        if (sc != 0 && TypeValIsStaticallyNotProp(sc - 1)) return Verdict.Unknown;
#endif

        ProofIrrelevanceChecks++;

        uint tType;
#if DIESIS_V5
        if (tc != 0)
            tType = tc - 1; // Already checked above.
        else
        {
            try { tType = TypeOf(t); }
            catch (TypeCheckException) { return Verdict.Unknown; }
            if (TypeValIsStaticallyNotProp(tType)) return Verdict.Unknown;
        }
#else
        try { tType = TypeOf(t); }
        catch (TypeCheckException) { return Verdict.Unknown; }
#endif
        if (!IsPropVal(tType)) return Verdict.Unknown;

        uint sType;
#if DIESIS_V5
        if (sc != 0)
            sType = sc - 1;
        else
#endif
        try { sType = TypeOf(s); }
        catch (TypeCheckException) { return Verdict.Unknown; }

        return Decided(IsDefEq(tType, sType));
    }

    // ---- lazy delta reduction --------------------------------------------

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool MayBeNatOffset(in ValNode n)
        => n.Kind is ValKind.LitNatSmall or ValKind.LitRef or ValKind.NeuConst
            || (n.Kind == ValKind.NeuApp && n.C == 1);

    private Verdict LazyDeltaReduction(ref uint tn, ref uint sn, ConstantInfo? dt, ConstantInfo? ds)
    {
        bool tNatChecked = false;
        bool sNatChecked = false;
        while (true)
        {
            Burn();

            ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
            ref readonly ValNode ntn0 = ref Unsafe.Add(ref nodesBase, (nuint)tn);
            ref readonly ValNode nsn0 = ref Unsafe.Add(ref nodesBase, (nuint)sn);

            if (_nat is not null)
            {
                if (MayBeNatOffset(in ntn0) && MayBeNatOffset(in nsn0))
                {
                    Verdict offset = IsDefEqOffsetNat(tn, sn);
                    if (offset != Verdict.Unknown) return offset;
                }

                if ((!ntn0.IsOpen && !nsn0.IsOpen) || _eagerReduce)
                {
                    if (!tNatChecked)
                    {
                        if (ntn0.Kind == ValKind.NeuApp && (ntn0.C == 1 || ntn0.C == 2)
                            && TryReduceNatOp(tn, out uint tv))
                            return Decided(IsDefEq(tv, sn));
                        tNatChecked = true;
                    }
                    if (!sNatChecked)
                    {
                        if (nsn0.Kind == ValKind.NeuApp && (nsn0.C == 1 || nsn0.C == 2)
                            && TryReduceNatOp(sn, out uint sv))
                            return Decided(IsDefEq(tn, sv));
                        sNatChecked = true;
                    }
                }
            }

            if (dt is null && ds is null)
                return Verdict.Unknown;

            uint prevT = tn;
            uint prevS = sn;
            Verdict step = LazyDeltaReductionStepCore(ref tn, ref sn, dt, ds, offsets: true, out DeltaTargets next);
            if (step != Verdict.Unknown) return step;
            if (tn == sn) return Verdict.Equal;
            if (tn == prevT && sn == prevS) return Verdict.Unknown;

            nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
            ref readonly ValNode ntn = ref Unsafe.Add(ref nodesBase, (nuint)tn);
            ref readonly ValNode nsn = ref Unsafe.Add(ref nodesBase, (nuint)sn);
            // Reuse the same pair of nodes for the quick and memo tests.
            if (((byte)ntn.Kind | (byte)nsn.Kind) <= (byte)ValKind.ForallLam)
            {
                Verdict quick = QuickIsDefEq(tn, sn);
                if (quick != Verdict.Unknown) return quick;
            }
            uint wt = ntn.Memo.WhnfPlus1;
            if (wt != 0 && wt == nsn.Memo.WhnfPlus1) return Verdict.Equal;

            if (ntn.Kind == ValKind.NeuApp && nsn.Kind == ValKind.NeuApp
                && ntn.A == nsn.A && ntn.C == nsn.C)
            {
                int firstDiff = _store.FirstDiffCongruent(in ntn, in nsn, out var miss);
                if (firstDiff < 0) return Verdict.Equal;
                uint delta = ntn.Memo.DeltaOrDomain;
                if (delta >= 2 && delta == nsn.Memo.DeltaOrDomain) return Verdict.Equal;
                // Unfolding often ends at one inductive type or constructor on
                // both sides. Neither can take another step, so go straight to
                // the arguments, as a fresh comparison of the pair would.
                ref readonly ValNode head = ref Unsafe.Add(ref nodesBase, (nuint)ntn.A);
                if (head.Kind == ValKind.NeuConst
                    && FindConstant(new NameId((int)head.A)) is
                        { Kind: ConstantKind.Inductive or ConstantKind.Constructor or ConstantKind.Axiom } rigid
                    && rigid.LevelParams.Length == _store.LevelListLen[head.B]
                    && VisibleNotProof(rigid, (int)ntn.C))
                    return Decided(CompareRigidSpines(tn, sn, rigid, firstDiff, in miss));
            }

            if (tn != prevT)
            {
                dt = next.Refresh ? DeltaTarget(tn) : next.Left;
                tNatChecked = false;
            }
            if (sn != prevS)
            {
                ds = next.Refresh ? DeltaTarget(sn) : next.Right;
                sNatChecked = false;
            }
        }
    }

    private Verdict LazyDeltaReductionStep(ref uint tn, ref uint sn, out bool stuck, bool offsets = false)
    {
        ConstantInfo? dt = DeltaTarget(tn);
        ConstantInfo? ds = DeltaTarget(sn);
        if (dt is null && ds is null)
        {
            stuck = true;
            return Verdict.Unknown;
        }
        stuck = false;
        Verdict result = LazyDeltaReductionStepCore(ref tn, ref sn, dt, ds, offsets, out _);
        return result == Verdict.Unknown ? QuickIsDefEq(tn, sn) : result;
    }

    // Only changed operands consume a new delta target. An unfolding
    // returns its target directly, even when both sides unfold. A
    // projection or full WHNF changes at most one operand and defers
    // the lookup until after the comparison can still finish early.
    private struct DeltaTargets
    {
        public ConstantInfo? Left;
        public ConstantInfo? Right;
        public bool Refresh;
    }

    private Verdict LazyDeltaReductionStepCore(
        ref uint tn, ref uint sn, ConstantInfo? dt, ConstantInfo? ds, bool offsets,
        out DeltaTargets next)
    {
        next = default;
#else
    private Verdict LazyDeltaReduction(ref uint tn, ref uint sn)
    {
        while (true)
        {
            Burn();

            Verdict offset = IsDefEqOffsetNat(tn, sn);
            if (offset != Verdict.Unknown) return offset;

            if (_nat is not null && ((!_store.IsOpen(tn) && !_store.IsOpen(sn)) || _eagerReduce))
            {
                if (TryReduceNatOp(tn, out uint tv)) return Decided(IsDefEq(tv, sn));
                if (TryReduceNatOp(sn, out uint sv)) return Decided(IsDefEq(tn, sv));
            }

            Verdict step = LazyDeltaReductionStep(ref tn, ref sn, out bool stuck);
            if (step != Verdict.Unknown) return step;
            if (stuck) return Verdict.Unknown;
        }
    }

    private Verdict LazyDeltaReductionStep(ref uint tn, ref uint sn, out bool stuck)
    {
        stuck = false;
        ConstantInfo? dt = DeltaTarget(tn);
        ConstantInfo? ds = DeltaTarget(sn);

        if (dt is null && ds is null)
        {
            stuck = true;
            return Verdict.Unknown;
        }
#endif

        if (dt is not null && ds is null)
        {
#if DIESIS_V5
            if (offsets && _nat is not null && dt.Name == _nat.Add && !_nat.Add.IsAnonymous
                && TryNatPredecessorVal(sn, out uint sp) && TryAddOne(tn, out uint term))
                return Decided(IsDefEq(term, sp));
#endif
            if (TryUnfoldProjApp(sn, out uint sNew))
            {
                sn = sNew;
#if DIESIS_V5
                next.Refresh = true;
#endif
            }
            else if (!_store.IsOpen(tn) && IsIrreducibleWhnf(sn))
            {
                tn = Whnf(tn);
#if DIESIS_V5
                next.Refresh = true;
#endif
            }
#if DIESIS_V5
            else tn = UnfoldAndCheapWhnf(tn, dt!, sn, HintOf(dt!) == ReducibilityKind.Abbrev, out next.Left);
#else
            else tn = UnfoldAndCheapWhnf(tn, dt!);
#endif
        }
        else if (dt is null && ds is not null)
        {
#if DIESIS_V5
            if (offsets && _nat is not null && ds.Name == _nat.Add && !_nat.Add.IsAnonymous
                && TryNatPredecessorVal(tn, out uint tp) && TryAddOne(sn, out uint term))
                return Decided(IsDefEq(tp, term));
#endif
            if (TryUnfoldProjApp(tn, out uint tNew))
            {
                tn = tNew;
#if DIESIS_V5
                next.Refresh = true;
#endif
            }
            else if (!_store.IsOpen(sn) && IsIrreducibleWhnf(tn))
            {
                sn = Whnf(sn);
#if DIESIS_V5
                next.Refresh = true;
#endif
            }
#if DIESIS_V5
            else sn = UnfoldAndCheapWhnf(sn, ds!, tn, HintOf(ds!) == ReducibilityKind.Abbrev, out next.Right);
#else
            else sn = UnfoldAndCheapWhnf(sn, ds!);
#endif
        }
        else
        {
            int order = CompareHints(dt!, ds!);
            if (order < 0)
            {
#if DIESIS_V5
                tn = UnfoldAndCheapWhnf(tn, dt!, sn, HintOf(dt!) == ReducibilityKind.Abbrev, out next.Left);
#else
                tn = UnfoldAndCheapWhnf(tn, dt!);
#endif
            }
            else if (order > 0)
            {
#if DIESIS_V5
                sn = UnfoldAndCheapWhnf(sn, ds!, tn, HintOf(ds!) == ReducibilityKind.Abbrev, out next.Right);
#else
                sn = UnfoldAndCheapWhnf(sn, ds!);
#endif
            }
            else
            {
                if (ReferenceEquals(dt, ds) && HintOf(dt!) == ReducibilityKind.Regular
                    && _store.Nodes[tn].Kind == ValKind.NeuApp && _store.Nodes[sn].Kind == ValKind.NeuApp)
                {
                    if (!_store.HasArgFail(tn, sn))
                    {
                        if (ConstHeadLevelsEquiv(tn, sn) && IsDefEqArgs(tn, sn))
                            return Verdict.Equal;
                        _store.PutArgFail(tn, sn);
                    }
                }

#if DIESIS_V5
                // One side often unfolds to the other. Then the other can stay as it is.
                tn = UnfoldAndCheapWhnf(tn, dt!, sn, allowMultiAbbrev: false, out next.Left);
                if (tn == sn) return Verdict.Equal;
                sn = UnfoldAndCheapWhnf(sn, ds!, tn, allowMultiAbbrev: false, out next.Right);
#else
                tn = UnfoldAndCheapWhnf(tn, dt!);
                sn = UnfoldAndCheapWhnf(sn, ds!);
#endif
            }
        }

#if DIESIS_V5
        return Verdict.Unknown;
#else
        return QuickIsDefEq(tn, sn);
#endif
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint UnfoldAndCheapWhnf(uint val, ConstantInfo target, uint other, bool allowMultiAbbrev, out ConstantInfo? nextDelta)
    {
        // DeltaTarget already established visibility, reducibility and
        // universe arity for this exact value. Keep the one-step unfold
        // separate from its weak head result in the memo table.
        uint cached = _store.Nodes[val].Memo.DeltaOrDomain;
        if (cached == 1) { nextDelta = null; return val; }
        uint next = cached != 0 ? cached - 2 : UnfoldDeltaMiss(val, target, allowMultiAbbrev);
        // An unfold can meet the opposite value directly, which ends the comparison.
        if (next == other) { nextDelta = null; return next; }
        return WhnfCoreCheapAndDelta(next, out nextDelta);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint UnfoldDeltaMiss(uint val, ConstantInfo target, bool allowMultiAbbrev)
    {
        ref readonly ValNode node = ref _store.Nodes[val];
        bool app = node.Kind == ValKind.NeuApp;
        uint head = app ? node.A : val;
        // One delta followed by core reduction (or multi-step Abbrev when the
        // opposite side is non-Abbrev) can select a branch directly.
        uint levels = _store.Nodes[head].B;
        if (!app || !MaySelectBranch(target, allowMultiAbbrev)
            || !TryReduceCasesWithInfo(val, head, target, levels, (int)node.B, (int)node.C,
                out uint next, deltaMode: allowMultiAbbrev ? (byte)2 : (byte)1))
            next = UnfoldVisible(val, target, levels, app ? (int)node.B : 0, app ? (int)node.C : 0);
        return next;
    }
#else
    private uint UnfoldAndCheapWhnf(uint val, ConstantInfo target)
        => TryUnfoldHead(val, out uint unfolded) ? WhnfCore(unfolded, cheapProj: true) : val;
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryUnfoldProjApp(uint val, out uint reduced)
    {
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode n = ref Unsafe.Add(ref nodesBase, (nuint)val);
        if (n.Kind != ValKind.NeuProj
            && (n.Kind != ValKind.NeuApp || Unsafe.Add(ref nodesBase, (nuint)n.A).Kind != ValKind.NeuProj))
        {
            reduced = 0;
            return false;
        }
        return TryUnfoldProjAppSlow(val, out reduced);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryUnfoldProjAppSlow(uint val, out uint reduced)
    {
        reduced = WhnfCore(val, cheapProj: false);
        return reduced != val;
    }

    private ConstantInfo? DeltaTarget(uint val)
    {
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode n = ref Unsafe.Add(ref nodesBase, (nint)val);
        ref readonly ValNode hn = ref n;
        if (n.Kind != ValKind.NeuConst)
        {
            if (n.Kind != ValKind.NeuApp) return null;
            hn = ref Unsafe.Add(ref nodesBase, (nint)n.A);
            if (hn.Kind != ValKind.NeuConst) return null;
        }

        ConstantInfo? info = FindConstant(new NameId((int)hn.A));
        if (info is null || !info.IsDeltaCandidate) return null;
        return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.LevelListLen), (nint)hn.B) == info.LevelParams.Length
            ? info : null;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ReducibilityKind HintOf(ConstantInfo info)
        => info.Kind == ConstantKind.Definition ? info.Reducibility : ReducibilityKind.Opaque;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int CompareHints(ConstantInfo first, ConstantInfo second)
    {
        ReducibilityKind h1 = HintOf(first), h2 = HintOf(second);
        if (h1 == h2)
        {
            if (h1 != ReducibilityKind.Regular || first.Height == second.Height) return 0;
            return first.Height > second.Height ? -1 : 1;
        }
        if (h1 == ReducibilityKind.Opaque) return 1;
        if (h2 == ReducibilityKind.Opaque) return -1;
        return h1 == ReducibilityKind.Abbrev ? -1 : 1;
    }

    private bool ConstHeadLevelsEquiv(uint appA, uint appB)
    {
        uint ha = _store.Nodes[appA].A;
        uint hb = _store.Nodes[appB].A;
        return LevelsEquiv(_store.Nodes[ha].B, _store.Nodes[hb].B);
    }

    private bool LevelsEquiv(uint listA, uint listB)
    {
        if (listA == listB) return true;
        int len = _store.LevelListLen[listA];
        if (len != _store.LevelListLen[listB]) return false;
        ReadOnlySpan<LevelId> sa = _store.LevelListSpan(listA);
        ReadOnlySpan<LevelId> sb = _store.LevelListSpan(listB);
        for (int i = 0; i < len; i++)
            if (sa[i] != sb[i] && !_lv.Equiv(sa[i], sb[i], _levelStep))
                return false;
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsConstVal(uint val, NameId name)
    {
        ref readonly ValNode n = ref _store.Nodes[val];
        return n.Kind == ValKind.NeuConst && new NameId((int)n.A) == name;
    }

    // ---- Nat offset equality ---------------------------------------------

    private bool IsNatZeroVal(uint val)
    {
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind == ValKind.LitNatSmall) return n.A == 0 && n.B == 0;
        if (n.Kind == ValKind.NeuConst) return new NameId((int)n.A) == _nat!.Zero;
        if (n.Kind == ValKind.LitRef)
        {
            LiteralValue lit = _store.RefLiterals[(int)n.A];
            return lit.Kind == LiteralKind.Nat && lit.AsBigInteger().IsZero;
        }
        return false;
    }

    private bool TryNatPredecessorVal(uint val, out uint pred)
    {
        pred = 0;
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind == ValKind.LitNatSmall)
        {
            ulong small = ((ulong)n.B << 32) | n.A;
            if (small == 0) return false;
            pred = _store.MkNatSmall(small - 1);
            return true;
        }
        if (n.Kind == ValKind.LitRef)
        {
            LiteralValue lit = _store.RefLiterals[(int)n.A];
            if (lit.Kind != LiteralKind.Nat) return false;
            BigInteger v = lit.AsBigInteger();
            if (v.IsZero) return false;
            pred = _store.MkLiteral(LiteralValue.Nat(v - 1));
            return true;
        }
        if (n.Kind == ValKind.NeuApp && n.C == 1 && IsConstVal(n.A, _nat!.Succ))
        {
            pred = _store.SpinePool[n.B];
            return true;
        }
        return false;
    }

#if DIESIS_V5
    // Both rules need a zero or a successor on each side. Only a literal,
    // the zero constant or a unary application of the successor can be
    // either, so any other pair is answered from the two node records.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private Verdict IsDefEqOffsetNat(uint t, uint s)
    {
        if (_nat is null || !MayBeNatOffset(t) || !MayBeNatOffset(s)) return Verdict.Unknown;
        return IsDefEqOffsetNatCore(t, s);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool MayBeNatOffset(uint val)
    {
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode n = ref Unsafe.Add(ref nodesBase, (nint)val);
        ValKind kind = n.Kind;
        if (kind is ValKind.LitNatSmall or ValKind.LitRef) return true;
        if (kind == ValKind.NeuConst) return new NameId((int)n.A) == _nat!.Zero;
        if (kind != ValKind.NeuApp || n.C != 1) return false;
        ref readonly ValNode head = ref Unsafe.Add(ref nodesBase, (nint)n.A);
        return head.Kind == ValKind.NeuConst && new NameId((int)head.A) == _nat!.Succ;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private Verdict IsDefEqOffsetNatCore(uint t, uint s)
    {
#else
    private Verdict IsDefEqOffsetNat(uint t, uint s)
    {
        if (_nat is null) return Verdict.Unknown;
#endif
        if (IsNatZeroVal(t) && IsNatZeroVal(s)) return Verdict.Equal;
        if (TryNatPredecessorVal(t, out uint tp) && TryNatPredecessorVal(s, out uint sp))
            return Decided(IsDefEq(tp, sp));
        return Verdict.Unknown;
    }

#if DIESIS_V5
    // Delta selected the admitted Nat.add. Its successor and zero rules
    // give Nat.add x 1 = Nat.succ x without constructing a smaller sum.
    private bool TryAddOne(uint val, out uint term)
    {
        term = 0;
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind != ValKind.NeuApp || n.C != 2) return false;
        term = _store.SpinePool[n.B];
        uint rhs = Whnf(_store.SpinePool[n.B + 1]);
        ref readonly ValNode value = ref _store.Nodes[rhs];
        return value.Kind == ValKind.LitNatSmall && value.A == 1 && value.B == 0;
    }
#endif

    // ---- lazy delta projection -------------------------------------------

    private bool LazyDeltaProjReduction(ref uint tn, ref uint sn, NameId structName, uint fieldIdx)
    {
        while (true)
        {
            Burn();
            Verdict step = LazyDeltaReductionStep(ref tn, ref sn, out bool stuck);
            if (step == Verdict.Equal) return true;
            if (step == Verdict.Unknown && !stuck) continue;

            if (TryConstructorField(tn, structName, fieldIdx, out uint tf)
                && TryConstructorField(sn, structName, fieldIdx, out uint sf))
                return IsDefEq(tf, sf);

            return IsDefEq(tn, sn);
        }
    }

    // ---- structural application congruence -------------------------------

    private bool IsDefEqApp(uint t, uint s)
    {
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        ref readonly ValNode nt = ref Unsafe.Add(ref nodesBase, (nuint)t);
        ref readonly ValNode ns = ref Unsafe.Add(ref nodesBase, (nuint)s);
        if (nt.Kind != ValKind.NeuApp || ns.Kind != ValKind.NeuApp || nt.C != ns.C)
            return false;

        uint ht = nt.A;
        uint hs = ns.A;
        int len = (int)nt.C;
        int tStart = (int)nt.B;
        int sStart = (int)ns.B;

        if (ht != hs && !IsDefEq(ht, hs)) return false;

        ulong mask = 0;
        if (_proofArgumentsMasked)
        {
            nodesBase = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
            ref readonly ValNode nht = ref Unsafe.Add(ref nodesBase, (nuint)ht);
            if (nht.Kind == ValKind.NeuConst
                && (ht == hs || (Unsafe.Add(ref nodesBase, (nuint)hs).Kind == ValKind.NeuConst
                    && nht.A == Unsafe.Add(ref nodesBase, (nuint)hs).A)))
                mask = ProofArgumentMaskOf(new NameId((int)nht.A));
        }

        uint[] pool = _store.SpinePool;
        ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(pool);
        for (int i = 0; i < len; i++)
        {
            uint ta = Unsafe.Add(ref poolBase, tStart + i);
            uint sa = Unsafe.Add(ref poolBase, sStart + i);
            if (ta == sa) continue;
            if (i < 64 && ((mask >> i) & 1UL) != 0)
                ProofArgumentsNotCompared++;
            else if (!IsDefEq(ta, sa))
                return false;
        }
        return true;
    }

    // ---- eta, struct eta, string expansion, unit-like --------------------

    private bool TryEtaExpansion(uint lam, uint other)
    {
        if (_store.Nodes[lam].Kind != ValKind.Lam || _store.Nodes[other].Kind == ValKind.Lam)
            return false;

        uint otherType;
        try { otherType = Whnf(TypeOf(other)); }
        catch (TypeCheckException) { return false; }

        if (!IsForallKind(_store.Nodes[otherType].Kind)) return false;

        uint domLam = ForceLamDomain(lam);
        uint domOther = ForallDomain(otherType);
        if (domLam != domOther && !IsDefEq(domLam, domOther)) return false;

        uint loc = OpenLocal(domLam);
        try
        {
            return IsDefEq(Apply1(lam, loc), Apply1(other, loc));
        }
        finally
        {
            _depth--;
        }
    }

    private bool TryEtaStruct(uint t, uint s)
    {
        ref readonly ValNode ns = ref _store.Nodes[s];
        uint head;
        int spineStart = 0;
        int spineLen = 0;
        if (ns.Kind == ValKind.NeuConst)
        {
            head = s;
        }
        else if (ns.Kind == ValKind.NeuApp)
        {
            head = ns.A;
            spineStart = (int)ns.B;
            spineLen = (int)ns.C;
        }
        else return false;

        ref readonly ValNode nh = ref _store.Nodes[head];
        if (nh.Kind != ValKind.NeuConst) return false;

        ConstructorMeta? meta = FindVisibleConstructor(new NameId((int)nh.A));
        if (meta is null) return false;
        uint arity = meta.NumParams + meta.NumFields;
        if (spineLen > arity || (spineLen < arity && !LeanProfile.PartialStructureEta)) return false;
        if (!TryVisibleEtaStructureConstructor(meta.InductiveName, out NameId sole) || sole != meta.Name)
            return false;

        uint type;
        try
        {
            uint otherType = TypeOf(t);
            type = TypeOf(s);
            if (!IsDefEq(otherType, type)) return false;
        }
        catch (TypeCheckException) { return false; }

        if (spineLen == arity) return FieldsEqual(t, spineStart, meta);

        uint savedDepth = _depth;
        try
        {
            // Each missing parameter or field gets one shared local, as in TypeChecker.
            for (; spineLen < arity; spineLen++)
            {
                if (!IsForallKind(_store.Nodes[type].Kind)) return false;
                uint local = OpenLocal(ForallDomain(type));
                t = Apply1(t, local);
                s = Apply1(s, local);
                type = InstForall(type, local);
            }
            return FieldsEqual(t, (int)_store.Nodes[s].B, meta);
        }
        finally { _depth = savedDepth; }
    }

    private bool FieldsEqual(uint t, int spineStart, ConstructorMeta meta)
    {
#if DIESIS_V5
        // The types are equal, so once the fields before a proof field are too, both
        // sides prove one proposition. This is the rule for two applications of the
        // constructor, one of them written as projections (see ProofArgumentMask).
        ulong mask = _proofArgumentsMasked ? ProofArgumentMaskOf(meta.Name) : 0;
#endif
        for (uint i = 0; i < meta.NumFields; i++)
        {
#if DIESIS_V5
            uint pos = meta.NumParams + i;
            if (pos < 64 && ((mask >> (int)pos) & 1) != 0)
            {
                ProofArgumentsNotCompared++;
                continue;
            }

#endif
            uint proj = _store.MkProj(meta.InductiveName, i, t);
            uint field = _store.SpinePool[spineStart + (int)(meta.NumParams + i)];
            if (proj != field && !IsDefEq(proj, field)) return false;
        }
        return true;
    }

    private Verdict TryStringLitExpansion(uint t, uint s)
    {
        if (_str is null) return Verdict.Unknown;
        ref readonly ValNode ns = ref _store.Nodes[s];
        if (ns.Kind != ValKind.NeuApp || ns.C != 1 || !IsConstVal(ns.A, _str.StringOfList))
            return Verdict.Unknown;
        if (!TryExpandStrLit(t, out uint expanded))
            return Verdict.Unknown;
        return Decided(IsDefEq(Whnf(expanded), s));
    }

#if DIESIS_V5
    // A complete answer for the whole type, never for a field examined
    // under the assumption that an enclosing type is unit-like.
    private bool UnitLikeType(uint type)
    {
        if (_store.TryGetTypeFact(type, ValueStore.UnitLikeFact, out bool known)) return known;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        bool result;
        try
        {
            result = UnitLike(type, []);
        }
        finally
        {
            bool hadAbsent = _absentRead;
            _absentRead = outerAbsent | hadAbsent;
            outerAbsent = hadAbsent;
        }
        if (!outerAbsent) _store.PutTypeFact(type, ValueStore.UnitLikeFact, result);
        return result;
    }
#endif

    private bool IsDefEqUnitLike(uint x, uint y)
    {
        uint xType;
        try { xType = Whnf(TypeOf(x)); }
        catch (TypeCheckException) { return false; }

        if (LeanProfile.Renovated)
#if DIESIS_V5
            return UnitLikeType(xType) && IsDefEq(xType, TypeOf(y));
#else
            return UnitLike(xType, []) && IsDefEq(xType, TypeOf(y));
#endif

        ref readonly ValNode xt = ref _store.Nodes[xType];
        uint head = xt.Kind == ValKind.NeuApp ? xt.A : xType;
        ref readonly ValNode nh = ref _store.Nodes[head];
        if (nh.Kind != ValKind.NeuConst) return false;

        if (!TryVisibleEtaStructureConstructor(new NameId((int)nh.A), out NameId sole)) return false;
        ConstructorMeta? meta = FindVisibleConstructor(sole);
        if (meta is null || meta.NumFields != 0) return false;

        uint yType;
        try { yType = TypeOf(y); }
        catch (TypeCheckException) { return false; }

        return IsDefEq(xType, yType);
    }

    private bool TryDefEqClosedBool(uint term, uint constVal, NameId targetConst)
    {
        if (IsConstVal(term, targetConst)) return true;
        NameId otherConst = targetConst == _nat!.BoolTrue ? _nat.BoolFalse : _nat.BoolTrue;
        if (IsConstVal(term, otherConst)) return false;

        uint cachedWhnf = _store.Memos[term].WhnfPlus1;
        if (cachedWhnf != 0)
            return IsConstVal(cachedWhnf - 1, targetConst);

        if (TryReduceNatOp(term, out uint natRed))
        {
            if (!_absentRead) _store.Memos[term].WhnfPlus1 = natRed + 1;
            return IsConstVal(natRed, targetConst);
        }

#if DIESIS_V3
        if (_earlyDeadline == long.MaxValue && UseValueReductionForClosedBool(term))
            return IsConstVal(Whnf(term), targetConst);
#endif

        if (TryWhnfClosedIsConst(term, targetConst, out bool matches))
        {
            if (matches && !_absentRead) _store.Memos[term].WhnfPlus1 = constVal + 1;
            return matches;
        }

        return IsConstVal(Whnf(term), targetConst);
    }

#if DIESIS_V3
    // A closed checker applied to a proposed first-order result often revisits
    // the same data. Let ordinary reduction share those values within a session.
    // This only selects an evaluator. The Boolean still has to reduce.
    private bool UseValueReductionForClosedBool(uint term)
    {
        ref readonly ValNode call = ref _store.Nodes[term];
        if (call.Kind != ValKind.NeuApp) return false;
#if DIESIS_V5
        // Decisions can discard large proofs, so retain the V3 choice
        // below for them. Only reduction can establish the result.
        if (!IsConstVal(call.A, _owner.DecisionOperator)) return true;
#endif
        if (call.C < 2) return false;
        ref readonly ValNode last = ref _store.Nodes[_store.SpinePool[call.B + call.C - 1]];
        if (last.Kind != ValKind.NeuApp) return false;
        ref readonly ValNode head = ref _store.Nodes[last.A];
        if (head.Kind != ValKind.NeuConst) return false;
        ConstructorMeta? ctor = FindVisibleConstructor(new NameId((int)head.A));
        return ctor is { NumParams: 0 } && ctor.NumFields == last.C;
    }
#endif

    private bool TryWhnfClosedIsConst(uint t, NameId targetConst, out bool matches)
    {
        ExprArena.ArenaMark mark = _a.Mark();
        bool epochMatched = _a.Epoch == _lastArenaEpoch;
        _readbackMemo.Clear();
        try
        {
            if (!TryReadbackClosed(t, _readbackMemo, out ExprId expr))
            {
                matches = false;
                return false;
            }

#if DIESIS_V5
            // The other machine counts both numbers itself. Hand it the
            // remaining allowance and take back what it leaves, even when
            // it stops on a ceiling.
            long fuel = _fuel;
            bool absentRead, earlyAbandoned;
            try
            {
                matches = _owner.TryWhnfClosedIsConst(
                    expr,
                    targetConst,
                    _visibleBelow,
                    ref fuel,
                    ref _fuelBurned,
                    ref _traverseSteps,
                    _earlyDeadline,
                    ref _earlyStepsSpent,
                    _eagerReduce,
                    out absentRead,
                    out earlyAbandoned);
            }
            finally
            {
                _fuel = fuel;
            }
#else
            matches = _owner.TryWhnfClosedIsConst(
                expr,
                targetConst,
                _visibleBelow,
                ref _fuel,
                ref _fuelBurned,
                ref _traverseSteps,
                _earlyDeadline,
                ref _earlyStepsSpent,
                _eagerReduce,
                out bool absentRead,
                out bool earlyAbandoned);
#endif
            if (absentRead) _absentRead = true;
            if (earlyAbandoned) throw EarlyAbandoned.Instance;
            if (_traverseSteps > _maxTraverseSteps) ThrowTraverseCeiling();
            return true;
        }
        finally
        {
            _readbackMemo.Clear();
            _a.RollbackTo(mark);
            if (epochMatched) _lastArenaEpoch = _a.Epoch;
        }
    }

    private bool TryReadbackClosed(uint valId, Dictionary<uint, ExprId> memo, out ExprId result)
    {
        if (memo.TryGetValue(valId, out result)) return true;
        Burn();

        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            throw new BudgetExceededException(
                "The type checker ran out of stack space: the recursion is too deep for this thread.");

        ValNode n = _store.Nodes[valId];
        if (n.IsOpen)
        {
            result = default;
            return false;
        }

        switch (n.Kind)
        {
            case ValKind.Sort:
                result = _a.Sort(new LevelId((int)n.A));
                break;

            case ValKind.LitNatSmall:
                result = _a.NatLit(((ulong)n.B << 32) | n.A);
                break;

            case ValKind.LitRef:
            {
                LiteralValue lit = _store.RefLiterals[(int)n.A];
                result = lit.Kind == LiteralKind.Str
                    ? _a.StrLit(lit.Str!)
                    : _a.NatLit(lit.AsBigInteger());
                break;
            }

            case ValKind.NeuConst:
                result = _a.Const(new NameId((int)n.A), _store.LevelListSpan(n.B));
                break;

            case ValKind.NeuProj:
            {
                if (!TryReadbackClosed(n.C, memo, out ExprId target))
                {
                    result = default;
                    return false;
                }
                result = _a.Proj(new NameId((int)n.A), n.B, target);
                break;
            }

            case ValKind.NeuApp:
            {
                if (!TryReadbackClosed(n.A, memo, out ExprId cur))
                {
                    result = default;
                    return false;
                }
                int start = (int)n.B;
                int len = (int)n.C;
                for (int i = 0; i < len; i++)
                {
                    uint argVal = _store.SpinePool[start + i];
                    if (!TryReadbackClosed(argVal, memo, out ExprId argExpr))
                    {
                        result = default;
                        return false;
                    }
                    cur = _a.App(cur, argExpr);
                }
                result = cur;
                break;
            }

            case ValKind.ForallConst:
            {
                if (!TryReadbackClosed(n.A, memo, out ExprId dom)
                    || !TryReadbackClosed(n.B, memo, out ExprId cod))
                {
                    result = default;
                    return false;
                }
                result = _a.Forall(NameId.Anonymous, dom, Subst.Lift(_a, cod, 1), BinderInfo.Default);
                break;
            }

            case ValKind.Lam:
            case ValKind.Forall:
            case ValKind.ForallLam:
                result = ReadbackVal(valId, 0);
                break;

            default:
                result = default;
                return false;
        }

        memo[valId] = result;
        return true;
    }

    /// <summary>
    /// True when <paramref name="val"/> is already in weak-head normal form and cannot reduce
    /// further under delta, projection, recursor, quotient, or native Nat rules. When one side of
    /// <see cref="LazyDeltaReductionStep"/> is irreducible and the other side is a closed delta
    /// candidate, reducing the closed side directly via <see cref="Whnf"/> executes the exact same
    /// reductions while enabling scratch compaction on long closed computations.
    /// </summary>
    private bool IsIrreducibleWhnf(uint val)
    {
        ref readonly ValNode n = ref _store.Nodes[val];
        switch (n.Kind)
        {
            case ValKind.Sort:
            case ValKind.LitNatSmall:
            case ValKind.LitRef:
            case ValKind.Lam:
            case ValKind.Forall:
            case ValKind.ForallConst:
            case ValKind.ForallLam:
            case ValKind.NeuLocal:
            case ValKind.NeuConst:
                return true;

            case ValKind.NeuApp:
            {
                ref readonly ValNode hn = ref _store.Nodes[n.A];
#if DIESIS_V5
                if (hn.Kind == ValKind.NeuLocal) return true;
                if (hn.Kind != ValKind.NeuConst) return false;
                ConstantInfo? info = FindConstant(new NameId((int)hn.A));
                if (info is null) return false;
                if (info.Kind is ConstantKind.Constructor or ConstantKind.Axiom or ConstantKind.Inductive or ConstantKind.Opaque)
                    return true;
                if (info.Kind is ConstantKind.Recursor or ConstantKind.Quot)
                    return n.Memo.WhnfCorePlus1 == val + 1 || n.Memo.WhnfPlus1 == val + 1;
                return false;
#else
                if (hn.Kind != ValKind.NeuConst) return false;
                ConstantInfo? info = FindConstant(new NameId((int)hn.A));
                return info is not null && info.Kind is ConstantKind.Constructor or ConstantKind.Axiom or ConstantKind.Inductive;
#endif
            }

            default:
                return false;
        }
    }
}
