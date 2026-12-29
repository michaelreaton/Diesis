// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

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

    // A comparison has failed since the session began, for whichever declaration. What follows
    // from that can be stored without it, such as a recursor that stays stuck. So this is set by
    // every failure and stays until the store is empty.
    private bool _comparisonFailed;

#if DIESIS_V5
    // Identical values and remembered equalities return without the
    // frame of the full comparison. The miss path reuses the key and slot.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsDefEq(uint t, uint s)
    {
        if (t == s) return true;
        ulong pair = ValueStore.ConversionKey(t, s);
        ValueStore.Conversion prior = base.LookupConversion(pair, out int slot);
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
        if (prior != ValueStore.Conversion.Unknown)
        {
            if (prior == ValueStore.Conversion.EqualByProofs)
            {
                _restsOnProofs = true;
                return true;
            }
            if (!_eagerReduce && (prior == ValueStore.Conversion.Failed || _earlyDeadline != long.MaxValue))
            {
                _comparisonFailed = true;
                return false;
            }
        }
#elif DIESIS_V3
        ulong pair = ValueStore.ConversionKey(t, s);
        ValueStore.Conversion prior = base.LookupConversion(pair);
        if (prior == ValueStore.Conversion.Equal) return true;
        if (prior == ValueStore.Conversion.EqualByProofs)
        {
            _restsOnProofs = true;
            return true;
        }
        bool speculative = _earlyDeadline != long.MaxValue;
        if (!_eagerReduce && (prior == ValueStore.Conversion.Failed
            || (speculative && prior == ValueStore.Conversion.Speculative)))
        {
            _comparisonFailed = true;
            return false;
        }
#else
        if (base.HasDefEqPos(t, s)) return true;
        // A failed speculative comparison can save another attempt during an
        // early argument check. Ordinary conversion must still try the pair.
        bool speculative = _earlyDeadline != long.MaxValue;
        if (!_eagerReduce && base.HasDefEqNeg(t, s, speculative))
        {
            _comparisonFailed = true;
            return false;
        }
#endif
#if DIESIS_V5
        // Nearly always nothing absent was read so far. Then what the mark says after the
        // comparison is about this comparison alone, and it already stands as the outer one needs it.
        if (_absentRead) return IsDefEqMarkAside(t, s, pair, slot, prior);
        BurnHere(ref slot);
        bool outerProofs = !LeanProfile.ProofMajorsAsWritten && _restsOnProofs;
        if (!LeanProfile.ProofMajorsAsWritten) _restsOnProofs = false;
        bool equal = IsDefEqBody(t, s);
        bool hadAbsent = _absentRead;
#else
        bool outerProofs = _restsOnProofs;
        _restsOnProofs = false;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        bool equal = IsDefEqBody(t, s);
        bool hadAbsent = _absentRead;
        _absentRead = outerAbsent | hadAbsent;
#endif
        bool byProofs = !LeanProfile.ProofMajorsAsWritten && equal && _restsOnProofs;
        if (!LeanProfile.ProofMajorsAsWritten) _restsOnProofs = outerProofs | byProofs;
        if (!equal) _comparisonFailed = true;

#if DIESIS_V5
        // A recursive call can have replaced the entry. Only keep the
        // key and fixed-table slot across recursion and publish once closed.
        if (!hadAbsent)
        {
            if (equal) base.RememberConversionAt(slot, pair, byProofs ? ValueStore.Conversion.EqualByProofs : ValueStore.Conversion.Equal);
            else if (!_eagerReduce)
            {
                // Nested speculation restores its deadline in finally. Only
                // a failed comparison needs to retain this distinction.
                bool speculative = _earlyDeadline != long.MaxValue;
                base.RememberConversionAt(slot, pair, speculative ? ValueStore.Conversion.Speculative : ValueStore.Conversion.Failed);
            }
        }
#elif DIESIS_V3
        // A recursive call can have replaced the entry. Only keep the
        // key across recursion and publish once the obligation is closed.
        if (!hadAbsent)
        {
            if (equal) base.RememberConversion(pair, byProofs ? ValueStore.Conversion.EqualByProofs : ValueStore.Conversion.Equal);
            else if (!_eagerReduce && base.ValueAt(t).Kind != ValKind.Lam && base.ValueAt(s).Kind != ValKind.Lam)
                base.RememberConversion(pair, speculative ? ValueStore.Conversion.Speculative : ValueStore.Conversion.Failed);
        }
#else
        if (equal)
        {
            if (!hadAbsent && !byProofs) base.PutDefEqPos(t, s);
        }
        else if (!hadAbsent && !_eagerReduce
            && base.ValueAt(t).Kind != ValKind.Lam && base.ValueAt(s).Kind != ValKind.Lam)
        {
            // An interrupted comparison unwinds past this point without writing.
            base.PutDefEqNeg(t, s, speculative);
        }
#endif
        return equal;
    }

#if DIESIS_V5
    // What the outer comparison read is no reason to forget the result of this one.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool IsDefEqMarkAside(uint t, uint s, ulong pair, int slot, ValueStore.Conversion prior)
    {
        _absentRead = false;
        bool equal = IsDefEqMiss(t, s, pair, slot, prior);
        _absentRead = true;
        return equal;
    }
#endif

    // For b >= 2, b^n has at least n+1 bits. This can disprove a
    // comparison even when the exponent is too large for native reduction.
    private bool PowerExceedsLiteral(uint power, uint other)
    {
        ValNode app = base.ValueAt(power);
        return app.Kind == ValKind.NeuApp && app.C == 2 && IsConstVal(app.A, _nat!.Pow)
            && TryNatValue(base.SpinePool[app.B + 1], out BigInteger exponent)
            && exponent > uint.MaxValue
            && TryNatValue(base.SpinePool[app.B], out BigInteger radix) && radix > 1
            && TryNatValue(other, out BigInteger literal) && exponent >= literal.GetBitLength();
    }

#if DIESIS_V5
    // One caller. Its frame and the comparison's share one prolog.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
#endif
    private bool IsDefEqBody(uint t, uint s)
    {
#if !DIESIS_V5
        Burn();
#endif

#if DIESIS_V5
        // IsDefEq already handled identical ids. QuickIsDefEq only applies
        // when both values have non-neutral kinds (Sort..ForallLam <= 7).
        ref NodeUnit nodesBase0 = ref Table.Before(in base.NodeUnits);
        // From here on only in the width of an address: a number that is kept in both has two registers.
        nuint one = t, two = s;
        // Three pairs in four are two applications. Nothing is kept over
        // the calls that the others need, so the common way writes nothing to the stack.
        if (ValNodes.After(ref nodesBase0, one).Kind != ValKind.NeuApp || ValNodes.After(ref nodesBase0, two).Kind != ValKind.NeuApp)
        {
            // Another conversion than above, so that no place is kept for this seldom way.
            ValKind leftKind = ValNodes.After(ref nodesBase0, one).Kind;
            ValKind rightKind = ValNodes.After(ref nodesBase0, two).Kind;
            // QuickIsDefEq only applies when both values have non-neutral kinds (Sort..ForallLam <= 7).
            if (((byte)leftKind | (byte)rightKind) <= (byte)ValKind.ForallLam)
            {
                Verdict quick = QuickIsDefEq((uint)one, (uint)two);
                if (quick != Verdict.Unknown) return quick == Verdict.Equal;
            }
            // A power is an application. A numeral is a literal or Nat.zero.
            // Only mixed pairs need the check, and only in one orientation.
            else if (LeanProfile.Renovated)
            {
                bool leftApp = leftKind == ValKind.NeuApp;
                if (leftApp != (rightKind == ValKind.NeuApp)
                    && _nat is { Pow.IsNone: false })
                {
                    ValKind otherKind = leftApp ? rightKind : leftKind;
                    if (otherKind is ValKind.LitNatSmall or ValKind.LitRef or ValKind.NeuConst
                        && (leftApp ? PowerExceedsLiteral((uint)one, (uint)two) : PowerExceedsLiteral((uint)two, (uint)one))) return false;
                }
            }

            // Read again, for what ran before can have moved the values.
            nodesBase0 = ref Table.Before(in base.NodeUnits);
            ref readonly ValNode first = ref ValNodes.After(ref nodesBase0, one);
            ref readonly ValNode second = ref ValNodes.After(ref nodesBase0, two);
            uint known = first.Memo.Whnf;
            if (known != 0 && known == second.Memo.Whnf)
            {
                Verdict met = EqualBelow((uint)one, (uint)two);
                if (Settles(met)) return met == Verdict.Equal;
            }
            if (first.Kind == ValKind.NeuProj && second.Kind == ValKind.NeuProj && first.A == second.A && first.B == second.B
                && ArgumentsEqualWithinSteps((uint)one, (uint)two, null)) return true;
            return IsDefEqBodyTail((uint)one, (uint)two, null);
        }

        uint wt = ValNodes.After(ref nodesBase0, one).Memo.Whnf;
        if (wt != 0 && wt == ValNodes.After(ref nodesBase0, two).Memo.Whnf)
        {
            Verdict met = EqualBelow((uint)one, (uint)two);
            if (Settles(met)) return met == Verdict.Equal;
            // Read again, for the question can have moved the values.
            nodesBase0 = ref Table.Before(in base.NodeUnits);
        }
#else
        Verdict quick = QuickIsDefEq(t, s);
        if (quick != Verdict.Unknown) return quick == Verdict.Equal;
        if (LeanProfile.Renovated && _nat is { Pow.IsNone: false }
            && (PowerExceedsLiteral(t, s) || PowerExceedsLiteral(s, t))) return false;
        uint wt = base.MemoAt(t).Whnf;
        if (wt != 0 && wt == base.MemoAt(s).Whnf) return true;
#endif

#if DIESIS_V3
#if !DIESIS_V5
        ref readonly ValNode left = ref base.ValueAt(t);
        ref readonly ValNode right = ref base.ValueAt(s);
#endif
#if DIESIS_V5
        if (ValNodes.After(ref nodesBase0, one).A == ValNodes.After(ref nodesBase0, two).A && ValNodes.After(ref nodesBase0, one).C == ValNodes.After(ref nodesBase0, two).C)
#else
        if (left.Kind == ValKind.NeuApp && right.Kind == ValKind.NeuApp
            && left.A == right.A && left.C == right.C)
#endif
        {
#if DIESIS_V5
            int firstDiff = base.FirstDiffCongruent(in ValNodes.After(ref nodesBase0, one), in ValNodes.After(ref nodesBase0, two));
            if (firstDiff < 0) return true;
            ref readonly ValNode head = ref base.ValueAt(ValNodes.After(ref nodesBase0, one).A);
            if (head.Kind == ValKind.NeuConst)
            {
                NameId name = new((int)head.A);
                if (IsPlain(name, out ConstantInfo? info) || (info = FindTaking(name, head.B)) is not null)
                {
                    if (info.IsDeltaCandidate)
                    {
                        // Only reuse the actual result of unfolding each application.
                        // Zero and one encode missing and blocked steps. Successful
                        // conversions through a third term need not be transitive.
                        uint delta = ValNodes.After(ref nodesBase0, one).Memo.DeltaOrDomain;
                        if (delta >= 2 && delta == base.ValueAt((uint)two).Memo.DeltaOrDomain)
                        {
                            Verdict met = EqualBelow((uint)one, (uint)two);
                            if (Settles(met)) return met == Verdict.Equal;
                        }
                        if (ArgumentsEqualWithinSteps((uint)one, (uint)two, info, firstDiff)) return true;
                        return IsDefEqBodyTail((uint)one, (uint)two, info);
                    }
                    if (info.Kind is ConstantKind.Inductive or ConstantKind.Constructor or ConstantKind.Axiom
                        && VisibleNotProof(info, (int)ValNodes.After(ref nodesBase0, one).C))
                        return CompareRigidSpines((uint)one, (uint)two, info, firstDiff);
                    if (info.Kind == ConstantKind.Recursor)
                    {
                        if (SameDefinitionApplied((uint)one, (uint)two) && EqualBeforeComputing((uint)one, (uint)two, firstDiff))
                            return true;
                    }
                }
            }
            else if (head.Kind == ValKind.NeuLocal && head.B != ValueStore.DummyVal
                && TypeValIsStaticallyNotProp(head.B))
            {
                return CompareLocalSpines((uint)one, (uint)two, firstDiff);
            }
            else if (head.Kind == ValKind.NeuProj && EqualBeforeComputing((uint)one, (uint)two, firstDiff))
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
        else if (ValNodes.After(ref nodesBase0, one).C == ValNodes.After(ref nodesBase0, two).C)
        {
            // left.A != right.A here; SameDefinitionApplied holds only for matching NeuProj heads.
            ref NodeUnit nodesRef = ref Table.Before(in base.NodeUnits);
            ref readonly ValNode ht = ref ValNodes.After(ref nodesRef, (nuint)ValNodes.After(ref nodesBase0, one).A);
            ref readonly ValNode hs = ref ValNodes.After(ref nodesRef, (nuint)ValNodes.After(ref nodesBase0, two).A);
            if (ht.Kind == ValKind.NeuProj && hs.Kind == ValKind.NeuProj
                && ht.A == hs.A && ht.B == hs.B
                && EqualBeforeComputing((uint)one, (uint)two))
                return true;
        }
#else
        if (SameDefinitionApplied(t, s) && (Unfolds(t) ? ArgumentsEqualWithinSteps(t, s) : EqualBeforeComputing(t, s)))
            return true;
#endif
#else
        if (SameDefinitionApplied(t, s) && (Unfolds(t) ? ArgumentsEqualWithinSteps(t, s) : EqualBeforeComputing(t, s)))
            return true;
#endif

#if DIESIS_V5
        return IsDefEqBodyTail((uint)one, (uint)two, null);
    }

    // The rules after the congruence checks. Most comparisons end before
    // them, so their locals, out arguments and zeroed references stay out
    // of the frame of the common path. The kinds read here are the same
    // records' kinds: a node's kind and openness never change once interned.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool IsDefEqBodyTail(uint t, uint s, ConstantInfo? knownSameDelta)
    {
        ref NodeUnit nodesTail = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode left = ref ValNodes.After(ref nodesTail, (nuint)t);
        ref readonly ValNode right = ref ValNodes.After(ref nodesTail, (nuint)s);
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
            if (!base.IsOpen(t))
            {
                if (IsConstVal(s, _nat.BoolTrue))
                    return TryDefEqClosedBool(t, s, _nat.BoolTrue);
                if (IsConstVal(s, _nat.BoolFalse))
                    return TryDefEqClosedBool(t, s, _nat.BoolFalse);
            }
            if (!base.IsOpen(s))
            {
                if (IsConstVal(t, _nat.BoolTrue))
                    return TryDefEqClosedBool(s, t, _nat.BoolTrue);
                if (IsConstVal(t, _nat.BoolFalse))
                    return TryDefEqClosedBool(s, t, _nat.BoolFalse);
            }
#endif
        }

#if DIESIS_V5
        // Two chains of projections often read one value along different paths.
        // Follow both to what they read before comparing the structures between.
        // When that fails, the ordinary path below still tries every rule. Nearly
        // every chain of definitions reads data and ends the comparison, so it
        // goes before the proof check. A theorem or a bare projection can be a
        // proof whose record is costly to read, so there the types come first.
        ConstantInfo? leftInfo = knownSameDelta;
        ConstantInfo? rightInfo = knownSameDelta;
        bool follow = _followDepth < FollowLimit;
        bool chainLeft, chainRight;
        if (follow)
        {
            // A side that starts no chain is its own end and needs no walk.
            chainLeft = StartsChain(t, ref leftInfo);
            chainRight = StartsChain(s, ref rightInfo);
            // Both heads are known here at no cost. One recursor among them is rare.
            if (leftInfo is not null && rightInfo is not null && !ReferenceEquals(leftInfo, rightInfo))
            {
                if ((leftInfo.Kind == ConstantKind.Recursor) != (rightInfo.Kind == ConstantKind.Recursor)
                    && UnfoldsToRecursor(t, s, leftInfo, rightInfo) && EqualBelow(t, s) is var unfolded && Settles(unfolded))
                    return unfolded == Verdict.Equal;
                if (((!chainLeft && WrittenWith(t, leftInfo, rightInfo)) || (!chainRight && WrittenWith(s, rightInfo, leftInfo)))
                    && MeetsAfterOneStep(t, s, leftInfo, rightInfo, chainLeft))
                    return true;
            }
            if ((chainLeft | chainRight)
                && (!chainLeft || leftInfo is { Kind: ConstantKind.Definition })
                && (!chainRight || rightInfo is { Kind: ConstantKind.Definition }))
            {
                Verdict met = CompareChainEnds(t, s, chainLeft, chainRight, leftInfo, rightInfo);
                if (met == Verdict.Equal && EqualBelow(t, s) is var ends && Settles(ends)) return ends == Verdict.Equal;
                follow = met == Verdict.Unknown;
                chainLeft = chainRight = false;
            }
        }
        else
        {
            chainLeft = chainRight = false;
            if (leftKind == ValKind.NeuApp && rightKind == ValKind.NeuApp && left.A != right.A
                && HeadConstant(left.A) is { } leftHead && HeadConstant(right.A) is { } rightHead
                && (leftHead.Kind == ConstantKind.Recursor) != (rightHead.Kind == ConstantKind.Recursor)
                && UnfoldsToRecursor(t, s, leftHead, rightHead) && EqualBelow(t, s) is var unfolded && Settles(unfolded))
                return unfolded == Verdict.Equal;
        }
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
                // What has a declaration at its head is a call, so its kind says nothing more.
                : leftInfo is not null
                    ? ConstAppStaticallyNotProofWithInfo(leftInfo, in left)
                        || (rightInfo is not null ? ConstAppStaticallyNotProofWithInfo(rightInfo, in right)
                            : (rightKind <= ValKind.ForallLam && rightKind != ValKind.Lam) || StaticallyNotProof(s))
                    : (leftKind <= ValKind.ForallLam && leftKind != ValKind.Lam)
                        || (rightKind <= ValKind.ForallLam && rightKind != ValKind.Lam)
                        || StaticallyNotProof(t)
                        || (rightInfo is not null ? ConstAppStaticallyNotProofWithInfo(rightInfo, in right) : StaticallyNotProof(s));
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
        if (chainLeft | chainRight)
        {
            Verdict met = CompareChainEnds(t, s, chainLeft, chainRight, leftInfo, rightInfo);
            // With the rules of 4.36 the proof check is still to come.
            if (met == Verdict.Equal && (LeanProfile.EarlyProofIrrelevance ? Verdict.Equal : EqualBelow(t, s)) is var ends and not Verdict.Unknown)
                return ends == Verdict.Equal;
            follow = met == Verdict.Unknown;
        }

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
                ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
                ValNodes.After(ref nodesBase, (nuint)t).Memo.WhnfCore = t;
                ValNodes.After(ref nodesBase, (nuint)s).Memo.WhnfCore = s;
            }
        }
        else
        {
            tn = WhnfCoreCheapAndDelta(t, out dt, leftInfo);
            sn = WhnfCoreCheapAndDelta(s, out ds, rightInfo);

            if (tn != t || sn != s)
            {
                if (tn == sn) return true;
                ref NodeUnit nb = ref Table.Before(in base.NodeUnits);
                if (((byte)ValNodes.After(ref nb, (nuint)tn).Kind | (byte)ValNodes.After(ref nb, (nuint)sn).Kind) <= (byte)ValKind.ForallLam)
                {
                    Verdict qn = QuickIsDefEq(tn, sn);
                    if (qn != Verdict.Unknown) return qn == Verdict.Equal;
                }
            }
        }

        if (!LeanProfile.EarlyProofIrrelevance)
        {
            ref NodeUnit nb = ref Table.Before(in base.NodeUnits);
            ValKind ktn = ValNodes.After(ref nb, (nuint)tn).Kind;
            ValKind ksn = ValNodes.After(ref nb, (nuint)sn).Kind;
            if (!((ktn <= ValKind.ForallLam && ktn != ValKind.Lam)
                || (ksn <= ValKind.ForallLam && ksn != ValKind.Lam)))
            {
                Verdict irrelevant = IsDefEqProofIrrelevant(tn, sn);
                if (irrelevant != Verdict.Unknown) return irrelevant == Verdict.Equal;
            }
        }

        Verdict lazy = LazyDeltaReduction(ref tn, ref sn, dt, ds, follow);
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
        ref readonly ValNode ntn = ref base.ValueAt(tn);
        ref readonly ValNode nsn = ref base.ValueAt(sn);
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
        => base.FirstDiffCongruent(in left, in right) < 0;
#else
    private bool KnownCongruent(in ValNode left, in ValNode right)
    {
        uint[] args = base.SpinePool;
        for (uint i = 0; i < left.C; i++)
        {
            uint a = args[left.B + i], b = args[right.B + i];
            if (a != b && !base.HasDefEqPos(a, b)) return false;
        }
        return true;
    }
#endif

#if !DIESIS_V5
    private bool CompareFamily(uint t, uint s)
    {
        if (!_absentRead)
        {
            base.MemoAt(t).WhnfCore = t;
            base.MemoAt(s).WhnfCore = s;
        }
        return CompareStuck(t, s);
    }
#endif

#if DIESIS_V5
    // The head is rigid and not a proof. Until the first recursive comparison
    // the visibility, type-shape and proof-mask checks cannot change the
    // conversion table, so it starts at the first difference that was found.
    [MethodImpl(NativeCode.Inline)]
    private bool CompareRigidSpines(uint t, uint s, ConstantInfo? family, int start)
    {
        ref ValNode left = ref base.ValueAt(t);
        ref ValNode right = ref base.ValueAt(s);
        if (!_absentRead)
        {
            left.Memo.WhnfCore = t;
            right.Memo.WhnfCore = s;
        }
        ulong mask = family is not null && _proofArgumentsMasked ? VisibleProofMask(family) : 0;
        int count = (int)left.C;
        uint[] args = base.SpinePool;
        for (int pos = start; pos < count; pos++)
        {
            uint x = args[left.B + (uint)pos], y = args[right.B + (uint)pos];
            if (x == y) continue;
            if (pos < 64 && ((mask >> pos) & 1) != 0)
                SkipProofArgument();
            else if (!IsDefEq(x, y)) return CompareAfterApp(t, s);
        }
        return true;
    }

    // The same for a head that is a variable, which is seldom.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool CompareLocalSpines(uint t, uint s, int start) => CompareRigidSpines(t, s, null, start);

    // Speculation runs backwards. Later recursive checks can replace the
    // first unresolved entry before we reach it, so probe it again here.
    [MethodImpl(NativeCode.Inline)]
    private bool CompareDefinitionSpines(uint t, uint s, ConstantInfo info, int start)
    {
        // With the rules of 4.38, proofs go uncompared only where types chain. Then no question is left for
        // the end, so nothing has to be kept for one over the calls below.
        if (!LeanProfile.Renovated || !_proofArgumentsMasked) return CompareDefinitionSpinesAsking(t, s, info, start);
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode left = ref ValNodes.After(ref nodesBase, (nuint)t);
        ref readonly ValNode right = ref ValNodes.After(ref nodesBase, (nuint)s);
        uint leftStart = left.B;
        uint rightStart = right.B;
        uint[] args = base.SpinePool;
        ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(args);
        int count = (int)left.C;
        ulong mask = VisibleProofMask(info);
        // Nor what a projection function does not read, if the call has all it takes to unfold.
        ProjectionCode projection = ProjectionOf(info);
        if (count >= projection.Arity) mask |= projection.Unread;
        // The first difference lies in what is not compared, most often in a type both sides are
        // about. Then a variable of one side is seldom equal to what the other has in its place.
        bool untried = start < 64 && ((mask >> start) & 1) != 0;
        for (int pos = count - 1; pos >= start; pos--)
        {
            uint x = Unsafe.Add(ref poolBase, (nint)(leftStart + (uint)pos));
            uint y = Unsafe.Add(ref poolBase, (nint)(rightStart + (uint)pos));
            if (x == y) continue;
            if (pos < 64 && ((mask >> pos) & 1) != 0)
                SkipProofArgument();
            else
            {
                if (untried)
                {
                    untried = false;
                    if (IsVariableAgainstOther(x, y)) return false;
                }
                if (!IsDefEq(x, y)) return false;
            }
        }
        return true;
    }

    // Whether one of two different values is a variable and the other a variable or an application.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsVariableAgainstOther(uint x, uint y)
    {
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ValKind p = ValNodes.After(ref nodesBase, (nuint)x).Kind, q = ValNodes.After(ref nodesBase, (nuint)y).Kind;
        return p == ValKind.NeuLocal ? q is ValKind.NeuApp or ValKind.NeuLocal : q == ValKind.NeuLocal && p == ValKind.NeuApp;
    }

    // The same where two proofs may come to one value and still have types that are not found equal.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool CompareDefinitionSpinesAsking(uint t, uint s, ConstantInfo info, int start)
    {
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode left = ref ValNodes.After(ref nodesBase, (nuint)t);
        ref readonly ValNode right = ref ValNodes.After(ref nodesBase, (nuint)s);
        uint leftStart = left.B;
        uint rightStart = right.B;
        uint[] args = base.SpinePool;
        ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(args);
        int count = (int)left.C;
        ulong proofs = _proofArgumentsMasked ? VisibleProofMask(info) : 0;
        // Nor what a projection function does not read, if the call has all it takes to unfold.
        ProjectionCode projection = ProjectionOf(info);
        ulong unread = count >= projection.Arity ? projection.Unread : 0;
        ulong mask = proofs | unread;
        for (int pos = count - 1; pos >= start; pos--)
        {
            uint x = Unsafe.Add(ref poolBase, (nint)(leftStart + (uint)pos));
            uint y = Unsafe.Add(ref poolBase, (nint)(rightStart + (uint)pos));
            if (x == y) continue;
            if (pos < 64 && ((mask >> pos) & 1) != 0)
                SkipProofArgument();
            else if (!IsDefEq(x, y)) return false;
        }
        return unread == 0 || !TypesNeedNotChain || ParametersDoNotMatter(t, s, proofs & ~unread, unread);
    }

    // Two calls of a projection function agree but for parameters that it does not read. Lean unfolds both without
    // a look at those, if the calls are data. Of two proofs it compares the types, which can name the parameters.
    // The type of an argument behind the structure can name them too, so the proofs among those are compared now.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool ParametersDoNotMatter(uint t, uint s, ulong proofs, ulong unread)
    {
        uint leftStart = base.ValueAt(t).B, rightStart = base.ValueAt(s).B;
        uint[] args = base.SpinePool;
        bool differs = false;
        for (; unread != 0 && !differs; unread &= unread - 1)
        {
            uint pos = (uint)BitOperations.TrailingZeroCount(unread);
            differs = args[leftStart + pos] != args[rightStart + pos];
        }
        if (!differs) return true;
        uint count = base.ValueAt(t).C;
        for (; proofs != 0; proofs &= proofs - 1)
        {
            uint pos = (uint)BitOperations.TrailingZeroCount(proofs);
            if (pos >= count) break;
            // Read again each time, for a comparison can move the pool.
            args = base.SpinePool;
            if (!IsDefEq(args[leftStart + pos], args[rightStart + pos])) return false;
        }
        return EqualBelow(t, s) == Verdict.Equal;
    }
#else
    private bool IsRigidFamily(uint head, uint arity)
    {
        ref readonly ValNode node = ref base.ValueAt(head);
        if (node.Kind != ValKind.NeuConst) return false;
        NameId name = new((int)node.A);
        return FindConstant(name) is { Kind: ConstantKind.Inductive } info
            && info.LevelParams.Length == base.LevelListLen[node.B]
            && ConstStaticallyNotProof(name, (int)arity);
    }
#endif

    private bool CompareStuck(uint tn, uint sn)
    {
#endif
#if DIESIS_V5
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode ntn = ref ValNodes.After(ref nodesBase, (nuint)tn);
        ref readonly ValNode nsn = ref ValNodes.After(ref nodesBase, (nuint)sn);
        if (ntn.Kind == ValKind.NeuApp && nsn.Kind == ValKind.NeuApp && ntn.C == nsn.C
            && IsDefEqApp(tn, sn))
            return true;
        return CompareAfterApp(tn, sn);
    }

    // Reduction can name one recursive result in two ways, as a call of the
    // definition and as the recursor call that definition stands for. Reducing
    // the recursor first loses the match, and the results below it differ in the
    // same way, down to the last constructor of the major premise. So take the
    // one unfolding first and see whether it is the other side as it stands.
    // Exactly one of the two heads is a recursor.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool UnfoldsToRecursor(uint call, uint recursor, ConstantInfo info, ConstantInfo recursorInfo)
    {
        if (info.Kind == ConstantKind.Recursor)
        {
            (call, recursor) = (recursor, call);
            (info, recursorInfo) = (recursorInfo, info);
        }
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode app = ref ValNodes.After(ref nodesBase, (nuint)call);
        ref readonly ValNode head = ref ValNodes.After(ref nodesBase, (nuint)app.A);
        if (!info.IsDeltaCandidate || !TakesLevels(info, in head)) return false;

        int applied = System.Threading.Volatile.Read(ref info.AppliedBelowBinders), binders = info.BindersAbove;
        if (applied == 0) applied = FindAppliedBelowBinders(info, out binders);
        if (applied != recursorInfo.Name.Value || (uint)binders > app.C) return false;

        uint delta = app.Memo.DeltaOrDomain;
        if (delta == 0) return UnfoldVisible(call, info, head.B, (int)app.B, (int)app.C) == recursor;
        return delta >= 2 && delta - 2 == recursor;
    }

    // Whether the value is a call of a definition whose body is an application of
    // the other constant, as GE.ge a b is LE.le b a. A recursor has a rule above.
    private bool WrittenWith(uint call, ConstantInfo info, ConstantInfo other)
    {
        // Mostly another constant stands there, which one number shows. The number is zero
        // until someone asks, and zero is also the name without parts, which gets no rule.
        int applied = System.Threading.Volatile.Read(ref info.AppliedBelowBinders), binders = info.BindersAbove;
        if (applied != other.Name.Value)
        {
            if (applied != 0 || info.Kind != ConstantKind.Definition) return false;
            applied = FindAppliedBelowBinders(info, out binders);
            if (applied != other.Name.Value) return false;
        }
        if (applied == 0 || info.Kind != ConstantKind.Definition || other.Kind == ConstantKind.Recursor) return false;
        ref readonly ValNode app = ref ValNodes.At(ref Table.First(in base.NodeUnits), (nuint)call);
        // With fewer arguments the call is still a function.
        return app.Kind == ValKind.NeuApp && (uint)binders <= Math.Min(app.C, MostBindersOfCall);
    }

    // The most binders that Call binds at once.
    private const uint MostBindersOfCall = 32;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int FindAppliedBelowBinders(ConstantInfo info, out int binders)
    {
        ExprId root = info.Value!.Value, body = root;
        for (binders = 0; TermAt(body).Tag == ExprKind.Lam; binders++) body = new ExprId(TermAt(body).B);
        int applied = -1;
        ref readonly Node node = ref TermAt(body);
        if (node.Tag == ExprKind.App)
        {
            ref readonly Node head = ref TermAt(new ExprId(node.C));
            if (head.Tag == ExprKind.Const) applied = (int)head.A;
        }
        // Scratch syntax expires on rollback, so nothing read from it is kept.
        if (root.Value < (uint)_a.ScratchStart)
        {
            info.BindersAbove = (ushort)Math.Min(binders, ushort.MaxValue);
            System.Threading.Volatile.Write(ref info.AppliedBelowBinders, applied);
        }
        return applied;
    }

    // One unfolding brings both sides to one head, with their arguments in the
    // same places. Following the other side through its record first, or
    // reducing this one in full, would leave that head. Only an equality is
    // final here, without one the ordinary path tries every rule.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool MeetsAfterOneStep(uint t, uint s, ConstantInfo leftInfo, ConstantInfo rightInfo, bool chainLeft)
    {
        bool left = !chainLeft && WrittenWith(t, leftInfo, rightInfo);
        uint call = left ? t : s, other = left ? s : t;
        ConstantInfo info = left ? leftInfo : rightInfo;
        ref readonly ValNode app = ref base.ValueAt(call);
        // Arithmetic comes before any unfolding. It has one operand or two, and
        // computes on closed values, or on all of them in eager mode.
        if (app.C <= 2 && (_eagerReduce || (!base.IsOpen(t) && !base.IsOpen(s)))) return false;
        // Two proofs are equal by their types, whatever their arguments cost.
        if (!ConstAppStaticallyNotProofWithInfo(info, in app)) return false;
        uint levels = base.ValueAt(app.A).B, delta = app.Memo.DeltaOrDomain;
        if (delta == 1 || !TakesLevels(info, levels)) return false;
        Burn();
        uint step = delta >= 2 ? delta - 2 : UnfoldVisible(call, info, levels, (int)app.B, (int)app.C);
        _followDepth++;
        try
        {
            return left ? IsDefEq(step, other) : IsDefEq(other, step);
        }
        finally
        {
            _followDepth--;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ConstantInfo? HeadConstant(uint head)
    {
        ref readonly ValNode n = ref base.ValueAt(head);
        return n.Kind == ValKind.NeuConst ? FindConstant(new NameId((int)n.A)) : null;
    }

    // Whether the rules after a failed argument comparison are sure to fail too.
    // Two full applications of one constructor with fields: eta would compare
    // the same parameters and fields again, and a unit-like type would have made
    // every field equal. Two inductive types: neither is a constructor, a
    // function or an inhabitant of a unit-like type. This only ever says no.
    private bool NoRuleAfterArguments(uint t, uint s)
    {
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode nt = ref ValNodes.After(ref nodesBase, (nuint)t);
        ref readonly ValNode ns = ref ValNodes.After(ref nodesBase, (nuint)s);
        ref readonly ValNode ht = ref ValNodes.After(ref nodesBase, (nuint)nt.A);
        ref readonly ValNode hs = ref ValNodes.After(ref nodesBase, (nuint)ns.A);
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
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ValKind kt = ValNodes.After(ref nodesBase, (nuint)tn).Kind;
        ValKind ks = ValNodes.After(ref nodesBase, (nuint)sn).Kind;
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

        ref readonly ValNode nt = ref base.ValueAt(t);
        ref readonly ValNode ns = ref base.ValueAt(s);
        ValKind kt = nt.Kind;
        ValKind ks = ns.Kind;

        if (kt == ValKind.Lam && ks == ValKind.Lam)
            return Decided(IsDefEqLam(t, s));

        if (IsForallKind(kt) && IsForallKind(ks))
            return Decided(IsDefEqForall(t, s));

        if (kt == ValKind.Sort && ks == ValKind.Sort)
            return Decided(_lv.Equiv(new LevelId((int)nt.A), new LevelId((int)ns.A), _levelStep));

        if ((kt is ValKind.LitNatSmall or ValKind.LitRef) && (ks is ValKind.LitNatSmall or ValKind.LitRef))
            return Verdict.Different; // Interned distinct literals are never equal.

        return Verdict.Unknown;
    }

#if DIESIS_V5
    // What the loop over two functions seldom needs. Its address goes to a
    // call, so the compiler leaves it in memory and out of the registers.
    private struct LamWords
    {
        internal uint LeftSub, RightSub, Depth;
    }

    // The domain of a binder below the first, or uint.MaxValue, which is no
    // value, if the two differ. Zero if equal without being asked for.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CompareInnerDomains(ExprId tDom, ExprId sDom, uint tEnv, uint sEnv, bool wanted, ref LamWords kept)
    {
        if (tDom == sDom
            && (kept.LeftSub == kept.RightSub || (TermAt(tDom).Flags & ExprTraits.HasLevelParam) == 0)
            && (tEnv == sEnv || EnvsAgreeOnExprSupport(tDom, tEnv, sEnv)))
            return wanted ? Eval(tDom, tEnv, kept.LeftSub) : 0u;
        uint dt = Eval(tDom, tEnv, kept.LeftSub);
        uint ds = Eval(sDom, sEnv, kept.RightSub);
        return dt == ds || IsDefEq(dt, ds) ? dt : uint.MaxValue;
    }

    private bool IsDefEqLam(uint t, uint s)
    {
        LamWords kept = default;
        kept.Depth = _depth;
        try
        {
            while (true)
            {
                if (t == s) return true;
                ref readonly ValNode nt = ref base.ValueAt(t);
                ref readonly ValNode ns = ref base.ValueAt(s);
                ExprId tExpr = new ExprId(nt.A);
                uint tEnv = nt.B;
                kept.LeftSub = nt.C;
                ExprId sExpr = new ExprId(ns.A);
                uint sEnv = ns.B;
                kept.RightSub = ns.C;

                bool first = true;
                while (true)
                {
                    ref readonly Node tn = ref TermAt(tExpr);
                    if (tExpr == sExpr
                        && (kept.LeftSub == kept.RightSub || (tn.Flags & ExprTraits.HasLevelParam) == 0)
                        && (tEnv == sEnv || EnvsAgreeOnExprSupport(tExpr, tEnv, sEnv)))
                        return true;

                    ref readonly Node sn = ref TermAt(sExpr);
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
                        if (tDom == sDom
                            && (kept.LeftSub == kept.RightSub || (TermAt(tDom).Flags & ExprTraits.HasLevelParam) == 0)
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
                        first = false;
                    }
                    else
                    {
                        dt = CompareInnerDomains(tDom, sDom, tEnv, sEnv, tUses | sUses, ref kept);
                        if (dt == uint.MaxValue) return false;
                    }

                    if (!tUses && !sUses)
                    {
                        tEnv = base.EnvPush(tEnv, ValueStore.DummyVal);
                        sEnv = base.EnvPush(sEnv, ValueStore.DummyVal);
                    }
                    else
                    {
                        uint loc = OpenLocal(dt);
                        tEnv = base.EnvPush(tEnv, tUses ? loc : ValueStore.DummyVal);
                        sEnv = base.EnvPush(sEnv, sUses ? loc : ValueStore.DummyVal);
                    }

                    tExpr = tBody;
                    sExpr = sBody;
                }

                t = Eval(tExpr, tEnv, kept.LeftSub);
                s = Eval(sExpr, sEnv, kept.RightSub);
                if (t == s) return true;
                if (base.ValueAt(t).Kind != ValKind.Lam || base.ValueAt(s).Kind != ValKind.Lam)
                    return IsDefEq(t, s);
            }
        }
        finally
        {
            _depth = kept.Depth;
        }
    }
#else
    private bool IsDefEqLam(uint t, uint s)
    {
        uint savedDepth = _depth;
        try
        {
            while (true)
            {
                if (t == s) return true;
                ref readonly ValNode nt = ref base.ValueAt(t);
                ref readonly ValNode ns = ref base.ValueAt(s);
                ExprId tExpr = new ExprId(nt.A);
                uint tEnv = nt.B;
                uint tSub = nt.C;
                ExprId sExpr = new ExprId(ns.A);
                uint sEnv = ns.B;
                uint sSub = ns.C;

                bool first = true;
                while (true)
                {
                    ref readonly Node tn = ref TermAt(tExpr);
                    if (tExpr == sExpr && tSub == sSub && EnvsAgreeOnExprSupport(tExpr, tEnv, sEnv))
                        return true;

                    ref readonly Node sn = ref TermAt(sExpr);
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
                        dt = ForceLamDomain(t);
                        uint ds = ForceLamDomain(s);
                        if (dt != ds && !IsDefEq(dt, ds)) return false;
                        first = false;
                    }
                    else
                    {
                        if (tDom == sDom && tSub == sSub && EnvsAgreeOnExprSupport(tDom, tEnv, sEnv))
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
                        tEnv = base.EnvPush(tEnv, ValueStore.DummyVal);
                        sEnv = base.EnvPush(sEnv, ValueStore.DummyVal);
                    }
                    else
                    {
                        uint loc = OpenLocal(dt);
                        tEnv = base.EnvPush(tEnv, tUses ? loc : ValueStore.DummyVal);
                        sEnv = base.EnvPush(sEnv, sUses ? loc : ValueStore.DummyVal);
                    }

                    tExpr = tBody;
                    sExpr = sBody;
                }

                t = Eval(tExpr, tEnv, tSub);
                s = Eval(sExpr, sEnv, sSub);
                if (t == s) return true;
                if (base.ValueAt(t).Kind != ValKind.Lam || base.ValueAt(s).Kind != ValKind.Lam)
                    return IsDefEq(t, s);
            }
        }
        finally
        {
            _depth = savedDepth;
        }
    }
#endif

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

    // Mostly the cursor is still on syntax that shows its next binder.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool PiReady(ref PiCursor c)
    {
        if (c.Mode == PiMode.Value) return IsForallKind(base.ValueAt(c.Val).Kind);
        return TermAt(c.Expr).Tag == (c.Mode == PiMode.Evaluate ? ExprKind.ForallE : ExprKind.Lam) || PiReadyAtEnd(ref c);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool PiReadyAtEnd(ref PiCursor c)
    {
        if (c.Mode == PiMode.Evaluate)
        {
            c.Val = Eval(c.Expr, c.Env, c.Sub);
            c.Mode = PiMode.Value;
        }
        else if (c.Mode == PiMode.Infer)
        {
            c.Val = Infer(c.Expr, c.Env, c.Sub, checkMode: false);
            c.Mode = PiMode.Value;
        }

        return IsForallKind(base.ValueAt(c.Val).Kind);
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
        return _a.UsesBVar0(new ExprId(TermAt(c.Expr).B));
    }

    [MethodImpl(NativeCode.Inline)]
    private void PiNext(ref PiCursor c, uint bound)
    {
        if (c.Mode == PiMode.Value)
        {
            ref readonly ValNode n = ref base.ValueAt(c.Val);
            if (n.Kind == ValKind.ForallConst)
            {
                c.Val = n.B;
                return;
            }

            c.Expr = new ExprId(n.A);
            c.Env = base.EnvPush(n.B, bound);
            c.Sub = n.C;
            c.Mode = n.Kind == ValKind.Forall ? PiMode.Evaluate : PiMode.Infer;
            return;
        }

        c.Expr = new ExprId(TermAt(c.Expr).B);
        c.Env = base.EnvPush(c.Env, bound);
    }

    // The local of the two bodies has the domain of the first side. A body whose type is found reads that type, so the
    // second gets the domain that is written on its own side.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void PiNextWithWrittenType(ref PiCursor c, uint bound)
    {
        uint domain = c.Mode == PiMode.Value ? ForallDomain(c.Val) : Eval(new ExprId(TermAt(c.Expr).A), c.Env, c.Sub);
        if (c.Mode == PiMode.Value)
        {
            ValNode n = base.ValueAt(c.Val);
            if (n.Kind == ValKind.ForallLam)
            {
                (c.Expr, bound) = WithWrittenType(domain, bound, new ExprId(n.A), check: false);
                c.Env = base.EnvPush(n.B, bound);
                c.Sub = n.C;
                c.Mode = PiMode.Infer;
                return;
            }
        }
        else if (c.Mode == PiMode.Infer)
        {
            (c.Expr, bound) = WithWrittenType(domain, bound, new ExprId(TermAt(c.Expr).B), check: false);
            c.Env = base.EnvPush(c.Env, bound);
            return;
        }

        PiNext(ref c, bound);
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
                    && (a.Sub == b.Sub || (TermAt(a.Expr).Flags & ExprTraits.HasLevelParam) == 0)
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
                    ref readonly Node an = ref TermAt(a.Expr);
                    ref readonly Node bn = ref TermAt(b.Expr);
                    ExprId aDom = new ExprId(an.A);
                    ExprId bDom = new ExprId(bn.A);
                    if (a.Mode == b.Mode && aDom == bDom && an.B == bn.B
                        && (a.Sub == b.Sub || (an.Flags & ExprTraits.HasLevelParam) == 0)
                        && EnvsAgreeOnExprSupport(a.Expr, a.Env, b.Env))
                        return true;
                    if (aDom == bDom
                        && (a.Sub == b.Sub || (TermAt(aDom).Flags & ExprTraits.HasLevelParam) == 0)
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
                    dt = a.Mode == PiMode.Value ? ForallDomain(a.Val) : Eval(new ExprId(TermAt(a.Expr).A), a.Env, a.Sub);
                    uint ds = b.Mode == PiMode.Value ? ForallDomain(b.Val) : Eval(new ExprId(TermAt(b.Expr).A), b.Env, b.Sub);
                    if (dt != ds && !IsDefEq(dt, ds)) return false;
                }

                if (!aUses && !bUses)
                {
                    PiNext(ref a, ValueStore.DummyVal);
                    PiNext(ref b, ValueStore.DummyVal);
                }
                else
                {
                    uint loc = OpenLocal(dt);
                    if (TypesNeedNotChain)
                    {
                        PiNext(ref a, aUses ? loc : ValueStore.DummyVal);
                        PiNextWithWrittenType(ref b, bUses ? loc : ValueStore.DummyVal);
                        continue;
                    }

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

                if (!IsForallKind(base.ValueAt(t).Kind) || !IsForallKind(base.ValueAt(s).Kind))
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

    // Two proofs are equal by their types, whatever they reduce to. A recursor from a proof into data can
    // compute with the one and be stuck with the other. Data computed by it, `f p` and `f q`, are then equal by
    // their arguments, and a recursor applied to these can again compute on one side only. Lean lets both sides
    // compute before it looks at the arguments of a recursor, and refuses. So this is set whenever an equality rests on
    // two proofs. Such an equality answers its own question, now and later. It does not make two calls
    // of a recursor equal before they have computed, and no shortcut for terms that contain the two reads it.
    // With the rules of 4.37 this is never set: a proof below a recursor stays as it is written there, also as a call that is not
    // reduced, and here it is reduced, so some equations that Lean accepts are found by their arguments alone. Those of 4.38 have no
    // such recursor.
    private bool _restsOnProofs;

    private void SkipProofArgument()
    {
        _owner.ProofArgumentsNotCompared++;
        if (!LeanProfile.ProofMajorsAsWritten) _restsOnProofs = true;
    }

    /// <summary>Whether the arguments alone show that two calls of a recursor, or of a function read from a record, are equal.</summary>
#if DIESIS_V5
    private bool EqualBeforeComputing(uint t, uint s, int firstDiff = 0)
#else
    private bool EqualBeforeComputing(uint t, uint s)
#endif
    {
        bool outer = _restsOnProofs;
        _restsOnProofs = false;
#if DIESIS_V5
        bool equal = ArgumentsEqualWithinSteps(t, s, null, firstDiff) && !_restsOnProofs;
#else
        bool equal = ArgumentsEqualWithinSteps(t, s) && !_restsOnProofs;
#endif
        _restsOnProofs = outer;
        return equal;
    }

#if !DIESIS_V5
    // Whether the value is a call of a definition or a bare projection. Lean too looks at what is inside these first.
    private bool Unfolds(uint t)
    {
        ref readonly ValNode n = ref base.ValueAt(t);
        return n.Kind == ValKind.NeuProj || DeltaTarget(t) is not null;
    }

#endif
    private bool SameDefinitionApplied(uint t, uint s)
    {
        ref readonly ValNode nt = ref base.ValueAt(t);
        ref readonly ValNode ns = ref base.ValueAt(s);
        if (nt.Kind == ValKind.NeuProj && ns.Kind == ValKind.NeuProj)
            return nt.A == ns.A && nt.B == ns.B;
        if (nt.Kind != ValKind.NeuApp || ns.Kind != ValKind.NeuApp || nt.C != ns.C)
            return false;

        if (nt.A == ns.A)
        {
            ref readonly ValNode hn = ref base.ValueAt(nt.A);
            if (hn.Kind == ValKind.NeuProj) return true;
            if (hn.Kind != ValKind.NeuConst) return false;
            ConstantInfo? info = FindConstant(new NameId((int)hn.A));
            if (info is null) return false;
            if (info.IsDeltaCandidate)
                return base.LevelListLen[hn.B] == info.LevelParams.Length;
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

        ref readonly ValNode ht = ref base.ValueAt(nt.A);
        ref readonly ValNode hs = ref base.ValueAt(ns.A);
        return ht.Kind == ValKind.NeuProj && hs.Kind == ValKind.NeuProj
            && ht.A == hs.A && ht.B == hs.B;
    }

#if DIESIS_V5
    // The first position before the last where two different constants or applications appear, or -1.
    // Families can clash only from there on, and mostly there is no such position.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int FirstOtherConstants(uint t, uint s, int start)
    {
        ref NodeUnit nodes = ref Table.Before(in base.NodeUnits);
        ref uint pool = ref Table.First(in base.SpinePool);
        ref readonly ValNode left = ref ValNodes.After(ref nodes, (nuint)t);
        ref uint x = ref Unsafe.Add(ref pool, (nuint)left.B);
        ref uint y = ref Unsafe.Add(ref pool, (nuint)ValNodes.After(ref nodes, (nuint)s).B);
        for (nint i = start, last = (nint)left.C - 1; i < last; i++)
        {
            uint a = Unsafe.Add(ref x, i), b = Unsafe.Add(ref y, i);
            if (a == b) continue;
            ref readonly ValNode na = ref ValNodes.After(ref nodes, (nuint)a);
            ref readonly ValNode nb = ref ValNodes.After(ref nodes, (nuint)b);
            if ((na.Kind is ValKind.NeuApp or ValKind.NeuConst)
                && (nb.Kind is ValKind.NeuApp or ValKind.NeuConst)
                && (na.Kind != nb.Kind || na.A != nb.A))
                return (int)i;
        }
        return -1;
    }

    /// <summary>
    /// Whether two arguments at one position are different inductive types (bare or applied),
    /// such as the two carriers of <c>toAddMonoid (A := Submodule R M) S</c> and
    /// <c>toAddMonoid (A := AddSubgroup M) S'</c>, or <c>Nat</c> and <c>Fin n</c>. Neither side can
    /// reduce, neither is a proof and neither has a structure or function type with an eta rule
    /// that could join them, so comparing the pair always fails. Finding it first avoids comparing
    /// the arguments after it, which is often costly because they have different types.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool FamiliesClash(uint t, uint s, int start)
    {
        // Nothing here allocates a value, so both references stay current. The two
        // applications have the same arity and every index below stays within it.
        ref NodeUnit nodes = ref Table.Before(in base.NodeUnits);
        ref uint pool = ref Table.First(in base.SpinePool);
        ref readonly ValNode left = ref ValNodes.After(ref nodes, (nuint)t);
        ref uint x = ref Unsafe.Add(ref pool, (nuint)left.B);
        ref uint y = ref Unsafe.Add(ref pool, (nuint)ValNodes.After(ref nodes, (nuint)s).B);
        // The last pair has nothing after it to save.
        uint last = left.C - 1;
        for (uint i = (uint)start; i < last; i++)
        {
            uint a = Unsafe.Add(ref x, (nuint)i), b = Unsafe.Add(ref y, (nuint)i);
            if (a == b) continue;
            ref readonly ValNode na = ref ValNodes.After(ref nodes, (nuint)a);
            ref readonly ValNode nb = ref ValNodes.After(ref nodes, (nuint)b);
            uint ca, cb;
            if (na.Kind == ValKind.NeuConst) ca = na.A;
            else if (na.Kind == ValKind.NeuApp)
            {
                ref readonly ValNode ha = ref ValNodes.After(ref nodes, (nuint)na.A);
                if (ha.Kind != ValKind.NeuConst) continue;
                ca = ha.A;
            }
            else continue;
            if (nb.Kind == ValKind.NeuConst) cb = nb.A;
            else if (nb.Kind == ValKind.NeuApp)
            {
                ref readonly ValNode hb = ref ValNodes.After(ref nodes, (nuint)nb.A);
                if (hb.Kind != ValKind.NeuConst) continue;
                cb = hb.A;
            }
            else continue;
            // One inductive type at two universe lists is left to the ordinary comparison.
            if (ca != cb
                && FindConstant(new NameId((int)ca)) is { Kind: ConstantKind.Inductive }
                && FindConstant(new NameId((int)cb)) is { Kind: ConstantKind.Inductive })
                return true;
        }

        return false;
    }
#endif

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool ArgumentsClash(uint t, uint s, ConstantInfo? definition, int start)
    {
        if (definition is null || FirstOtherConstants(t, s, start) is not (>= 0 and int from) || !FamiliesClash(t, s, from)) return false;
        // Record it as any other failure, so unfolding does not try the arguments again.
        _owner.SameHeadArgumentChecks++;
        base.PutArgFail(t, s);
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool ArgumentsEqualWithinSteps(uint t, uint s, ConstantInfo? definition, int start = 0)
#else
    private bool ArgumentsEqualWithinSteps(uint t, uint s)
#endif
    {
#if DIESIS_V5
        // A pair that failed is remembered itself, and is seldom met here again. Only what is
        // not remembered, in eager mode or after reading something absent, needs this question.
        if ((_eagerReduce || _absentMet) && base.HasArgFail(t, s)) return false;

#else
        if (base.HasArgFail(t, s)) return false;

#endif
#if DIESIS_V5
        // The outermost attempt needs a frame of its own kind, so it is told apart here, before there is any.
        return _earlyDeadline == long.MaxValue ? TryEarlyArguments(t, s, definition, start) : NestedArgumentsEqual(t, s, definition, start);
    }

    private bool NestedArgumentsEqual(uint t, uint s, ConstantInfo? definition, int start)
    {
        if (ArgumentsClash(t, s, definition, start)) return false;
        _owner.SameHeadArgumentChecks++;
        if (definition is null ? IsDefEqArgs(t, s)
            : CompareDefinitionSpines(t, s, definition, start))
        {
            _owner.SameHeadArgumentsEqual++;
            return true;
        }
        base.PutArgFail(t, s);
        return false;
    }

    // Nested argument comparisons already share an active deadline.
    // Only the outermost attempt needs the exception-handling frame.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryEarlyArguments(uint t, uint s, ConstantInfo? definition, int start)
    {
        if (ArgumentsClash(t, s, definition, start)) return false;
#else
        if (_earlyDeadline != long.MaxValue)
        {
            _owner.SameHeadArgumentChecks++;
            if (IsDefEqArgs(t, s))
            {
                _owner.SameHeadArgumentsEqual++;
                return true;
            }
            base.PutArgFail(t, s);
            return false;
        }

#endif
        long left = _owner.EarlyArgumentSteps - _earlyStepsSpent;
        if (left <= 0) return false;
#if DIESIS_V5
        left = Math.Min(left, TrialSteps);
#endif

        _owner.SameHeadArgumentChecks++;
        long startFuel = _fuelBurned;
#if DIESIS_V5
        BeginTrial(startFuel > long.MaxValue - left ? long.MaxValue - 1 : startFuel + left);
#else
        _earlyDeadline = startFuel > long.MaxValue - left ? long.MaxValue - 1 : startFuel + left;
#endif

        bool equal;
        bool finished = true;
        int latestRead = _subtreeMaxOrder;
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
            ResumeAfterException(latestRead);
            _owner.SameHeadArgumentsAbandoned++;
            equal = false;
            finished = false;
        }
        finally
        {
            _earlyDeadline = long.MaxValue;
        }

        if (equal)
        {
            _owner.SameHeadArgumentsEqual++;
            return true;
        }

        _earlyStepsSpent += _fuelBurned - startFuel;
        if (finished) base.PutArgFail(t, s);
        return false;
    }

    private bool IsDefEqArgs(uint t, uint s)
    {
        ref readonly ValNode nt = ref base.ValueAt(t);
        ref readonly ValNode ns = ref base.ValueAt(s);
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
            ref readonly ValNode ht = ref base.ValueAt(headT);
            ref readonly ValNode hs = ref base.ValueAt(headS);
            if (ht.Kind == ValKind.NeuProj && hs.Kind == ValKind.NeuProj)
            {
                if (ht.A != hs.A || ht.B != hs.B) return false;
                if (ht.C != hs.C && !IsDefEq(ht.C, hs.C)) return false;
            }
        }

        ulong mask = 0;
        if (_proofArgumentsMasked)
        {
            ref readonly ValNode ht = ref base.ValueAt(headT);
            ref readonly ValNode hs = ref base.ValueAt(headS);
            if (ht.Kind == ValKind.NeuConst && hs.Kind == ValKind.NeuConst && ht.A == hs.A)
                mask = ProofArgumentMaskOf(new NameId((int)ht.A));
        }

        // Compare from last argument to first, matching Diesis/Lean order.
        for (int i = len - 1; i >= 0; i--)
        {
            uint ta = base.SpinePool[tStart + i];
            uint sa = base.SpinePool[sStart + i];
            if (ta == sa) continue;
            if ((uint)i < 64 && ((mask >> i) & 1UL) != 0)
                SkipProofArgument();
            else if (!IsDefEq(ta, sa))
                return false;
        }
        return true;
    }

    // ---- proof irrelevance -----------------------------------------------

#if DIESIS_V5
    // The answer for two terms that come to one value below, by steps past the terms as they stand. Of
    // two proofs Lean compares the types before it unfolds anything, and that is final: they can fail to
    // be found equal although the proofs reduce to one. Unknown leaves the pair to the ordinary path, for
    // the rules of 4.36 compare the types only after the first steps of reduction.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private Verdict EqualBelow(uint t, uint s) => TypesNeedNotChain ? EqualByTypes(t, s) : Verdict.Equal;

    // With the types compared first, that answer always settles the pair.
    private static bool Settles(Verdict verdict) => LeanProfile.EarlyProofIrrelevance || verdict != Verdict.Unknown;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private Verdict EqualByTypes(uint t, uint s)
    {
        if (StaticallyNotProof(t) || StaticallyNotProof(s)) return Verdict.Equal;
        uint left, right;
        try { left = TypeOf(t); right = TypeOf(s); }
        catch (TypeCheckException) { ResumeAfterFailure(); return Verdict.Equal; }
        // Mostly the two have one type, and then it does not matter whether that is a proposition.
        if (left == right || !IsPropVal(left)) return Verdict.Equal;
        _owner.ProofIrrelevanceChecks++;
        return LeanProfile.EarlyProofIrrelevance ? Decided(IsDefEq(left, right)) : Verdict.Unknown;
    }

#endif
    private Verdict IsDefEqProofIrrelevant(uint t, uint s)
    {
#if DIESIS_V5
        if (StaticallyNotProof(t) || StaticallyNotProof(s)) return Verdict.Unknown;
        return CompareProofTypes(t, s);
    }

    private Verdict CompareProofTypes(uint t, uint s)
    {
#else
        if (StaticallyNotProof(t) || StaticallyNotProof(s))
            return Verdict.Unknown;
#endif
#if DIESIS_V5
        uint tc = base.ValueAt(t).Memo.Type;
        if (tc != 0 && TypeValIsStaticallyNotProp(tc)) return Verdict.Unknown;
        uint sc = base.ValueAt(s).Memo.Type;
        if (sc != 0 && TypeValIsStaticallyNotProp(sc)) return Verdict.Unknown;
#endif

        _owner.ProofIrrelevanceChecks++;

        uint tType;
#if DIESIS_V5
        if (tc != 0)
            tType = tc; // Already checked above.
        else
        {
            try { tType = TypeOf(t); }
            catch (TypeCheckException) { ResumeAfterFailure(); return Verdict.Unknown; }
            if (TypeValIsStaticallyNotProp(tType)) return Verdict.Unknown;
        }
#else
        try { tType = TypeOf(t); }
        catch (TypeCheckException) { ResumeAfterFailure(); return Verdict.Unknown; }
#endif
        if (!IsPropVal(tType)) return Verdict.Unknown;

        uint sType;
#if DIESIS_V5
        if (sc != 0)
            sType = sc;
        else
#endif
        try { sType = TypeOf(s); }
        catch (TypeCheckException) { ResumeAfterFailure(); return Verdict.Unknown; }

        if (!IsDefEq(tType, sType)) return Verdict.Different;
        if (!LeanProfile.ProofMajorsAsWritten) _restsOnProofs = true;
        return Verdict.Equal;
    }

    // ---- projection chains -----------------------------------------------

#if DIESIS_V5
    // Whether the value is a projection, or a call of a definition that only
    // projects. Most values are answered here. The declaration found is kept.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool StartsChain(uint val, ref ConstantInfo? info)
    {
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode n = ref ValNodes.After(ref nodesBase, (nuint)val);
        if (n.Kind != ValKind.NeuApp) return n.Kind == ValKind.NeuProj;
        ref readonly ValNode head = ref ValNodes.After(ref nodesBase, (nuint)n.A);
        if (head.Kind != ValKind.NeuConst) return head.Kind == ValKind.NeuProj;
        if (info is null)
        {
            NameId name = new((int)head.A);
            if (!IsPlain(name, out info) && (info = FindGuarded(name)) is null) return false;
        }
        // What is not a definition projects nothing, so its arity here is zero.
        return (uint)ProjectionOf(info).Arity - 1 < n.C;
    }

    // Whether the value is a call of a definition that projects one argument.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool OnlyProjects(uint val, ConstantInfo info)
    {
        ref readonly ValNode n = ref ValNodes.At(ref Table.First(in base.NodeUnits), (nuint)val);
        if (n.Kind != ValKind.NeuApp) return false;
        int arity = ProjectionOf(info).Arity;
        return arity != 0 && (uint)arity <= n.C;
    }

    // Following nests a comparison where the ordinary path loops. Past this
    // depth only the ordinary path runs, so the extra stack stays constant.
    private const int FollowLimit = 32;
    private int _followDepth;

    // Equal if both chains end at equal values, Different if the ends do not
    // show it, and Unknown if there was nothing to follow. Reading a record can
    // cost more than the ordinary path needs, so this shares the step allowance
    // of an early argument check and gives up when that runs out.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private Verdict CompareChainEnds(uint t, uint s, bool leftChain, bool rightChain, ConstantInfo? leftInfo, ConstantInfo? rightInfo)
    {
        if (_earlyDeadline != long.MaxValue) return CompareChainEndsCore(t, s, leftChain, rightChain, leftInfo, rightInfo);

        long left = _owner.EarlyArgumentSteps - _earlyStepsSpent;
        if (left <= 0) return Verdict.Different;
        left = Math.Min(left, TrialSteps);
        long startFuel = _fuelBurned;
        BeginTrial(startFuel > long.MaxValue - left ? long.MaxValue - 1 : startFuel + left);
        int latestRead = _subtreeMaxOrder;
        Verdict met;
        try
        {
            met = CompareChainEndsCore(t, s, leftChain, rightChain, leftInfo, rightInfo);
        }
        catch (EarlyAbandoned)
        {
            ResumeAfterException(latestRead);
            met = Verdict.Different;
        }
        finally
        {
            _earlyDeadline = long.MaxValue;
        }
        if (met != Verdict.Equal) _earlyStepsSpent += _fuelBurned - startFuel;
        return met;
    }

    [MethodImpl(NativeCode.Inline)]
    private Verdict CompareChainEndsCore(uint t, uint s, bool leftChain, bool rightChain, ConstantInfo? leftInfo, ConstantInfo? rightInfo)
    {
        // A chain that comes to the other side as it stands needs no further step.
        uint a = leftChain ? FollowUntil(t, leftInfo, s, s) : t;
        if (a == s) return Verdict.Equal;
        uint b = rightChain ? FollowUntil(s, rightInfo, t, a) : s;
        if (a == b || b == t) return Verdict.Equal;
        if (a == t && b == s) return Verdict.Unknown;
        _followDepth++;
        try
        {
            return IsDefEq(a, b) ? Verdict.Equal : Verdict.Different;
        }
        finally
        {
            _followDepth--;
        }
    }

    // Where a chain of projections ends that starts with one field of a record
    // and passes its other arguments on unchanged. Many calls differ only in
    // those arguments. The key is exact. Value ids last for a generation of
    // the main store, and a scratch store does not come here. An entry is a
    // reduct of the field once it has at least Needs arguments.
    private struct ChainEnd
    {
        internal uint Source, Field, Generation, Value, Needs;
        internal NameId Structure;
    }

    private readonly ChainEnd[] _chainEnds;

    [MethodImpl(NativeCode.Inline)]
    private bool TryChainEnd(uint source, NameId structure, uint field, int rest, out uint end)
    {
        ref ChainEnd slot = ref Table.AtField(in _chainEnds, (nint)(BitOperations.Crc32C(source, field) & _chainEndMask));
        if (slot.Source == source && slot.Field == field && slot.Generation == _generation && slot.Structure == structure)
        {
            end = slot.Value;
            return slot.Needs <= (uint)rest;
        }
        end = FindChainEnd(source, structure, field, rest, out uint needs);
        if (!_absentRead)
        {
            // The reads above can have filled the place in between.
            slot.Source = source;
            slot.Field = field;
            slot.Generation = _generation;
            slot.Value = end;
            slot.Needs = needs;
            slot.Structure = structure;
        }
        return true;
    }

    private uint FindChainEnd(uint source, NameId structure, uint field, int rest, out uint needs)
    {
        needs = 0;
        while (true)
        {
            if (!ReadField(source, structure, field, out uint value))
                value = base.MkProj(structure, field, source);
            while (true)
            {
                ref readonly ValNode n = ref base.ValueAt(value);
                if (n.Kind == ValKind.Lam)
                {
                    if (!TryPassedOn(value, rest, out uint inner, out uint binders)) return value;
                    needs = Math.Max(needs, binders);
                    value = inner;
                    continue;
                }
                if (n.Kind == ValKind.NeuProj || (n.Kind == ValKind.NeuApp && base.ValueAt(n.A).Kind == ValKind.NeuProj))
                {
                    uint read = WhnfCore(value, cheapProj: false);
                    if (read == value) return value;
                    value = read;
                    continue;
                }
                break;
            }

            ref readonly ValNode call = ref base.ValueAt(value);
            if (call.Kind != ValKind.NeuApp) return value;
            ref readonly ValNode head = ref base.ValueAt(call.A);
            if (head.Kind != ValKind.NeuConst) return value;
            NameId name = new((int)head.A);
            if (!IsPlain(name, out ConstantInfo? info) && (info = FindTaking(name, head.B)) is null) return value;
            if (!info.IsDeltaCandidate) return value;
            ProjectionCode code = ProjectionOf(info);
            // With fewer arguments the function is not a projection yet, with more it is one of a chain already followed.
            if (code.Arity == 0 || (uint)code.Arity != call.C) return value;
            Burn();
            source = base.SpinePool[call.B + (uint)code.Source];
            structure = code.Structure;
            field = code.Field;
        }
    }

    // A function fun x1 .. xk => g x1 .. xk whose g reads none of the xi is g
    // as soon as it has k arguments, by k steps of beta.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryPassedOn(uint function, int rest, out uint inner, out uint binders)
    {
        inner = 0;
        binders = 0;
        ref readonly ValNode lam = ref base.ValueAt(function);
        ExprId body = new(lam.A);
        while (TermAt(body).Tag == ExprKind.Lam)
        {
            body = new ExprId(TermAt(body).B);
            binders++;
        }
        if (binders > (uint)rest || binders > 16) return false;
        for (uint i = 0; i < binders; i++)
        {
            ref readonly Node app = ref TermAt(body);
            if (app.Tag != ExprKind.App) return false;
            ref readonly Node arg = ref TermAt(new ExprId(app.B));
            if (arg.Tag != ExprKind.BVar || arg.A != i) return false;
            body = new ExprId(app.A);
        }
        uint env = lam.B, sub = lam.C;
        if (_a.IsClosed(body)) env = ValueStore.EmptyEnv;
        else
        {
            uint support = _a.SupportMask(body);
            if ((support & (ExprArena.SupportWideBit | ((1u << (int)binders) - 1))) != 0) return false;
            for (uint i = 0; i < binders; i++) env = base.EnvPush(env, ValueStore.DummyVal);
        }
        Burn();
        inner = Eval(body, env, sub);
        return true;
    }

    // The value after every leading projection has been read, whether it is
    // written as one or as a call of a definition that only projects. No other
    // definition at the head is unfolded.
    private uint FollowProjections(uint val, ConstantInfo? info)
        => FollowUntil(val, info, ValueStore.DummyVal, ValueStore.DummyVal);

    // The same, but a chain that comes to one of the two values ends there. It
    // is a reduct like any other, and a comparison with it needs no further one.
    private uint FollowUntil(uint val, ConstantInfo? info, uint wanted, uint other)
    {
        uint first = val;
        while (true)
        {
            ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
            ref readonly ValNode n = ref ValNodes.After(ref nodesBase, (nuint)val);
            if (val == wanted || val == other) break;
            if (n.Kind != ValKind.NeuApp)
            {
                if (n.Kind != ValKind.NeuProj) break;
                goto Read;
            }
            ref readonly ValNode head = ref ValNodes.After(ref nodesBase, (nuint)n.A);
            if (head.Kind != ValKind.NeuConst)
            {
                if (head.Kind != ValKind.NeuProj) break;
                goto Read;
            }
            if (info is null)
            {
                NameId name = new((int)head.A);
                if (!IsPlain(name, out info) && (info = FindTaking(name, head.B)) is null) break;
            }
            else if (!TakesLevels(info, in head)) break;
            int start = (int)n.B, rest = (int)n.C;
            ProjectionCode code = ProjectionOf(info);
            int arity = code.Arity;
            // Zero for all that is not a definition which only projects.
            if ((uint)arity - 1 >= (uint)rest) break;
            info = null;
            uint known = n.Memo.DeltaOrDomain;
            if (known >= 2)
            {
                val = known - 2;
                continue;
            }
            Burn();
            uint source = base.SpinePool[start + code.Source];
            NameId structure = code.Structure;
            uint index = code.Field;
            start += arity;
            rest -= arity;
            if (rest != 0 && _scratchDepth == 0 && TryChainEnd(source, structure, index, rest, out uint end))
            {
                val = ApplySpineFromPool(end, start, rest);
                // The end of a chain that is stuck at a projection stays stuck under arguments.
                ref readonly ValNode en = ref base.ValueAt(end);
                if (en.Kind == ValKind.NeuProj || (en.Kind == ValKind.NeuApp && base.ValueAt(en.A).Kind == ValKind.NeuProj)) break;
                continue;
            }
            if (!ReadField(source, structure, index, out uint field))
                field = base.MkProj(structure, index, source);
            val = rest == 0 ? field : ApplySpineFromPool(field, start, rest);
            continue;

        Read:
            uint read = WhnfCore(val, cheapProj: false);
            if (read == val) break;
            val = read;
            info = null;
        }
        // Every reader of this memo may continue from any later reduct. Only the
        // unfolding loop needs the single step, and it takes that step afresh.
        if (val != first && !_absentRead && base.ValueAt(first).Kind == ValKind.NeuApp
            && base.ValueAt(base.Nodes[first].A).Kind == ValKind.NeuConst)
            base.ValueAt(first).Memo.DeltaOrDomain = val + 2;
        return val;
    }
#endif

    // ---- lazy delta reduction --------------------------------------------

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool MayBeNatOffset(in ValNode n)
        => n.Kind is ValKind.LitNatSmall or ValKind.LitRef or ValKind.NeuConst
            || (n.Kind == ValKind.NeuApp && n.C == 1);

    // How far one trial goes that the rules do not ask for: comparing the
    // arguments before anything is unfolded, or the ends of two chains. One that
    // takes longer has mostly run into a computation, thousands of calls deep.
    private const long TrialSteps = 4096;

    // Two routes can decide a comparison, and either can be endlessly longer than
    // the other. So the route that goes first in Lean's order gets a few steps, then
    // the other one gets a limited number, and then the first runs to its end. Only an
    // equality counts before that, so every answer is still found that was found in
    // Lean's order. What the trials cost in vain comes out of the declaration's
    // allowance for early comparisons. Once that is used up, Lean's order is all.
    private const long FirstRouteSteps = 1024, OtherRouteSteps = 32_768;

    // The same for a comparison met on the other route. There can be one for each
    // definition of a chain, and all of them have to fit into that route's steps.
    private const long InnerRouteSteps = 64;

    // Leaving a trial unwinds the stack, which takes about as long as this many steps.
    private const long UnwindSteps = 4096;

    // In place of the value of an operation: the two sides are equal without it.
    private const uint Met = uint.MaxValue;

    private enum Route : byte { Arguments, Unfoldings, Arithmetic, WithoutArithmetic, Reduct }

    // Runs one route for at most so many steps. False if it was given up, and then
    // nothing is known. A trial inside another ends the outer one when that is out
    // of steps. Any other exception is an answer about the whole check and passes.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool RunLimited(Route route, long steps, uint val, uint t, uint s, ConstantInfo? dt, ConstantInfo? ds, out uint result)
    {
        long outer = _earlyDeadline, start = _fuelBurned, spent = _earlyStepsSpent;
        bool counted = outer == long.MaxValue;
        int latestRead = _subtreeMaxOrder;
        bool useful = false, onOther = _onOtherRoute;
        result = 0;
        if (route is Route.Unfoldings or Route.WithoutArithmetic) _onOtherRoute = true;
        _earlyDeadline = Math.Min(outer, start > long.MaxValue - 1 - steps ? long.MaxValue - 1 : start + steps);
        try
        {
            result = RunRoute(route, val, t, s, dt, ds);
            // Lean's order needs the first route to its end in any case.
            useful = result != 0 || route is Route.Arguments or Route.Arithmetic;
            return true;
        }
        catch (EarlyAbandoned) when (_fuelBurned <= outer)
        {
            ResumeAfterException(latestRead);
            _earlyStepsSpent += UnwindSteps;
            return false;
        }
        finally
        {
            _earlyDeadline = outer;
            _onOtherRoute = onOther;
            // Trials given up inside one that found the answer were on the way to it.
            if (useful) _earlyStepsSpent = spent;
            else if (counted) _earlyStepsSpent += _fuelBurned - start;
        }
    }

    // Zero if the route shows nothing, Met if the sides are equal, or the value of
    // the operation plus one.
    private uint RunRoute(Route route, uint val, uint t, uint s, ConstantInfo? dt, ConstantInfo? ds)
    {
        switch (route)
        {
            case Route.Arguments:
                return IsDefEqArgs(t, s) ? Met : 0;
            case Route.Unfoldings:
                Verdict sums = CompareNatSums(t, s, dt!);
                if (sums != Verdict.Unknown) return sums == Verdict.Equal ? Met : 0;
                uint a = UnfoldAndCheapWhnf(t, dt!, s, allowMultiAbbrev: false, out ConstantInfo? da);
                if (a == s) return Met;
                uint b = UnfoldAndCheapWhnf(s, ds!, a, allowMultiAbbrev: false, out ConstantInfo? db);
                if (a == b) return Met;
                if (a == t && b == s) return 0;
                // One definition again: its arguments get no more steps than those before.
                if (da is not null && ReferenceEquals(da, db) && HintOf(da) == ReducibilityKind.Regular && a != t && b != s
                    && SameDefinitionApplied(a, b) && !base.HasArgFail(a, b))
                    return ArgumentsOrUnfoldingsEqual(a, b, da) ? Met : 0;
                return IsDefEq(a, b) ? Met : 0;
            case Route.Arithmetic:
                return TryReduceNatOp(val, out uint value) ? value + 1 : 0;
            case Route.WithoutArithmetic:
                // The operation stays as it is, so that the other side can come to it. If
                // that is the same operation already, both show what is below them.
                if (ReferenceEquals(dt, ds)) goto case Route.Unfoldings;
                bool left = val == t;
                uint other = left ? s : t;
                ConstantInfo? unfolded = left ? ds : dt;
                if (unfolded is null) return 0;
                uint next = UnfoldAndCheapWhnf(other, unfolded, val, allowMultiAbbrev: false, out _);
                if (next == val) return Met;
                return next != other && (left ? IsDefEq(val, next) : IsDefEq(next, val)) ? Met : 0;
            default:
                return UnfoldsTo(val, s) ? Met : 0;
        }
    }

    // Whether a trial of the other route is going on. RunLimited puts it back.
    private bool _onOtherRoute;

    private long FirstSteps => _onOtherRoute ? InnerRouteSteps : FirstRouteSteps;

    // A trial inside another one is bounded by that one.
    private bool TrialsLeft => _earlyDeadline != long.MaxValue || _earlyStepsSpent < _owner.EarlyArgumentSteps;

    // Two applications of one definition, about to be unfolded: rule 5.3 compares
    // their arguments first. The definition may throw away what makes that long.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool ArgumentsOrUnfoldingsEqual(uint t, uint s, ConstantInfo info)
    {
        // An early comparison is limited as a whole, and giving up a part of it seldom pays.
        if (_earlyDeadline == long.MaxValue ? TrialsLeft : _onOtherRoute)
        {
            if (RunLimited(Route.Arguments, FirstSteps, 0, t, s, null, null, out uint met)) return met != 0;
            if (TrialsLeft && RunLimited(Route.Unfoldings, OtherRouteSteps, 0, t, s, info, info, out met) && met != 0) return true;
        }
        return IsDefEqArgs(t, s);
    }

    // Computes an operation on numbers, or finds the sides equal without it. An
    // operand can take any time to compute, and the other side may contain it as it is.
    // The caller has seen that the value has one or two arguments.
    [MethodImpl(NativeCode.MayInlineOnlyThere)]
    private bool TryArithmeticOrMeet(uint val, uint t, uint s, ConstantInfo? dt, ConstantInfo? ds, out uint result)
    {
        result = 0;
        ref NodeUnit nodes = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode n = ref ValNodes.After(ref nodes, (nuint)val);
        ref readonly ValNode head = ref ValNodes.After(ref nodes, (nuint)n.A);
        if (head.Kind != ValKind.NeuConst) return false;
        NameId op = new((int)head.A);
        if (n.C == 1 ? op != _nat!.Succ : !IsAcceleratedNatOp(op)) return false;

        if (HasOpenOperand((int)n.B, (int)n.C) && !_eagerReduce && (val == t ? ds : dt) is not null && TrialsLeft)
        {
            if (RunLimited(Route.Arithmetic, FirstSteps, val, t, s, null, null, out result))
            {
                if (result == 0) return false;
                result--;
                return true;
            }
            if (TrialsLeft && RunLimited(Route.WithoutArithmetic, OtherRouteSteps, val, t, s, dt, ds, out result) && result == Met)
                return true;
        }
        return TryReduceNatOp(val, out result);
    }

    // Whether one of the operands is still to be reduced.
    private bool HasOpenOperand(int start, int count)
    {
        foreach (uint operand in base.SpinePool.AsSpan(start, count))
        {
            ref readonly ValNode n = ref base.ValueAt(operand);
            if (n.Kind is ValKind.NeuApp or ValKind.NeuConst or ValKind.NeuProj && n.Memo.Whnf == 0) return true;
        }
        return false;
    }

    // Of two different definitions the higher one is unfolded first. If it stands
    // among the arguments of the lower one, that one may return it as it is, as an
    // if-then-else returns a branch, and unfolding it first would only lose the match.
    // An argument is always older than the call, so its number is lower.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool ReturnsArgument(uint call, uint wanted)
    {
        ref NodeUnit nodes = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode n = ref ValNodes.After(ref nodes, (nuint)call);
        if (n.Kind != ValKind.NeuApp) return false;
        ref uint args = ref Table.AtField(in base.SpinePool, (nint)n.B);
        uint i = n.C;
        do
        {
            if (i == 0) return false;
        }
        while (Unsafe.Add(ref args, (nuint)(--i)) != wanted);
        return TrialsLeft && RunLimited(Route.Reduct, FirstSteps, call, call, wanted, null, null, out uint met) && met != 0;
    }

    private bool UnfoldsTo(uint val, uint wanted)
    {
        while (DeltaTarget(val) is { } info)
        {
            Burn();
            uint next = UnfoldAndCheapWhnf(val, info, wanted, allowMultiAbbrev: false, out _);
            if (next == wanted) return true;
            if (next == val) return false;
            val = next;
        }
        return false;
    }

    private Verdict LazyDeltaReduction(ref uint tn, ref uint sn, ConstantInfo? dt, ConstantInfo? ds, bool follow)
    {
        bool tNatChecked = false;
        bool sNatChecked = false;
        uint met;
        while (true)
        {
            Burn();

            ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
            ref readonly ValNode ntn0 = ref ValNodes.After(ref nodesBase, (nuint)tn);
            ref readonly ValNode nsn0 = ref ValNodes.After(ref nodesBase, (nuint)sn);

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
                            && TryArithmeticOrMeet(tn, tn, sn, dt, ds, out met))
                            return met == Met ? Verdict.Equal : Decided(IsDefEq(met, sn));
                        tNatChecked = true;
                    }
                    if (!sNatChecked)
                    {
                        if (nsn0.Kind == ValKind.NeuApp && (nsn0.C == 1 || nsn0.C == 2)
                            && TryArithmeticOrMeet(sn, tn, sn, dt, ds, out met))
                            return met == Met ? Verdict.Equal : Decided(IsDefEq(tn, met));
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

            nodesBase = ref Table.Before(in base.NodeUnits);
            ref readonly ValNode ntn = ref ValNodes.After(ref nodesBase, (nuint)tn);
            ref readonly ValNode nsn = ref ValNodes.After(ref nodesBase, (nuint)sn);
            // Reuse the same pair of nodes for the quick and memo tests.
            if (((byte)ntn.Kind | (byte)nsn.Kind) <= (byte)ValKind.ForallLam)
            {
                Verdict quick = QuickIsDefEq(tn, sn);
                if (quick != Verdict.Unknown) return quick;
            }
            uint wt = ntn.Memo.Whnf;
            if (wt != 0 && wt == nsn.Memo.Whnf) return Verdict.Equal;

            if (ntn.Kind == ValKind.NeuApp && nsn.Kind == ValKind.NeuApp
                && ntn.A == nsn.A && ntn.C == nsn.C)
            {
                int firstDiff = base.FirstDiffCongruent(in ntn, in nsn);
                if (firstDiff < 0) return Verdict.Equal;
                uint delta = ntn.Memo.DeltaOrDomain;
                if (delta >= 2 && delta == nsn.Memo.DeltaOrDomain) return Verdict.Equal;
                // Unfolding often ends at one inductive type or constructor on
                // both sides. Neither can take another step, so go straight to
                // the arguments, as a fresh comparison of the pair would.
                ref readonly ValNode head = ref ValNodes.After(ref nodesBase, (nuint)ntn.A);
                if (head.Kind == ValKind.NeuConst
                    && FindConstant(new NameId((int)head.A)) is
                        { Kind: ConstantKind.Inductive or ConstantKind.Constructor or ConstantKind.Axiom } rigid
                    && TakesLevels(rigid, in head)
                    && VisibleNotProof(rigid, (int)ntn.C))
                    return Decided(CompareRigidSpines(tn, sn, rigid, firstDiff));
            }

            if (tn == prevT && sn == prevS) return Verdict.Unknown;
            bool chain = false;
            if (tn != prevT)
            {
                dt = next.Refresh ? DeltaTarget(tn) : next.Left;
                tNatChecked = false;
                chain = follow && dt is not null && OnlyProjects(tn, dt);
            }
            if (sn != prevS)
            {
                ds = next.Refresh ? DeltaTarget(sn) : next.Right;
                sNatChecked = false;
                chain |= follow && ds is not null && OnlyProjects(sn, ds);
            }
            // A fresh comparison follows the chain that has come up.
            if (chain) return Decided(IsDefEq(tn, sn));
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

            if (_nat is not null && ((!base.IsOpen(tn) && !base.IsOpen(sn)) || _eagerReduce))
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
            if (offsets)
#endif
            {
                Verdict offset = CompareNatSums(tn, sn, dt);
                if (offset != Verdict.Unknown) return offset;
            }
            if (TryUnfoldProjApp(sn, out uint sNew))
            {
                sn = sNew;
#if DIESIS_V5
                next.Refresh = true;
#endif
            }
#if DIESIS_V5
            else if (base.IsOpen(tn) ? IsMetOnlyAtTheEnd(sn) : IsIrreducibleWhnf(sn))
#else
            else if (!base.IsOpen(tn) && IsIrreducibleWhnf(sn))
#endif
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
            if (offsets)
#endif
            {
                Verdict offset = CompareNatSums(tn, sn, ds);
                if (offset != Verdict.Unknown) return offset;
            }
            if (TryUnfoldProjApp(tn, out uint tNew))
            {
                tn = tNew;
#if DIESIS_V5
                next.Refresh = true;
#endif
            }
#if DIESIS_V5
            else if (base.IsOpen(sn) ? IsMetOnlyAtTheEnd(tn) : IsIrreducibleWhnf(tn))
#else
            else if (!base.IsOpen(sn) && IsIrreducibleWhnf(tn))
#endif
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
                if (tn < sn && ReturnsArgument(sn, tn)) return Verdict.Equal;
                tn = UnfoldAndCheapWhnf(tn, dt!, sn, HintOf(dt!) == ReducibilityKind.Abbrev, out next.Left);
#else
                tn = UnfoldAndCheapWhnf(tn, dt!);
#endif
            }
            else if (order > 0)
            {
#if DIESIS_V5
                if (sn < tn && ReturnsArgument(tn, sn)) return Verdict.Equal;
                sn = UnfoldAndCheapWhnf(sn, ds!, tn, HintOf(ds!) == ReducibilityKind.Abbrev, out next.Right);
#else
                sn = UnfoldAndCheapWhnf(sn, ds!);
#endif
            }
            else
            {
                if (ReferenceEquals(dt, ds) && HintOf(dt!) == ReducibilityKind.Regular
                    && base.ValueAt(tn).Kind == ValKind.NeuApp && base.ValueAt(sn).Kind == ValKind.NeuApp)
                {
                    if (!base.HasArgFail(tn, sn))
                    {
#if DIESIS_V5
                        if (ConstHeadLevelsEquiv(tn, sn) && ArgumentsOrUnfoldingsEqual(tn, sn, dt!))
#else
                        if (ConstHeadLevelsEquiv(tn, sn) && IsDefEqArgs(tn, sn))
#endif
                            return Verdict.Equal;
                        base.PutArgFail(tn, sn);
                    }
#if DIESIS_V5
                    if (offsets)
#endif
                    {
                        Verdict offset = CompareNatSums(tn, sn, dt!);
                        if (offset != Verdict.Unknown) return offset;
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
        uint cached = base.ValueAt(val).Memo.DeltaOrDomain;
        if (cached == 1) { nextDelta = null; return val; }
        uint next;
        if (cached == 0) next = UnfoldDeltaMiss(val, target, allowMultiAbbrev);
        else if (!OnlyProjects(val, target)) next = cached - 2;
        else
        {
            // The memo can hold the end of a chain. The values between can
            // still decide the comparison, so take the single step again.
            next = UnfoldDeltaMiss(val, target, allowMultiAbbrev);
            if (!_absentRead) base.ValueAt(val).Memo.DeltaOrDomain = cached;
        }
        // An unfold can meet the opposite value directly, which ends the comparison.
        if (next == other) { nextDelta = null; return next; }
        return WhnfCoreCheapAndDelta(next, out nextDelta);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint UnfoldDeltaMiss(uint val, ConstantInfo target, bool allowMultiAbbrev)
    {
        ref readonly ValNode node = ref base.ValueAt(val);
        bool app = node.Kind == ValKind.NeuApp;
        uint head = app ? node.A : val;
        // One delta followed by core reduction (or multi-step Abbrev when the
        // opposite side is non-Abbrev) can select a branch directly.
        uint levels = base.ValueAt(head).B;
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
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode n = ref ValNodes.After(ref nodesBase, (nuint)val);
        if (n.Kind != ValKind.NeuProj
            && (n.Kind != ValKind.NeuApp || ValNodes.After(ref nodesBase, (nuint)n.A).Kind != ValKind.NeuProj))
        {
            reduced = 0;
            return false;
        }
        return TryUnfoldProjAppSlow(val, out reduced);
    }

    [MethodImpl(NativeCode.MayInlineOnlyThere)]
    private bool TryUnfoldProjAppSlow(uint val, out uint reduced)
    {
        reduced = WhnfCore(val, cheapProj: false);
        return reduced != val;
    }

#if DIESIS_V5
    private ConstantInfo? DeltaTarget(uint val)
    {
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode n = ref ValNodes.After(ref nodesBase, (nint)val);
        ref readonly ValNode hn = ref n;
        if (n.Kind == ValKind.NeuApp) hn = ref ValNodes.After(ref nodesBase, (nint)n.A);
        if (hn.Kind != ValKind.NeuConst) return null;

        ConstantInfo? info = FindAtOnce(new NameId((int)hn.A));
        if (info is null) return DeltaTargetElsewhere(val);
        if (!info.IsDeltaCandidate) return null;
        return Table.AtField(in base.LevelListLen, (nint)hn.B) == info.LevelParams.Length
            ? info : null;
    }

    // The same with a call to find the constant.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ConstantInfo? DeltaTargetElsewhere(uint val)
    {
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode n = ref ValNodes.After(ref nodesBase, (nint)val);
        ref readonly ValNode hn = ref n;
        if (n.Kind == ValKind.NeuApp) hn = ref ValNodes.After(ref nodesBase, (nint)n.A);
        if (hn.Kind != ValKind.NeuConst) return null;

        ConstantInfo? info = FindConstant(new NameId((int)hn.A));
        if (info is null || !info.IsDeltaCandidate) return null;
        return Table.AtField(in base.LevelListLen, (nint)hn.B) == info.LevelParams.Length
            ? info : null;
    }
#else
    private ConstantInfo? DeltaTarget(uint val)
    {
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode n = ref ValNodes.After(ref nodesBase, (nint)val);
        ref readonly ValNode hn = ref n;
        if (n.Kind == ValKind.NeuApp) hn = ref ValNodes.After(ref nodesBase, (nint)n.A);
        if (hn.Kind != ValKind.NeuConst) return null;

        ConstantInfo? info = FindConstant(new NameId((int)hn.A));
        if (info is null || !info.IsDeltaCandidate) return null;
        return Table.AtField(in base.LevelListLen, (nint)hn.B) == info.LevelParams.Length
            ? info : null;
    }
#endif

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
        uint ha = base.ValueAt(appA).A;
        uint hb = base.ValueAt(appB).A;
        return LevelsEquiv(base.ValueAt(ha).B, base.ValueAt(hb).B);
    }

    private bool LevelsEquiv(uint listA, uint listB)
    {
        if (listA == listB) return true;
        int len = base.LevelListLen[listA];
        if (len != base.LevelListLen[listB]) return false;
        ReadOnlySpan<LevelId> sa = base.LevelListSpan(listA);
        ReadOnlySpan<LevelId> sb = base.LevelListSpan(listB);
        for (int i = 0; i < len; i++)
            if (sa[i] != sb[i] && !_lv.Equiv(sa[i], sb[i], _levelStep))
                return false;
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsConstVal(uint val, NameId name)
    {
        ref readonly ValNode n = ref base.ValueAt(val);
        return n.Kind == ValKind.NeuConst && new NameId((int)n.A) == name;
    }

    // ---- Nat offset equality ---------------------------------------------

    private bool IsNatZeroVal(uint val)
    {
        ref readonly ValNode n = ref base.ValueAt(val);
        if (n.Kind == ValKind.LitNatSmall) return n.A == 0 && n.B == 0;
        if (n.Kind == ValKind.NeuConst) return new NameId((int)n.A) == _nat!.Zero;
        if (n.Kind == ValKind.LitRef)
        {
            LiteralValue lit = base.RefLiterals[(int)n.A];
            return lit.Kind == LiteralKind.Nat && lit.AsBigInteger().IsZero;
        }
        return false;
    }

    private bool TryNatPredecessorVal(uint val, out uint pred)
    {
        pred = 0;
        ref readonly ValNode n = ref base.ValueAt(val);
        if (n.Kind == ValKind.LitNatSmall)
        {
            ulong small = ((ulong)n.B << 32) | n.A;
            if (small == 0) return false;
            pred = base.MkNatSmall(small - 1);
            return true;
        }
        if (n.Kind == ValKind.LitRef)
        {
            LiteralValue lit = base.RefLiterals[(int)n.A];
            if (lit.Kind != LiteralKind.Nat) return false;
            BigInteger v = lit.AsBigInteger();
            if (v.IsZero) return false;
            pred = base.MkLiteral(LiteralValue.Nat(v - 1));
            return true;
        }
        if (n.Kind == ValKind.NeuApp && n.C == 1 && IsConstVal(n.A, _nat!.Succ))
        {
            pred = base.SpinePool[n.B];
            return true;
        }
        return false;
    }

#if DIESIS_V5
    // Both rules need a zero or a successor on each side. Only a literal,
    // the zero constant or a unary application of the successor can be
    // either, so any other pair is answered from the two node records.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private Verdict IsDefEqOffsetNat(uint t, uint s)
    {
        if (_nat is null || !MayBeNatOffset(t) || !MayBeNatOffset(s)) return Verdict.Unknown;
        return IsDefEqOffsetNatCore(t, s);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool MayBeNatOffset(uint val)
    {
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode n = ref ValNodes.After(ref nodesBase, (nint)val);
        ValKind kind = n.Kind;
        if (kind is ValKind.LitNatSmall or ValKind.LitRef) return true;
        if (kind == ValKind.NeuConst) return new NameId((int)n.A) == _nat!.Zero;
        if (kind != ValKind.NeuApp || n.C != 1) return false;
        ref readonly ValNode head = ref ValNodes.After(ref nodesBase, (nint)n.A);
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

    // Delta is about to unfold the admitted Nat.add. By its zero and successor
    // rules x + k is k successors on x, and the rule above would take them off
    // both sides one at a time, each time through the whole recursion. Take off
    // all that both sides have at once. The verdict is the one the single steps
    // reach, so it is final both ways.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private Verdict CompareNatSums(uint t, uint s, ConstantInfo unfolded)
        => _nat is null || unfolded.Name != _nat.Add || _nat.Add.IsNone ? Verdict.Unknown : CompareNatSumsCore(t, s);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private Verdict CompareNatSumsCore(uint t, uint s)
    {
        if (!TryNatSum(t, out uint tBase, out BigInteger tCount) || !TryNatSum(s, out uint sBase, out BigInteger sCount))
            return Verdict.Unknown;
        // Two numerals are arithmetic, which the caller computes on closed terms
        // or in eager mode only, as Lean does.
        if ((tBase == NoBase || TryNatValue(tBase, out _)) && (sBase == NoBase || TryNatValue(sBase, out _)))
            return Verdict.Unknown;
        BigInteger common = BigInteger.Min(tCount, sCount);
        // With nothing in common only a sum with zero can still take a step.
        if (common.IsZero && !(tCount.IsZero && tBase != NoBase) && !(sCount.IsZero && sBase != NoBase))
            return Verdict.Unknown;
        // Unfolding the sum shows a recursion in progress as it stands. A
        // smaller sum would only meet it one successor further down.
        if ((tCount > common && IsRecursionInProgress(sBase)) || (sCount > common && IsRecursionInProgress(tBase)))
            return Verdict.Unknown;
        return Decided(IsDefEq(NatSum(tBase, tCount - common), NatSum(sBase, sCount - common)));
    }

    // Whether the value is a recursor call or a projection from a record of
    // recursive results, which is what unfolding a recursive sum leaves.
    private bool IsRecursionInProgress(uint val)
    {
        if (val == NoBase) return false;
        ref readonly ValNode n = ref base.ValueAt(val);
        if (n.Kind != ValKind.NeuApp) return n.Kind == ValKind.NeuProj;
        ref readonly ValNode head = ref base.ValueAt(n.A);
        return head.Kind == ValKind.NeuProj
            || (head.Kind == ValKind.NeuConst && FindConstant(new NameId((int)head.A)) is { Kind: ConstantKind.Recursor });
    }

    private const uint NoBase = uint.MaxValue;

    // Reads a numeral, a successor, or a sum whose second operand is a numeral
    // as a count of successors on a base. A numeral has no base.
    private bool TryNatSum(uint val, out uint baseVal, out BigInteger count)
    {
        baseVal = NoBase;
        if (TryNatValue(val, out count)) return true;
        ref readonly ValNode n = ref base.ValueAt(val);
        if (n.Kind != ValKind.NeuApp) return false;
        int start = (int)n.B;
        if (n.C == 1 && IsConstVal(n.A, _nat!.Succ))
        {
            baseVal = base.SpinePool[start];
            count = BigInteger.One;
            return true;
        }
        if (n.C != 2 || !IsConstVal(n.A, _nat!.Add)) return false;
        baseVal = base.SpinePool[start];
        return TryNatValue(Whnf(base.SpinePool[start + 1]), out count);
    }

    private uint NatSum(uint baseVal, BigInteger count)
    {
        if (baseVal != NoBase && count.IsZero) return baseVal;
        uint literal = base.MkLiteral(LiteralValue.Nat(count));
        if (baseVal == NoBase) return literal;
        ReadOnlySpan<uint> operands = [baseVal, literal];
        return base.MkApp(base.MkConst(_nat!.Add, ValueStore.EmptyLevelList), operands);
    }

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
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode nt = ref ValNodes.After(ref nodesBase, (nuint)t);
        ref readonly ValNode ns = ref ValNodes.After(ref nodesBase, (nuint)s);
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
            nodesBase = ref Table.Before(in base.NodeUnits);
            ref readonly ValNode nht = ref ValNodes.After(ref nodesBase, (nuint)ht);
            if (nht.Kind == ValKind.NeuConst
                && (ht == hs || (ValNodes.After(ref nodesBase, (nuint)hs).Kind == ValKind.NeuConst
                    && nht.A == ValNodes.After(ref nodesBase, (nuint)hs).A)))
                mask = ProofArgumentMaskOf(new NameId((int)nht.A));
        }

        uint[] pool = base.SpinePool;
        ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(pool);
        for (int i = 0; i < len; i++)
        {
            uint ta = Unsafe.Add(ref poolBase, tStart + i);
            uint sa = Unsafe.Add(ref poolBase, sStart + i);
            if (ta == sa) continue;
            if (i < 64 && ((mask >> i) & 1UL) != 0)
                SkipProofArgument();
            else if (!(LeanProfile.ProofMajorsAsWritten ? IsDefEq(ta, sa) : IsDefEqBelowStuck(ht, i, ta, sa)))
                return false;
        }
        return true;
    }

    // An argument of two stuck calls. To see that the recursor is stuck Lean has read the projections in its major argument, and it
    // compares what they come to: (f p).1 and (f q).1 are equal, but not if only one of the two records computes.
    private bool IsDefEqBelowStuck(uint head, int position, uint ta, uint sa)
    {
        if ((ReadsRecord(ta) || ReadsRecord(sa)) && base.ValueAt(head).Kind == ValKind.NeuConst
            && FindVisibleRecursor(new NameId((int)base.ValueAt(head).A)) is { } recursor && recursor.MajorPosition == position)
        {
            ta = WhnfCore(ta);
            sa = WhnfCore(sa);
        }
        return IsDefEq(ta, sa);
    }

    private bool ReadsRecord(uint value)
    {
        ref readonly ValNode n = ref base.ValueAt(value);
        return n.Kind == ValKind.NeuProj || (n.Kind == ValKind.NeuApp && base.ValueAt(n.A).Kind == ValKind.NeuProj);
    }

    // ---- eta, struct eta, string expansion, unit-like --------------------

    private bool TryEtaExpansion(uint lam, uint other)
    {
        if (base.ValueAt(lam).Kind != ValKind.Lam || base.ValueAt(other).Kind == ValKind.Lam)
            return false;

        uint otherType;
        try { otherType = Whnf(TypeOf(other)); }
        catch (TypeCheckException) { ResumeAfterFailure(); return false; }

        if (!IsForallKind(base.ValueAt(otherType).Kind)) return false;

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
        ref readonly ValNode ns = ref base.ValueAt(s);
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

        ref readonly ValNode nh = ref base.ValueAt(head);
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
        catch (TypeCheckException) { ResumeAfterFailure(); return false; }

        if (spineLen == arity) return FieldsEqual(t, spineStart, meta);

        uint savedDepth = _depth;
        try
        {
            // Each missing parameter or field gets one shared local, as in TypeChecker.
            for (; spineLen < arity; spineLen++)
            {
                if (!IsForallKind(base.ValueAt(type).Kind)) return false;
                uint local = OpenLocal(ForallDomain(type));
                t = Apply1(t, local);
                s = Apply1(s, local);
                type = InstForall(type, local);
            }
            return FieldsEqual(t, (int)base.ValueAt(s).B, meta);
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
                SkipProofArgument();
                continue;
            }

#endif
            uint proj = base.MkProj(meta.InductiveName, i, t);
            uint field = base.SpinePool[spineStart + (int)(meta.NumParams + i)];
            if (proj != field && !IsDefEq(proj, field)) return false;
        }
        return true;
    }

    private Verdict TryStringLitExpansion(uint t, uint s)
    {
        if (_str is null) return Verdict.Unknown;
        ref readonly ValNode ns = ref base.ValueAt(s);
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
        if (base.TryGetTypeFact(type, ValueStore.UnitLikeFact, out bool known)) return known;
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
        if (!outerAbsent) base.PutTypeFact(type, ValueStore.UnitLikeFact, result);
        return result;
    }
#endif

    private bool IsDefEqUnitLike(uint x, uint y)
    {
        uint xType;
        try { xType = Whnf(TypeOf(x)); }
        catch (TypeCheckException) { ResumeAfterFailure(); return false; }

        if (LeanProfile.Renovated)
#if DIESIS_V5
            return UnitLikeType(xType) && IsDefEq(xType, TypeOf(y));
#else
            return UnitLike(xType, []) && IsDefEq(xType, TypeOf(y));
#endif

        ref readonly ValNode xt = ref base.ValueAt(xType);
        uint head = xt.Kind == ValKind.NeuApp ? xt.A : xType;
        ref readonly ValNode nh = ref base.ValueAt(head);
        if (nh.Kind != ValKind.NeuConst) return false;

        if (!TryVisibleEtaStructureConstructor(new NameId((int)nh.A), out NameId sole)) return false;
        ConstructorMeta? meta = FindVisibleConstructor(sole);
        if (meta is null || meta.NumFields != 0) return false;

        uint yType;
        try { yType = TypeOf(y); }
        catch (TypeCheckException) { ResumeAfterFailure(); return false; }

        return IsDefEq(xType, yType);
    }

    private bool TryDefEqClosedBool(uint term, uint constVal, NameId targetConst)
    {
        if (IsConstVal(term, targetConst)) return true;
        NameId otherConst = targetConst == _nat!.BoolTrue ? _nat.BoolFalse : _nat.BoolTrue;
        if (IsConstVal(term, otherConst)) return false;

        uint cachedWhnf = base.MemoAt(term).Whnf;
        if (cachedWhnf != 0)
            return IsConstVal(cachedWhnf, targetConst);

        if (TryReduceNatOp(term, out uint natRed))
        {
            if (!_absentRead) base.MemoAt(term).Whnf = natRed;
            return IsConstVal(natRed, targetConst);
        }

#if DIESIS_V5
        // Decisions included: values share what a decision computes twice, where
        // the other machine writes intermediate results back into terms. That holds
        // for a comparison that may be given up as well, though it discards its work.
        if (base.ValueAt(term).Kind == ValKind.NeuApp)
            return IsConstVal(Whnf(term), targetConst);
#elif DIESIS_V3
        if (_earlyDeadline == long.MaxValue && UseValueReductionForClosedBool(term))
            return IsConstVal(Whnf(term), targetConst);
#endif

        if (TryWhnfClosedIsConst(term, targetConst, out bool matches))
        {
            if (matches && !_absentRead) base.MemoAt(term).Whnf = constVal;
#if DIESIS_V5
            // Only the values decide that the two differ, so that a comparison that ends
            // within its limit has the same answer as one without.
            if (matches) return true;
#else
            return matches;
#endif
        }

        return IsConstVal(Whnf(term), targetConst);
    }

#if DIESIS_V3 && !DIESIS_V5
    // A closed checker applied to a proposed first-order result often revisits
    // the same data. Let ordinary reduction share those values within a session.
    // This only selects an evaluator. The Boolean still has to reduce.
    private bool UseValueReductionForClosedBool(uint term)
    {
        ref readonly ValNode call = ref base.ValueAt(term);
        if (call.Kind != ValKind.NeuApp) return false;
        if (call.C < 2) return false;
        ref readonly ValNode last = ref base.ValueAt(base.SpinePool[call.B + call.C - 1]);
        if (last.Kind != ValKind.NeuApp) return false;
        ref readonly ValNode head = ref base.ValueAt(last.A);
        if (head.Kind != ValKind.NeuConst) return false;
        ConstructorMeta? ctor = FindVisibleConstructor(new NameId((int)head.A));
        return ctor is { NumParams: 0 } && ctor.NumFields == last.C;
    }
#endif

    private bool TryWhnfClosedIsConst(uint t, NameId targetConst, out bool matches)
    {
        ExprArena.ArenaMark mark = _a.MarkForARollback();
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
            long burned = _fuelBurned;
            long steps = burned;
            bool absentRead, earlyAbandoned;
            try
            {
                matches = _owner.TryWhnfClosedIsConst(
                    expr,
                    targetConst,
                    _visibleBelow,
                    ref fuel,
                    ref steps,
                    ref _traverseSteps,
                    _earlyDeadline,
                    ref _earlyStepsSpent,
                    _eagerReduce,
                    out absentRead,
                    out earlyAbandoned);
            }
            finally
            {
                // Its steps are in both numbers already.
                _fuelBurned = steps;
                _burnsCounted += steps - burned;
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
            if (absentRead) _absentRead = _absentMet = true;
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

        ValNode n = base.ValueAt(valId);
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
                LiteralValue lit = base.RefLiterals[(int)n.A];
                result = lit.Kind == LiteralKind.Str
                    ? _a.StrLit(lit.Str!)
                    : _a.NatLit(lit.AsBigInteger());
                break;
            }

            case ValKind.NeuConst:
                result = _a.Const(new NameId((int)n.A), base.LevelListSpan(n.B));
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
                    uint argVal = base.SpinePool[start + i];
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

#if DIESIS_V5
    // Whether an open value can meet this one only in weak head normal form, so
    // that the comparisons between its steps cannot succeed. A value that can be
    // a natural number does not count: full reduction of a sum looks below every
    // successor for a literal, and an open sum has as many as its numeral says.
    [MethodImpl(NativeCode.Inline)]
    private bool IsMetOnlyAtTheEnd(uint val)
    {
        ref readonly ValNode n = ref base.ValueAt(val);
        if (n.Kind is ValKind.Sort or ValKind.Lam or ValKind.Forall or ValKind.ForallConst or ValKind.ForallLam)
            return true;
        ref readonly ValNode head = ref n;
        if (n.Kind == ValKind.NeuApp) head = ref base.ValueAt(n.A);
        if (head.Kind != ValKind.NeuConst || FindConstant(new NameId((int)head.A)) is not { } info) return false;
        return info.Kind == ConstantKind.Inductive
            || (info.Kind == ConstantKind.Constructor && (_nat is null || (info.Name != _nat.Succ && info.Name != _nat.Zero)));
    }
#endif

    /// <summary>
    /// True when <paramref name="val"/> is already in weak-head normal form and cannot reduce
    /// further under delta, projection, recursor, quotient, or native Nat rules. When one side of
    /// <see cref="LazyDeltaReductionStep"/> is irreducible and the other side is a closed delta
    /// candidate, reducing the closed side directly via <see cref="Whnf"/> executes the exact same
    /// reductions while enabling scratch compaction on long closed computations.
    /// </summary>
    private bool IsIrreducibleWhnf(uint val)
    {
        ref readonly ValNode n = ref base.ValueAt(val);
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
                ref readonly ValNode hn = ref base.ValueAt(n.A);
#if DIESIS_V5
                if (hn.Kind == ValKind.NeuLocal) return true;
                if (hn.Kind != ValKind.NeuConst) return false;
                ConstantInfo? info = FindConstant(new NameId((int)hn.A));
                if (info is null) return false;
                if (info.Kind is ConstantKind.Constructor or ConstantKind.Axiom or ConstantKind.Inductive or ConstantKind.Opaque)
                    return true;
                if (info.Kind is ConstantKind.Recursor or ConstantKind.Quot)
                    return n.Memo.WhnfCore == val || n.Memo.Whnf == val;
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
