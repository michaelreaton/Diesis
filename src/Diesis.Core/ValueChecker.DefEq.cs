using System;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;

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

    private bool IsDefEq(uint t, uint s)
    {
        if (t == s) return true;
        if (_store.HasDefEqPos(t, s)) return true;
        if (!_eagerReduce && _store.HasDefEqNeg(t, s)) return false;

        bool outerAbsent = _absentRead;
        _absentRead = false;
        bool equal;
        try
        {
            equal = IsDefEqBody(t, s);
        }
        finally
        {
            if (_absentRead) outerAbsent = true;
        }
        bool hadAbsent = _absentRead;
        _absentRead = outerAbsent;

        if (equal)
        {
            if (!hadAbsent) _store.PutDefEqPos(t, s);
        }
        else if (!hadAbsent && !_eagerReduce && _earlyDeadline == long.MaxValue
            && _store.Nodes[t].Kind != ValKind.Lam && _store.Nodes[s].Kind != ValKind.Lam)
        {
            _store.PutDefEqNeg(t, s);
        }
        return equal;
    }

    private bool IsDefEqBody(uint t, uint s)
    {
        Burn();

        Verdict quick = QuickIsDefEq(t, s);
        if (quick != Verdict.Unknown) return quick == Verdict.Equal;

        uint wt = _store.Memos[t].WhnfPlus1;
        if (wt != 0 && wt == _store.Memos[s].WhnfPlus1) return true;

        if (SameDefinitionApplied(t, s) && ArgumentsEqualWithinSteps(t, s))
            return true;

        // Proofs by reflection end in `decide p = true` (or `true = decide p` when checking
        // `Eq.refl true` against `decide p = true`). Small closed reductions stay in the value
        // store for DAG sharing; if a single closed reduction reaches SessionValueBudget, it
        // offloads to the stack-bounded arena closure machine so long ground reflection proofs
        // never bloat the append-only value store.
        if (_nat is not null)
        {
            if ((!_store.IsOpen(t) || _eagerReduce) && IsConstVal(s, _nat.BoolTrue))
            {
                if (TryDefEqBoolTrue(t, s)) return true;
            }
            else if ((!_store.IsOpen(s) || _eagerReduce) && IsConstVal(t, _nat.BoolTrue))
            {
                if (TryDefEqBoolTrue(s, t)) return true;
            }
        }

        uint tn = WhnfCore(t, cheapProj: true);
        uint sn = WhnfCore(s, cheapProj: true);

        if (tn != t || sn != s)
        {
            quick = QuickIsDefEq(tn, sn);
            if (quick != Verdict.Unknown) return quick == Verdict.Equal;
        }

        Verdict irrelevant = IsDefEqProofIrrelevant(tn, sn);
        if (irrelevant != Verdict.Unknown) return irrelevant == Verdict.Equal;

        Verdict lazy = LazyDeltaReduction(ref tn, ref sn);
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

        if (IsDefEqApp(tn, sn)) return true;

        if (TryEtaExpansion(tn, sn) || TryEtaExpansion(sn, tn)) return true;

        if (TryEtaStruct(tn, sn) || TryEtaStruct(sn, tn)) return true;

        Verdict text = TryStringLitExpansion(tn, sn);
        if (text == Verdict.Unknown) text = TryStringLitExpansion(sn, tn);
        if (text != Verdict.Unknown) return text == Verdict.Equal;

        return IsDefEqUnitLike(tn, sn);
    }

    // ---- quick syntactic cases -------------------------------------------

    private Verdict QuickIsDefEq(uint t, uint s)
    {
        if (t == s) return Verdict.Equal;

        ref readonly ValNode nt = ref _store.Nodes[t];
        ref readonly ValNode ns = ref _store.Nodes[s];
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

    private bool IsDefEqLam(uint t, uint s)
    {
        uint savedDepth = _depth;
        try
        {
            while (true)
            {
                if (t == s) return true;
                uint dt = ForceLamDomain(t);
                uint ds = ForceLamDomain(s);
                if (dt != ds && !IsDefEq(dt, ds)) return false;

                uint loc = _store.GetOrCreateCanonicalLocal(_depth++, dt);
                t = Apply1(t, loc);
                s = Apply1(s, loc);

                if (_store.Nodes[t].Kind != ValKind.Lam || _store.Nodes[s].Kind != ValKind.Lam)
                    return t == s || IsDefEq(t, s);
            }
        }
        finally
        {
            _depth = savedDepth;
        }
    }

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
                    uint loc = _store.GetOrCreateCanonicalLocal(_depth++, dt);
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

    private bool ArgumentsEqualWithinSteps(uint t, uint s)
    {
        if (_store.HasArgFail(t, s)) return false;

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

        long left = _owner.EarlyArgumentSteps - _earlyStepsSpent;
        if (left <= 0) return false;

        SameHeadArgumentChecks++;
        long start = _fuelBurned;
        _earlyDeadline = start > long.MaxValue - left ? long.MaxValue - 1 : start + left;

        bool equal;
        bool finished = true;
        try
        {
            equal = IsDefEqArgs(t, s);
        }
        catch (EarlyAbandoned)
        {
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

        _earlyStepsSpent += _fuelBurned - start;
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
        if (StaticallyNotProof(t) || StaticallyNotProof(s))
            return Verdict.Unknown;

        ProofIrrelevanceChecks++;

        uint tType;
        try { tType = TypeOf(t); }
        catch (TypeCheckException) { return Verdict.Unknown; }

        if (!IsPropVal(tType)) return Verdict.Unknown;

        uint sType;
        try { sType = TypeOf(s); }
        catch (TypeCheckException) { return Verdict.Unknown; }

        return Decided(IsDefEq(tType, sType));
    }

    // ---- lazy delta reduction --------------------------------------------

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

        if (dt is not null && ds is null)
        {
            if (TryUnfoldProjApp(sn, out uint sNew)) sn = sNew;
            else tn = UnfoldAndCheapWhnf(tn);
        }
        else if (dt is null && ds is not null)
        {
            if (TryUnfoldProjApp(tn, out uint tNew)) tn = tNew;
            else sn = UnfoldAndCheapWhnf(sn);
        }
        else
        {
            int order = CompareHints(dt!, ds!);
            if (order < 0)
            {
                tn = UnfoldAndCheapWhnf(tn);
            }
            else if (order > 0)
            {
                sn = UnfoldAndCheapWhnf(sn);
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

                tn = UnfoldAndCheapWhnf(tn);
                sn = UnfoldAndCheapWhnf(sn);
            }
        }

        return QuickIsDefEq(tn, sn);
    }

    private uint UnfoldAndCheapWhnf(uint val)
    {
        return TryUnfoldHead(val, out uint unfolded) ? WhnfCore(unfolded, cheapProj: true) : val;
    }

    private bool TryUnfoldProjApp(uint val, out uint reduced)
    {
        ref readonly ValNode n = ref _store.Nodes[val];
        bool isProjHead = n.Kind == ValKind.NeuProj
            || (n.Kind == ValKind.NeuApp && _store.Nodes[n.A].Kind == ValKind.NeuProj);
        if (!isProjHead) { reduced = 0; return false; }

        reduced = WhnfCore(val, cheapProj: false);
        return reduced != val;
    }

    private ConstantInfo? DeltaTarget(uint val)
    {
        ref readonly ValNode n = ref _store.Nodes[val];
        uint head;
        if (n.Kind == ValKind.NeuConst) head = val;
        else if (n.Kind == ValKind.NeuApp && _store.Nodes[n.A].Kind == ValKind.NeuConst) head = n.A;
        else return null;

        ref readonly ValNode hn = ref _store.Nodes[head];
        ConstantInfo? info = FindConstant(new NameId((int)hn.A));
        if (info is null || !info.IsDeltaCandidate) return null;
        return _store.LevelListLen[hn.B] == info.LevelParams.Length ? info : null;
    }

    private static ReducibilityKind HintOf(ConstantInfo info)
        => info.Kind == ConstantKind.Definition ? info.Reducibility : ReducibilityKind.Opaque;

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

    private Verdict IsDefEqOffsetNat(uint t, uint s)
    {
        if (_nat is null) return Verdict.Unknown;
        if (IsNatZeroVal(t) && IsNatZeroVal(s)) return Verdict.Equal;
        if (TryNatPredecessorVal(t, out uint tp) && TryNatPredecessorVal(s, out uint sp))
            return Decided(IsDefEq(tp, sp));
        return Verdict.Unknown;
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
        ref readonly ValNode nt = ref _store.Nodes[t];
        ref readonly ValNode ns = ref _store.Nodes[s];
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
            ref readonly ValNode nht = ref _store.Nodes[ht];
            ref readonly ValNode nhs = ref _store.Nodes[hs];
            if (nht.Kind == ValKind.NeuConst && nhs.Kind == ValKind.NeuConst && nht.A == nhs.A)
                mask = ProofArgumentMaskOf(new NameId((int)nht.A));
        }

        for (int i = 0; i < len; i++)
        {
            uint ta = _store.SpinePool[tStart + i];
            uint sa = _store.SpinePool[sStart + i];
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

        uint loc = _store.GetOrCreateCanonicalLocal(_depth++, domLam);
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
        if (meta is null || (uint)spineLen != meta.NumParams + meta.NumFields) return false;
        if (!TryVisibleEtaStructureConstructor(meta.InductiveName, out NameId sole) || sole != meta.Name)
            return false;

        try
        {
            if (!IsDefEq(TypeOf(t), TypeOf(s))) return false;
        }
        catch (TypeCheckException) { return false; }

        for (uint i = 0; i < meta.NumFields; i++)
        {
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

    private bool IsDefEqUnitLike(uint x, uint y)
    {
        uint xType;
        try { xType = Whnf(TypeOf(x)); }
        catch (TypeCheckException) { return false; }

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

    private bool TryDefEqBoolTrue(uint term, uint constVal)
    {
        if (IsConstVal(term, _nat!.BoolTrue)) return true;
        uint cachedWhnf = _store.Memos[term].WhnfPlus1;
        if (cachedWhnf != 0)
            return IsConstVal(cachedWhnf - 1, _nat.BoolTrue);
        if (IsConstVal(term, _nat.BoolFalse))
            return false;

        if (!_store.IsOpen(term))
        {
            int budget = SessionValueBudget > 0 ? SessionValueBudget : 4_096;
            if (_store.ValueCount >= budget)
            {
                if (TryWhnfClosedIsConst(term, _nat.BoolTrue, out bool matches))
                {
                    if (matches && !_absentRead) _store.Memos[term].WhnfPlus1 = constVal + 1;
                    return matches;
                }
            }
            else if (_closedBoolOffloadAt == int.MaxValue)
            {
                _closedBoolOffloadAt = budget;
                try
                {
                    return IsConstVal(Whnf(term), _nat.BoolTrue);
                }
                catch (ClosedBoolOffload)
                {
                    _closedBoolOffloadAt = int.MaxValue;
                    if (TryWhnfClosedIsConst(term, _nat.BoolTrue, out bool matches))
                    {
                        if (matches && !_absentRead) _store.Memos[term].WhnfPlus1 = constVal + 1;
                        return matches;
                    }
                }
                finally
                {
                    _closedBoolOffloadAt = int.MaxValue;
                }
            }
        }
        return IsConstVal(Whnf(term), _nat.BoolTrue);
    }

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

            matches = _owner.TryWhnfClosedIsConst(
                expr,
                targetConst,
                ref _fuel,
                ref _fuelBurned,
                ref _traverseSteps,
                _earlyDeadline,
                ref _earlyStepsSpent,
                _eagerReduce,
                out bool absentRead,
                out bool earlyAbandoned);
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
                result = lit.Kind == LiteralKind.Nat
                    ? (lit.IsBig ? _a.NatLit(lit.AsBigInteger()) : _a.NatLit(lit.Small))
                    : _a.StrLit(lit.Str!);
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
            {
                ExprId lamExpr = new ExprId(n.A);
                uint envId = n.B;
                uint subId = n.C;
                if (subId != ValueStore.EmptySub)
                {
                    LevelSubNode sub = _store.Subs[subId];
                    lamExpr = _owner.InstantiateLevelsForValueChecker(
                        lamExpr, sub.Params, _store.LevelListSpan(sub.LevelListId), ref _fuel);
                }
                uint loose = _a.LooseBVars(lamExpr);
                if (envId != ValueStore.EmptyEnv && loose > 0)
                {
                    var args = new ExprId[loose];
                    for (uint k = 0; k < loose; k++)
                    {
                        if (_store.TryEnvLookup(envId, k, out uint v) && v != ValueStore.DummyVal)
                        {
                            if (!TryReadbackClosed(v, memo, out args[k]))
                            {
                                result = default;
                                return false;
                            }
                        }
                        else
                        {
                            args[k] = _a.BVar(k);
                        }
                    }
                    long sb = Subst.TraverseSteps;
                    lamExpr = Subst.Instantiate(_a, lamExpr, args);
                    _traverseSteps += Subst.TraverseSteps - sb;
                    if (_traverseSteps > _maxTraverseSteps) ThrowTraverseCeiling();
                }
                result = lamExpr;
                break;
            }

            case ValKind.Forall:
            {
                if (!TryReadbackClosed(n.D, memo, out ExprId domExpr))
                {
                    result = default;
                    return false;
                }
                ExprId bodyExpr = new ExprId(n.A);
                uint envId = n.B;
                uint subId = n.C;
                if (subId != ValueStore.EmptySub)
                {
                    LevelSubNode sub = _store.Subs[subId];
                    bodyExpr = _owner.InstantiateLevelsForValueChecker(
                        bodyExpr, sub.Params, _store.LevelListSpan(sub.LevelListId), ref _fuel);
                }
                uint loose = _a.LooseBVars(bodyExpr);
                if (envId != ValueStore.EmptyEnv && loose > 1)
                {
                    var args = new ExprId[loose];
                    args[0] = _a.BVar(0);
                    for (uint k = 1; k < loose; k++)
                    {
                        if (_store.TryEnvLookup(envId, k - 1, out uint v) && v != ValueStore.DummyVal)
                        {
                            if (!TryReadbackClosed(v, memo, out args[k]))
                            {
                                result = default;
                                return false;
                            }
                        }
                        else
                        {
                            args[k] = _a.BVar(k);
                        }
                    }
                    long sb = Subst.TraverseSteps;
                    bodyExpr = Subst.Instantiate(_a, bodyExpr, args);
                    _traverseSteps += Subst.TraverseSteps - sb;
                    if (_traverseSteps > _maxTraverseSteps) ThrowTraverseCeiling();
                }
                result = _a.Forall(NameId.Anonymous, domExpr, bodyExpr, BinderInfo.Default);
                break;
            }

            default:
                result = default;
                return false;
        }

        memo[valId] = result;
        return true;
    }
}
