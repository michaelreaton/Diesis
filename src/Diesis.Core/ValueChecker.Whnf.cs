using System;
using System.Buffers;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis;

internal sealed partial class ValueChecker
{
    // ---- weak head normal form -------------------------------------------

    private uint WhnfCore(uint val, bool cheapProj = false)
    {
        uint cached = _store.Memos[val].WhnfCorePlus1;
        if (cached != 0) return cached - 1;

        uint cur = val;
        bool usedCheapProj = false;
        while (true)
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
                    uint targetRed = cheapProj ? WhnfCore(target, cheapProj: true) : Whnf(target);
                    if (TryConstructorField(targetRed, structName, fieldIdx, out uint fieldVal))
                    {
                        cur = fieldVal;
                        continue;
                    }
                    if (cheapProj) usedCheapProj = true;
                    goto done;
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
                            cur = ApplySpineFromPool(headRed, spineStart, spineLen);
                            continue;
                        }
                        if (cheapProj) usedCheapProj = true;
                        goto done;
                    }

                    if (hk == ValKind.NeuConst)
                    {
                        if (TryReduceRec(head, spineStart, spineLen, out uint recRed))
                        {
                            cur = recRed;
                            continue;
                        }

                        if (TryReduceQuot(head, spineStart, spineLen, out uint quotRed))
                        {
                            cur = quotRed;
                            continue;
                        }
                    }

                    goto done;
                }

                default:
                    goto done;
            }
        }

    done:
        if (!usedCheapProj)
        {
            _store.Memos[val].WhnfCorePlus1 = cur + 1;
            _store.Memos[cur].WhnfCorePlus1 = cur + 1;
        }
        return cur;
    }

    private uint Whnf(uint val)
    {
        uint cached = _store.Memos[val].WhnfPlus1;
        if (cached != 0) return cached - 1;

        uint cur = val;
        while (true)
        {
            cur = WhnfCore(cur, cheapProj: false);
            uint curCached = _store.Memos[cur].WhnfPlus1;
            if (curCached != 0)
            {
                cur = curCached - 1;
                break;
            }

            if (TryReduceNatOp(cur, out uint natRed))
            {
                cur = natRed;
                continue;
            }

            if (TryUnfoldHead(cur, out uint unfolded))
            {
                cur = unfolded;
                continue;
            }

            break;
        }

        _store.Memos[val].WhnfPlus1 = cur + 1;
        _store.Memos[cur].WhnfPlus1 = cur + 1;
        return cur;
    }

    /// <summary>Copies a spine slice out of <see cref="ValueStore.SpinePool"/> before applying,
    /// because <see cref="ApplyMany"/> may grow the pool.</summary>
    private uint ApplySpineFromPool(uint fnVal, int spineStart, int spineLen)
    {
        if (spineLen == 1)
            return Apply1(fnVal, _store.SpinePool[spineStart]);
        if (spineLen > 32)
            return ApplySpineFromPoolLarge(fnVal, spineStart, spineLen);

        Span<uint> copy = stackalloc uint[spineLen];
        _store.SpinePool.AsSpan(spineStart, spineLen).CopyTo(copy);
        return ApplyMany(fnVal, copy);
    }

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

    // ---- delta unfolding -------------------------------------------------

    private bool TryUnfoldHead(uint val, out uint result)
    {
        uint cached = _store.Memos[val].UnfoldPlus2;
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
                _store.Memos[val].UnfoldPlus2 = 1;
                result = 0;
                return false;
            }
        }
        else
        {
            _store.Memos[val].UnfoldPlus2 = 1;
            result = 0;
            return false;
        }

        ref readonly ValNode hn = ref _store.Nodes[headVal];
        NameId name = new NameId((int)hn.A);
        uint levelListId = hn.B;
        ConstantInfo? info = FindConstant(name);
        if (info is null || !info.IsDeltaCandidate || _store.LevelListLen[levelListId] != info.LevelParams.Length)
        {
            if (!_absentRead) _store.Memos[val].UnfoldPlus2 = 1;
            result = 0;
            return false;
        }

        uint bodyVal = GetConstValue(info, levelListId);
        result = spineLen == 0 ? bodyVal : ApplySpineFromPool(bodyVal, spineStart, spineLen);
        _store.Memos[val].UnfoldPlus2 = result + 2;
        return true;
    }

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

    private bool TryConstructorField(uint val, NameId structName, uint fieldIdx, out uint fieldVal)
    {
        if (TryExpandStrLit(val, out uint asStr))
            val = Whnf(asStr);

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
                fieldVal = 0;
                return false;
            }
        }
        else
        {
            fieldVal = 0;
            return false;
        }

        NameId ctorName = new NameId((int)_store.Nodes[headVal].A);
        ConstructorMeta? meta = FindVisibleConstructor(ctorName);
        if (meta is null || meta.InductiveName != structName
            || (uint)spineLen != meta.NumParams + meta.NumFields || fieldIdx >= meta.NumFields)
        {
            fieldVal = 0;
            return false;
        }

        fieldVal = _store.SpinePool[spineStart + (int)(meta.NumParams + fieldIdx)];
        return true;
    }

    // ---- iota (recursor) reduction ---------------------------------------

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
        if (recInfo is null || _store.LevelListLen[recLevelListId] != recInfo.LevelParams.Length)
        {
            result = 0;
            return false;
        }

        uint major = _store.SpinePool[spineStart + rec.MajorPosition];
        if (rec.IsK && TryCanonicalConstructor(rec, major, out uint canonical))
            major = canonical;

        major = Whnf(major);

        if (TryExpandNatLit(major, out uint expNat)) major = expNat;
        else if (TryExpandStrLit(major, out uint expStr)) major = Whnf(expStr);
        else if (!IsConstructorVal(major) && TryEtaExpandStructure(rec.InductiveName, major, out uint reassembled))
            major = reassembled;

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
        ConstructorMeta? ctor = FindVisibleConstructor(ctorName);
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
            Span<uint> callArgs = rented is null ? stackalloc uint[totalArgs] : rented.AsSpan(0, totalArgs);
            try
            {
                if (ctor.NumFields > 0)
                    _store.SpinePool.AsSpan(ctorSpineStart + (int)ctor.NumParams, (int)ctor.NumFields).CopyTo(callArgs);
                if (extra > 0)
                    _store.SpinePool.AsSpan(spineStart + rec.Arity, extra).CopyTo(callArgs[(int)ctor.NumFields..]);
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
        Span<uint> allArgs = rentedAll is null ? stackalloc uint[total] : rentedAll.AsSpan(0, total);
        try
        {
            _store.SpinePool.AsSpan(spineStart, prefix).CopyTo(allArgs);
            if (ctor.NumFields > 0)
                _store.SpinePool.AsSpan(ctorSpineStart + (int)ctor.NumParams, (int)ctor.NumFields)
                    .CopyTo(allArgs[prefix..]);
            if (trailing > 0)
                _store.SpinePool.AsSpan(spineStart + rec.Arity, trailing)
                    .CopyTo(allArgs[(prefix + (int)ctor.NumFields)..]);
            result = ApplyMany(ruleVal, allArgs);
            return true;
        }
        finally
        {
            if (rentedAll is not null) ArrayPool<uint>.Shared.Return(rentedAll);
        }
    }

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
        catch (TypeCheckException) { return false; }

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
        catch (TypeCheckException) { return false; }

        canonical = ctorApp;
        return true;
    }

    private bool TryEtaExpandStructure(NameId inductiveName, uint val, out uint rebuilt)
    {
        rebuilt = 0;
        if (!TryVisibleEtaStructureConstructor(inductiveName, out NameId ctorName)) return false;
        ConstructorMeta? meta = FindVisibleConstructor(ctorName);
        if (meta is null) return false;

        uint type;
        try { type = Whnf(TypeOf(val)); }
        catch (TypeCheckException) { return false; }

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

        if (IsPropVal(type)) return false;

        uint ctorHead = _store.MkConst(ctorName, hn.B);
        int total = (int)(meta.NumParams + meta.NumFields);
        if (total == 0) { rebuilt = ctorHead; return true; }

        uint[]? rented = total <= 32 ? null : ArrayPool<uint>.Shared.Rent(total);
        Span<uint> args = rented is null ? stackalloc uint[total] : rented.AsSpan(0, total);
        try
        {
            if (meta.NumParams > 0)
                _store.SpinePool.AsSpan(spineStart, (int)meta.NumParams).CopyTo(args);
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

    private bool TryReduceQuot(uint headVal, int spineStart, int spineLen, out uint result)
    {
        result = 0;
        NameId name = new NameId((int)_store.Nodes[headVal].A);
        (int majorPos, int funPos) = VisibleQuotPositions(name);
        if (majorPos < 0 || spineLen < majorPos + 1) return false;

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
            _store.SpinePool.AsSpan(spineStart + majorPos + 1, trailing).CopyTo(args[1..]);
            result = ApplyMany(fnVal, args);
            return true;
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }

    // ---- Nat & String literal expansion and arithmetic -------------------

    private bool TryExpandNatLit(uint val, out uint result)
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

    private bool TryExpandStrLit(uint val, out uint result)
    {
        result = 0;
        if (_str is null) return false;
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind != ValKind.LitRef) return false;

        LiteralValue lit = _store.RefLiterals[(int)n.A];
        if (lit.Kind != LiteralKind.Str || lit.Str is null) return false;

        Span<LevelId> zeroSpan = stackalloc LevelId[1];
        zeroSpan[0] = LevelArena.Zero;
        uint zeroList = _store.InternLevelList(zeroSpan);
        uint charTy = _store.MkConst(_str.CharType, ValueStore.EmptyLevelList);
        uint ofNat = _store.MkConst(_str.CharOfNat, ValueStore.EmptyLevelList);
        uint cons = _store.MkConst(_str.ListCons, zeroList);
        uint nil = _store.MkConst(_str.ListNil, zeroList);
        uint strOfList = _store.MkConst(_str.StringOfList, ValueStore.EmptyLevelList);

        var runes = new List<int>();
        foreach (Rune r in lit.Str.EnumerateRunes()) runes.Add(r.Value);

        Span<uint> one = stackalloc uint[1];
        one[0] = charTy;
        uint list = _store.MkApp(nil, one);

        Span<uint> consArgs = stackalloc uint[3];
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
        return true;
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

        if (spineLen == 1 && op == _nat.Succ)
        {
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

        if (spineLen != 2 || !IsAcceleratedNatOp(op)) return false;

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
        if (op == _nat!.Add) return _store.MkLiteral(LiteralValue.Nat(SizedNat(x + y)));
        if (op == _nat.Mul) return _store.MkLiteral(LiteralValue.Nat(SizedNat(MultiplyNat(x, y))));
        if (op == _nat.Sub) return _store.MkLiteral(LiteralValue.Nat(x > y ? x - y : BigInteger.Zero));
        if (op == _nat.Div) return _store.MkLiteral(LiteralValue.Nat(y.IsZero ? BigInteger.Zero : x / y));
        if (op == _nat.Mod) return _store.MkLiteral(LiteralValue.Nat(y.IsZero ? x : x % y));
        if (op == _nat.Gcd) return _store.MkLiteral(LiteralValue.Nat(BigInteger.GreatestCommonDivisor(x, y)));
        if (op == _nat.Pow) return _store.MkLiteral(LiteralValue.Nat(PowNat(x, y)));
        if (op == _nat.Beq) return BoolVal(x == y);
        if (op == _nat.Ble) return BoolVal(x <= y);
        if (op == _nat.Land) return _store.MkLiteral(LiteralValue.Nat(x & y));
        if (op == _nat.Lor) return _store.MkLiteral(LiteralValue.Nat(x | y));
        if (op == _nat.Xor) return _store.MkLiteral(LiteralValue.Nat(x ^ y));
        if (op == _nat.ShiftLeft) return _store.MkLiteral(LiteralValue.Nat(ShiftLeftNat(x, y)));
        if (op == _nat.ShiftRight) return _store.MkLiteral(LiteralValue.Nat(ShiftRightNat(x, y)));
        throw new InvalidOperationException("Not an accelerated Nat operation.");
    }

    private bool IsAcceleratedNatOp(NameId op)
        => _nat is not null && !op.IsAnonymous
        && (op == _nat.Add || op == _nat.Sub || op == _nat.Mul || op == _nat.Div
         || op == _nat.Mod || op == _nat.Pow || op == _nat.Gcd
         || op == _nat.Beq || op == _nat.Ble
         || op == _nat.Land || op == _nat.Lor || op == _nat.Xor
         || op == _nat.ShiftLeft || op == _nat.ShiftRight);

    private BigInteger SizedNat(BigInteger value)
    {
        RequireNatSize(value.GetByteCount(isUnsigned: true));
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
        return x * y;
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

        long size = x.GetByteCount(isUnsigned: true);
        long max = _owner.MaxNatBytes;
        if (size > max / k)
            throw new BudgetExceededException(
                $"Nat.pow with a base of {size:N0} bytes and exponent {k:N0} would exceed the " +
                $"largest numeral the kernel computes ({max:N0} bytes).");
        return BigInteger.Pow(x, checked((int)k));
    }

    private BigInteger ShiftLeftNat(BigInteger x, BigInteger shift)
    {
        if (x.IsZero) return x;
        long k = CountArgument(shift, "Nat.shiftLeft");
        RequireNatSize(x.GetByteCount(isUnsigned: true) + k / 8 + 1);
        return x << checked((int)k);
    }

    private static BigInteger ShiftRightNat(BigInteger x, BigInteger shift)
    {
        if (shift >= x.GetBitLength()) return BigInteger.Zero;
        return x >> (int)shift;
    }
}
